//! Shared immutable Data-Availability (DA) HTTP server for epoch blobs.
//!
//! Serves immutable epoch blobs at `/epoch/<n>/<sha256>`.

use std::fs;
use std::io::{self, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;

use bitcoin::hashes::{sha256, Hash};

pub const MAX_HEADER_BYTES: usize = 16 * 1024;
pub const MAX_BODY_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_ACTIVE_CONNS: usize = 32;
const IO_TIMEOUT: Duration = Duration::from_secs(5);

pub fn blob_digest(bytes: &[u8]) -> String {
    sha256::Hash::hash(bytes).to_string()
}

pub fn read_blob(path: &Path) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    fs::File::open(path)?
        .take((MAX_BODY_BYTES + 1) as u64)
        .read_to_end(&mut bytes)?;
    if bytes.len() > MAX_BODY_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "DA blob exceeds its size limit",
        ));
    }
    Ok(bytes)
}

pub fn publish_blob(dir: &Path, path: &Path, bytes: &[u8]) -> io::Result<()> {
    static NEXT_UPLOAD: AtomicUsize = AtomicUsize::new(0);
    let mut temp;
    let mut file = loop {
        let id = NEXT_UPLOAD.fetch_add(1, Ordering::Relaxed);
        temp = dir.join(format!(".upload-{}-{id}", std::process::id()));
        match fs::File::create_new(&temp) {
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => continue,
            result => break result?,
        }
    };
    let result = file
        .write_all(bytes)
        .and_then(|()| file.sync_all())
        .and_then(|()| match fs::hard_link(&temp, path) {
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {
                if read_blob(path)? == bytes {
                    Ok(())
                } else {
                    Err(err)
                }
            }
            result => result,
        });
    let _ = fs::remove_file(&temp);
    result
}

fn is_valid_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn send_status(stream: &mut TcpStream, status: &str, body: &[u8]) {
    let hdr = format!(
        "HTTP/1.1 {status}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body.len()
    );
    let _ = stream.write_all(hdr.as_bytes());
    if !body.is_empty() {
        let _ = stream.write_all(body);
    }
}

/// Handles a single DA HTTP connection, validating uploaded epoch blobs via `validate_epoch(bytes, epoch)`.
pub fn handle_da_conn<F>(mut stream: TcpStream, dir: &Path, validate_epoch: F)
where
    F: Fn(&[u8], u64) -> bool,
{
    let _ = stream.set_read_timeout(Some(IO_TIMEOUT));
    let _ = stream.set_write_timeout(Some(IO_TIMEOUT));

    let mut buf = Vec::with_capacity(4096);
    let mut tmp = [0u8; 4096];
    let header_end = loop {
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            break pos;
        }
        if buf.len() >= MAX_HEADER_BYTES {
            send_status(&mut stream, "431 Request Header Fields Too Large", b"");
            return;
        }
        match stream.read(&mut tmp) {
            Ok(0) | Err(_) => {
                send_status(&mut stream, "400 Bad Request", b"");
                return;
            }
            Ok(k) => buf.extend_from_slice(&tmp[..k]),
        }
    };

    let header_str = String::from_utf8_lossy(&buf[..header_end]);
    let mut lines = header_str.lines();
    let first = lines.next().unwrap_or("");
    let mut parts = first.split_whitespace();
    let method = parts.next().unwrap_or("");
    let path = parts.next().unwrap_or("");

    let Some(rest) = path.strip_prefix("/epoch/") else {
        send_status(&mut stream, "404 Not Found", b"");
        return;
    };
    let mut segs = rest.split('/');
    let Some(epoch_str) = segs.next() else {
        send_status(&mut stream, "400 Bad Request", b"");
        return;
    };
    let Ok(epoch) = epoch_str.parse::<u64>() else {
        send_status(&mut stream, "400 Bad Request", b"");
        return;
    };
    let digest_hex = segs.next();
    if segs.next().is_some() {
        send_status(&mut stream, "404 Not Found", b"");
        return;
    }

    match method {
        "GET" => {
            let Some(digest) = digest_hex.filter(|s| is_valid_hex64(s)) else {
                send_status(&mut stream, "400 Bad Request", b"");
                return;
            };
            let file_path = dir.join(format!("epoch_{epoch}_{digest}.bin"));
            match read_blob(&file_path) {
                Ok(body) if blob_digest(&body) == digest => {
                    let hdr = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                        body.len()
                    );
                    let _ = stream.write_all(hdr.as_bytes());
                    let _ = stream.write_all(&body);
                }
                Err(err) if err.kind() == io::ErrorKind::NotFound => {
                    send_status(&mut stream, "404 Not Found", b"")
                }
                _ => send_status(&mut stream, "500 Internal Server Error", b""),
            }
        }
        "POST" => {
            if digest_hex.is_some_and(|digest| !is_valid_hex64(digest)) {
                send_status(&mut stream, "400 Bad Request", b"");
                return;
            }
            let content_len = lines.find_map(|l| {
                let (k, v) = l.split_once(':')?;
                if k.eq_ignore_ascii_case("content-length") {
                    v.trim().parse::<usize>().ok()
                } else {
                    None
                }
            });
            let Some(content_len) = content_len else {
                send_status(&mut stream, "411 Length Required", b"");
                return;
            };
            if content_len > MAX_BODY_BYTES {
                send_status(&mut stream, "413 Payload Too Large", b"");
                return;
            }
            let mut body = buf[header_end + 4..].to_vec();
            if body.len() > content_len {
                body.truncate(content_len);
            }
            while body.len() < content_len {
                let mut chunk = vec![0u8; (content_len - body.len()).min(65536)];
                match stream.read(&mut chunk) {
                    Ok(0) | Err(_) => {
                        send_status(&mut stream, "400 Bad Request", b"");
                        return;
                    }
                    Ok(k) => body.extend_from_slice(&chunk[..k]),
                }
            }
            if !validate_epoch(&body, epoch) {
                send_status(&mut stream, "400 Bad Request", b"");
                return;
            }
            let digest = blob_digest(&body);
            if digest_hex.is_some_and(|expected| expected != digest) {
                send_status(&mut stream, "400 Bad Request", b"");
                return;
            }
            let file_path = dir.join(format!("epoch_{epoch}_{digest}.bin"));
            match publish_blob(dir, &file_path, &body) {
                Ok(()) => send_status(&mut stream, "200 OK", digest.as_bytes()),
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {
                    send_status(&mut stream, "409 Conflict", b"")
                }
                Err(_) => send_status(&mut stream, "500 Internal Server Error", b""),
            }
        }
        _ => send_status(&mut stream, "405 Method Not Allowed", b""),
    }
}

/// Runs the blocking HTTP DA server loop using `validate_epoch` on POSTed blobs.
pub fn serve_da_loop<F>(dir: &Path, bind: &str, validate_epoch: F) -> io::Result<()>
where
    F: Fn(&[u8], u64) -> bool + Send + Sync + 'static,
{
    fs::create_dir_all(dir)?;
    let listener = TcpListener::bind(bind)?;
    let local_addr = listener.local_addr()?;
    let active = Arc::new(AtomicUsize::new(0));
    let validate = Arc::new(validate_epoch);
    println!(
        "csv-node DA listening on http://{local_addr} (dir={})",
        dir.display()
    );
    let _ = io::stdout().flush();
    for mut stream in listener.incoming().flatten() {
        if active.load(Ordering::Relaxed) >= MAX_ACTIVE_CONNS {
            send_status(&mut stream, "503 Service Unavailable", b"");
            continue;
        }
        let dir = dir.to_path_buf();
        let active_clone = Arc::clone(&active);
        let validate_clone = Arc::clone(&validate);
        active_clone.fetch_add(1, Ordering::Relaxed);
        std::thread::spawn(move || {
            handle_da_conn(stream, &dir, |b, e| validate_clone(b, e));
            active_clone.fetch_sub(1, Ordering::Relaxed);
        });
    }
    Ok(())
}
