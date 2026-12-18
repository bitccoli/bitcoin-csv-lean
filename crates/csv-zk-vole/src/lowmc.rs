//! LowMC-256 sponge permutation (20 rounds, 10 S-boxes/round = 600 AND gates).
//!
//! Used inside `csv-zk-vole` for 128-bit PQ-secure note commitments, nullifiers,
//! and Merkle hashing with tiny (~30 KB) VOLEitH proofs.

use crate::circuit::{Circuit, Wire, WIRE_ZERO};

pub const LOWMC_ROUNDS: usize = 20;
pub const LOWMC_SBOXES: usize = 10;

/// Deterministically generates the 20 round constants and invertible linear
/// layers (represented as 256-bit row masks with upper-triangular + lower-triangular
/// bijective structure) from domain-separated BLAKE2b.
struct LowMcParams {
    l_masks: [[[u64; 4]; 256]; LOWMC_ROUNDS],
    u_masks: [[[u64; 4]; 256]; LOWMC_ROUNDS],
    consts: [[u64; 4]; LOWMC_ROUNDS],
}

fn params() -> &'static LowMcParams {
    use std::sync::OnceLock;
    static PARAMS: OnceLock<LowMcParams> = OnceLock::new();
    PARAMS.get_or_init(|| {
        let mut l_masks = [[[0u64; 4]; 256]; LOWMC_ROUNDS];
        let mut u_masks = [[[0u64; 4]; 256]; LOWMC_ROUNDS];
        let mut consts = [[0u64; 4]; LOWMC_ROUNDS];
        for r in 0..LOWMC_ROUNDS {
            let hc = blake2b_simd::Params::new()
                .hash_length(32)
                .personal(b"csv-lowmc-rc-v1\0")
                .hash(&(r as u32).to_le_bytes());
            for w in 0..4 {
                consts[r][w] = u64::from_le_bytes(hc.as_bytes()[w * 8..(w + 1) * 8].try_into().unwrap());
            }
            for row in 0..256 {
                let mut input = [0u8; 8];
                input[..4].copy_from_slice(&(r as u32).to_le_bytes());
                input[4..].copy_from_slice(&(row as u32).to_le_bytes());
                let hl = blake2b_simd::Params::new()
                    .hash_length(32)
                    .personal(b"csv-lowmc-L-v1\0\0")
                    .hash(&input);
                let hu = blake2b_simd::Params::new()
                    .hash_length(32)
                    .personal(b"csv-lowmc-U-v1\0\0")
                    .hash(&input);
                for w in 0..4 {
                    l_masks[r][row][w] =
                        u64::from_le_bytes(hl.as_bytes()[w * 8..(w + 1) * 8].try_into().unwrap());
                    u_masks[r][row][w] =
                        u64::from_le_bytes(hu.as_bytes()[w * 8..(w + 1) * 8].try_into().unwrap());
                }
                // Force L to be strictly lower-triangular with 1s on diagonal (invertible!)
                let rw = row / 64;
                let rb = row % 64;
                for w in (rw + 1)..4 {
                    l_masks[r][row][w] = 0;
                }
                l_masks[r][row][rw] &= if rb == 63 { u64::MAX } else { (1u64 << (rb + 1)) - 1 };
                l_masks[r][row][rw] |= 1u64 << rb;
                // Force U to be strictly upper-triangular with 1s on diagonal (invertible!)
                for w in 0..rw {
                    u_masks[r][row][w] = 0;
                }
                u_masks[r][row][rw] &= !((1u64 << rb) - 1);
                u_masks[r][row][rw] |= 1u64 << rb;
            }
        }
        LowMcParams {
            l_masks,
            u_masks,
            consts,
        }
    })
}

fn mat_mul_native(state: &[u64; 4], masks: &[[u64; 4]; 256]) -> [u64; 4] {
    let mut out = [0u64; 4];
    for (row, mask) in masks.iter().enumerate() {
        let parity = ((state[0] & mask[0]).count_ones()
            ^ (state[1] & mask[1]).count_ones()
            ^ (state[2] & mask[2]).count_ones()
            ^ (state[3] & mask[3]).count_ones())
            & 1;
        if parity != 0 {
            out[row / 64] |= 1u64 << (row % 64);
        }
    }
    out
}

/// Native LowMC-256 permutation over a 32-byte state.
pub fn lowmc_perm256_native(bytes: &[u8; 32]) -> [u8; 32] {
    let p = params();
    let mut st = [0u64; 4];
    for w in 0..4 {
        st[w] = u64::from_le_bytes(bytes[w * 8..(w + 1) * 8].try_into().unwrap());
    }
    for r in 0..LOWMC_ROUNDS {
        // 10 3-bit S-boxes on bits 0..30 of st[0]
        let mut s0 = st[0];
        for i in 0..LOWMC_SBOXES {
            let off = i * 3;
            let a = (s0 >> off) & 1;
            let b = (s0 >> (off + 1)) & 1;
            let c = (s0 >> (off + 2)) & 1;
            let na = a ^ (b & c);
            let nb = a ^ b ^ (a & c);
            let nc = a ^ b ^ c ^ (a & b);
            s0 &= !(7u64 << off);
            s0 |= na << off;
            s0 |= nb << (off + 1);
            s0 |= nc << (off + 2);
        }
        st[0] = s0;
        // Invertible L * U linear layer + round constant
        st = mat_mul_native(&st, &p.u_masks[r]);
        st = mat_mul_native(&st, &p.l_masks[r]);
        for w in 0..4 {
            st[w] ^= p.consts[r][w];
        }
    }
    let mut out = [0u8; 32];
    for w in 0..4 {
        out[w * 8..(w + 1) * 8].copy_from_slice(&st[w].to_le_bytes());
    }
    out
}

fn mat_mul_circuit(c: &mut Circuit, state: &[Wire; 256], masks: &[[u64; 4]; 256]) -> [Wire; 256] {
    let mut out = [WIRE_ZERO; 256];
    for (row, mask) in masks.iter().enumerate() {
        let mut acc = WIRE_ZERO;
        for col in 0..256 {
            if ((mask[col / 64] >> (col % 64)) & 1) != 0 {
                acc = c.xor(acc, state[col]);
            }
        }
        out[row] = acc;
    }
    out
}

/// Circuit LowMC-256 permutation over 256 little-endian wires (600 AND gates).
pub fn lowmc_perm256_circuit(c: &mut Circuit, input: &[Wire; 256]) -> [Wire; 256] {
    let p = params();
    let mut st = *input;
    for r in 0..LOWMC_ROUNDS {
        for i in 0..LOWMC_SBOXES {
            let off = i * 3;
            let a = st[off];
            let b = st[off + 1];
            let d = st[off + 2];
            let bc = c.and(b, d);
            let ac = c.and(a, d);
            let ab = c.and(a, b);
            let a_xor_b = c.xor(a, b);
            let na = c.xor(a, bc);
            let nb = c.xor(a_xor_b, ac);
            let nc_pre = c.xor(a_xor_b, d);
            let nc = c.xor(nc_pre, ab);
            st[off] = na;
            st[off + 1] = nb;
            st[off + 2] = nc;
        }
        st = mat_mul_circuit(c, &st, &p.u_masks[r]);
        st = mat_mul_circuit(c, &st, &p.l_masks[r]);
        for bit in 0..256 {
            if ((p.consts[r][bit / 64] >> (bit % 64)) & 1) != 0 {
                st[bit] = c.not(st[bit]);
            }
        }
    }
    st
}

/// Native sponge hash of arbitrary 32-byte blocks (rate = 128 bits, capacity = 128 bits).
pub fn lowmc_hash_blocks_native(domain: u64, blocks: &[[u8; 32]]) -> [u8; 32] {
    let mut st = [0u8; 32];
    st[16..24].copy_from_slice(&domain.to_le_bytes());
    st = lowmc_perm256_native(&st);
    for blk in blocks {
        // Absorb 16 bytes at a time (rate = 128 bits, capacity = 128 bits)
        for i in 0..16 {
            st[i] ^= blk[i];
        }
        st = lowmc_perm256_native(&st);
        for i in 0..16 {
            st[i] ^= blk[16 + i];
        }
        st = lowmc_perm256_native(&st);
    }
    st
}

/// Circuit sponge hash matching `lowmc_hash_blocks_native` bit-for-bit.
pub fn lowmc_hash_blocks_circuit(
    c: &mut Circuit,
    domain: u64,
    blocks: &[[Wire; 256]],
) -> [Wire; 256] {
    let mut init = [0u8; 32];
    init[16..24].copy_from_slice(&domain.to_le_bytes());
    let init_perm = lowmc_perm256_native(&init);
    let mut st: [Wire; 256] = std::array::from_fn(|bit| {
        c.const_bit((init_perm[bit / 8] >> (bit % 8)) & 1)
    });
    for blk in blocks {
        for i in 0..128 {
            st[i] = c.xor(st[i], blk[i]);
        }
        st = lowmc_perm256_circuit(c, &st);
        for i in 0..128 {
            st[i] = c.xor(st[i], blk[128 + i]);
        }
        st = lowmc_perm256_circuit(c, &st);
    }
    st
}

/// Fast Davies-Meyer chain hash over 32-byte blocks (`st = P(st ^ blk) ^ blk`, 600 ANDs/block).
pub fn lowmc_dm_chain_native(domain: u64, blocks: &[[u8; 32]]) -> [u8; 32] {
    let mut st = [0u8; 32];
    st[16..24].copy_from_slice(&domain.to_le_bytes());
    st = lowmc_perm256_native(&st);
    for blk in blocks {
        let mut x = [0u8; 32];
        for i in 0..32 {
            x[i] = st[i] ^ blk[i];
        }
        let p = lowmc_perm256_native(&x);
        for i in 0..32 {
            st[i] = p[i] ^ blk[i];
        }
    }
    st
}

/// Circuit Davies-Meyer chain hash matching `lowmc_dm_chain_native` bit-for-bit.
pub fn lowmc_dm_chain_circuit(
    c: &mut Circuit,
    domain: u64,
    blocks: &[[Wire; 256]],
) -> [Wire; 256] {
    let mut init = [0u8; 32];
    init[16..24].copy_from_slice(&domain.to_le_bytes());
    let init_perm = lowmc_perm256_native(&init);
    let mut st: [Wire; 256] =
        std::array::from_fn(|bit| c.const_bit((init_perm[bit / 8] >> (bit % 8)) & 1));
    for blk in blocks {
        let mut x = [WIRE_ZERO; 256];
        for i in 0..256 {
            x[i] = c.xor(st[i], blk[i]);
        }
        let p = lowmc_perm256_circuit(c, &x);
        for i in 0..256 {
            st[i] = c.xor(p[i], blk[i]);
        }
    }
    st
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lowmc_circuit_matches_native() {
        let b0 = [0x42u8; 32];
        let b1 = [0x99u8; 32];
        let expected = lowmc_hash_blocks_native(0x1234_5678, &[b0, b1]);

        let mut c = Circuit::new();
        let w0: [Wire; 256] = std::array::from_fn(|i| c.alloc_witness((b0[i / 8] >> (i % 8)) & 1));
        let w1: [Wire; 256] = std::array::from_fn(|i| c.alloc_witness((b1[i / 8] >> (i % 8)) & 1));
        let out = lowmc_hash_blocks_circuit(&mut c, 0x1234_5678, &[w0, w1]);
        let mut got = [0u8; 32];
        for i in 0..256 {
            if c.wire_values[out[i].0] != 0 {
                got[i / 8] |= 1u8 << (i % 8);
            }
        }
        assert_eq!(got, expected);
    }
}
