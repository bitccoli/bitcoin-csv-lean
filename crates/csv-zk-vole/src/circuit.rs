//! Boolean circuit builder and SHA-256 / 64-bit conservation gadgets for QuickSilver VOLEitH.

use sha2::{Digest as Sha2Digest, Sha256};

/// Wire index in a QuickSilver Boolean circuit.
/// - `0`: constant 0
/// - `1`: constant 1
/// - `2..2+num_witness`: witness bits (primary inputs + AND gate outputs)
/// - `>= 2+num_witness`: derived XOR wires
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wire(pub usize);

pub const WIRE_ZERO: Wire = Wire(0);
pub const WIRE_ONE: Wire = Wire(1);

#[derive(Clone, Copy, Debug)]
pub enum LinearOp {
    Xor { out: Wire, a: Wire, b: Wire },
}

#[derive(Clone, Copy, Debug)]
pub struct AndConstraint {
    pub x: Wire,
    pub y: Wire,
    pub z: Wire,
}

#[derive(Clone, Debug)]
pub struct Circuit {
    pub num_witness: usize,
    pub num_public: usize,
    pub num_wires: usize,
    pub linear_ops: Vec<LinearOp>,
    pub and_constraints: Vec<AndConstraint>,
    pub witness_values: Vec<u8>,
    pub witness_wire_ids: Vec<usize>,
    pub public_wire_ids: Vec<usize>,
    pub wire_values: Vec<u8>,
    /// Maps `wire.0 -> Some(and_idx)` for AND output wires so `eval_wires` can evaluate in 1 pass.
    pub wire_is_and_out: Vec<Option<(Wire, Wire)>>,
}

impl Circuit {
    pub fn new() -> Self {
        Self {
            num_witness: 0,
            num_public: 0,
            num_wires: 2,
            linear_ops: Vec::new(),
            and_constraints: Vec::new(),
            witness_values: Vec::new(),
            witness_wire_ids: Vec::new(),
            public_wire_ids: Vec::new(),
            wire_values: vec![0, 1],
            wire_is_and_out: vec![None, None],
        }
    }

    pub fn alloc_public(&mut self) -> Wire {
        let w = Wire(self.num_wires);
        self.num_public += 1;
        self.num_wires += 1;
        self.public_wire_ids.push(w.0);
        self.wire_values.push(0);
        self.wire_is_and_out.push(None);
        w
    }

    pub fn alloc_witness(&mut self, bit: u8) -> Wire {
        let b = bit & 1;
        let w = Wire(self.num_wires);
        self.num_witness += 1;
        self.num_wires += 1;
        self.witness_values.push(b);
        self.witness_wire_ids.push(w.0);
        self.wire_values.push(b);
        self.wire_is_and_out.push(None);
        w
    }

    pub fn alloc_witness_bytes(&mut self, bytes: &[u8]) -> Vec<Wire> {
        let mut out = Vec::with_capacity(bytes.len() * 8);
        for &byte in bytes {
            for bit in (0..8).rev() {
                out.push(self.alloc_witness((byte >> bit) & 1));
            }
        }
        out
    }

    pub fn alloc_witness_u64_le(&mut self, val: u64) -> [Wire; 64] {
        let mut out = [WIRE_ZERO; 64];
        for (i, slot) in out.iter_mut().enumerate() {
            *slot = self.alloc_witness(((val >> i) & 1) as u8);
        }
        out
    }

    pub fn const_bit(&self, bit: u8) -> Wire {
        if (bit & 1) == 0 {
            WIRE_ZERO
        } else {
            WIRE_ONE
        }
    }

    pub fn xor(&mut self, a: Wire, b: Wire) -> Wire {
        if a == WIRE_ZERO {
            return b;
        }
        if b == WIRE_ZERO {
            return a;
        }
        if a == b {
            return WIRE_ZERO;
        }
        let out = Wire(self.num_wires);
        self.num_wires += 1;
        let val = self.wire_values[a.0] ^ self.wire_values[b.0];
        self.wire_values.push(val);
        self.wire_is_and_out.push(None);
        self.linear_ops.push(LinearOp::Xor { out, a, b });
        out
    }

    pub fn not(&mut self, a: Wire) -> Wire {
        self.xor(a, WIRE_ONE)
    }

    pub fn and(&mut self, x: Wire, y: Wire) -> Wire {
        if x == WIRE_ZERO || y == WIRE_ZERO {
            return WIRE_ZERO;
        }
        if x == WIRE_ONE {
            return y;
        }
        if y == WIRE_ONE {
            return x;
        }
        let z_val = self.wire_values[x.0] & self.wire_values[y.0];
        let z = self.alloc_witness(z_val);
        self.wire_is_and_out[z.0] = Some((x, y));
        self.and_constraints.push(AndConstraint { x, y, z });
        z
    }

    /// Evaluates a cached static circuit in topological order given primary witness bits
    /// and public bits, returning `(witness_values, wire_values)`.
    pub fn eval_cached(&self, primary_witness: &[u8], public_bits: &[u8]) -> (Vec<u8>, Vec<u8>) {
        assert_eq!(public_bits.len(), self.num_public);
        let mut wire_vals = vec![0u8; self.num_wires];
        wire_vals[WIRE_ZERO.0] = 0;
        wire_vals[WIRE_ONE.0] = 1;
        for (i, &w_id) in self.public_wire_ids.iter().enumerate() {
            wire_vals[w_id] = public_bits[i] & 1;
        }
        let mut p_idx = 0usize;
        let mut wit_vals = vec![0u8; self.num_witness];
        let mut lin_idx = 0usize;
        let mut wit_idx = 0usize;
        // Walk wires in creation order: each non-const wire is either public, primary witness,
        // AND output, or XOR output.
        for w_id in 2..self.num_wires {
            if lin_idx < self.linear_ops.len() {
                let LinearOp::Xor { out, a, b } = self.linear_ops[lin_idx];
                if out.0 == w_id {
                    wire_vals[w_id] = wire_vals[a.0] ^ wire_vals[b.0];
                    lin_idx += 1;
                    continue;
                }
            }
            if wit_idx < self.num_witness && self.witness_wire_ids[wit_idx] == w_id {
                let val = if let Some((x, y)) = self.wire_is_and_out[w_id] {
                    wire_vals[x.0] & wire_vals[y.0]
                } else {
                    let v = primary_witness[p_idx] & 1;
                    p_idx += 1;
                    v
                };
                wire_vals[w_id] = val;
                wit_vals[wit_idx] = val;
                wit_idx += 1;
            }
        }
        (wit_vals, wire_vals)
    }

    /// Note: `alloc_witness` must happen before `linear_ops` in the witness-indexed
    /// layout, so we keep `witness_count = num_witness` and `derived_ops` separately
    /// when evaluating VOLE correlations: `wire_idx` for derived wires is `2 + num_witness + idx`.
    /// Because `alloc_witness` and `xor` can interleave during circuit construction,
    /// `eval_vole` simply evaluates `linear_ops` in order while pre-populating `Q[2..2+num_witness]`
    /// from the VOLE openings! Wait: `self.num_wires` interleaves witness and derived wires!
    /// To keep `Q[wire.0]` valid in topological order, `and_constraints` and `linear_ops`
    /// already assign each wire a unique index `wire.0`, and `witness_slot` maps witness wires
    /// to `0..num_witness`. Let's record `witness_wire_indices`!
    pub fn assert_zero(&mut self, w: Wire) {
        // Constrains w * 1 == 0 via an AND constraint with z = WIRE_ZERO.
        self.and_constraints.push(AndConstraint {
            x: w,
            y: WIRE_ONE,
            z: WIRE_ZERO,
        });
    }

    pub fn assert_eq_bit(&mut self, w: Wire, bit: u8) {
        if (bit & 1) == 0 {
            self.assert_zero(w);
        } else {
            let diff = self.not(w);
            self.assert_zero(diff);
        }
    }

    pub fn assert_eq_bytes(&mut self, wires: &[Wire], bytes: &[u8]) {
        assert_eq!(wires.len(), bytes.len() * 8);
        for (byte_idx, &byte) in bytes.iter().enumerate() {
            for bit in 0..8 {
                let b = (byte >> (7 - bit)) & 1;
                self.assert_eq_bit(wires[byte_idx * 8 + bit], b);
            }
        }
    }

    /// 64-bit ripple-carry addition `a + b` returning `(sum, carry_out)`.
    pub fn add_u64(&mut self, a: &[Wire; 64], b: &[Wire; 64]) -> ([Wire; 64], Wire) {
        let mut sum = [WIRE_ZERO; 64];
        let mut carry = WIRE_ZERO;
        for i in 0..64 {
            let axb = self.xor(a[i], b[i]);
            sum[i] = self.xor(axb, carry);
            let a_and_b = self.and(a[i], b[i]);
            let c_and_axb = self.and(carry, axb);
            carry = self.xor(a_and_b, c_and_axb);
        }
        (sum, carry)
    }

    /// 64-bit equality assertion `a == b`.
    pub fn assert_eq_u64(&mut self, a: &[Wire; 64], b: &[Wire; 64]) {
        for i in 0..64 {
            let diff = self.xor(a[i], b[i]);
            self.assert_zero(diff);
        }
    }
}

/// Public wire-layout helper: separates witness wires from derived XOR wires
/// by assigning `witness_to_wire: Vec<usize>` during circuit build, OR we can
/// simply store `is_witness` / `wire_to_witness`!
/// Even simpler: let's add `witness_wire_ids: Vec<usize>` to `Circuit`?
/// Wait: `alloc_witness` is called for primary inputs AND for AND outputs.
/// Let's add a tiny `CircuitBuilder` wrapper or `witness_wire_indices` on `Circuit`!
impl Default for Circuit {
    fn default() -> Self {
        Self::new()
    }
}

/// 32-bit big-endian word of wires (MSB = index 0, LSB = index 31).
pub type Word32 = [Wire; 32];

fn const_word32(c: &Circuit, val: u32) -> Word32 {
    let mut w = [WIRE_ZERO; 32];
    for i in 0..32 {
        w[i] = c.const_bit(((val >> (31 - i)) & 1) as u8);
    }
    w
}

fn xor32(c: &mut Circuit, a: &Word32, b: &Word32) -> Word32 {
    let mut out = [WIRE_ZERO; 32];
    for i in 0..32 {
        out[i] = c.xor(a[i], b[i]);
    }
    out
}

fn and32(c: &mut Circuit, a: &Word32, b: &Word32) -> Word32 {
    let mut out = [WIRE_ZERO; 32];
    for i in 0..32 {
        out[i] = c.and(a[i], b[i]);
    }
    out
}

fn not32(c: &mut Circuit, a: &Word32) -> Word32 {
    let mut out = [WIRE_ZERO; 32];
    for i in 0..32 {
        out[i] = c.not(a[i]);
    }
    out
}

fn rotr32(a: &Word32, n: usize) -> Word32 {
    let mut out = [WIRE_ZERO; 32];
    for i in 0..32 {
        out[i] = a[(i + 32 - n) % 32];
    }
    out
}

fn shr32(a: &Word32, n: usize) -> Word32 {
    let mut out = [WIRE_ZERO; 32];
    for i in n..32 {
        out[i] = a[i - n];
    }
    out
}

fn add32(c: &mut Circuit, a: &Word32, b: &Word32) -> Word32 {
    let mut sum = [WIRE_ZERO; 32];
    let mut carry = WIRE_ZERO;
    for i in (0..32).rev() {
        let axb = c.xor(a[i], b[i]);
        sum[i] = c.xor(axb, carry);
        if i > 0 {
            let ab = c.and(a[i], b[i]);
            let c_axb = c.and(carry, axb);
            carry = c.xor(ab, c_axb);
        }
    }
    sum
}

const SHA256_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// SHA-256 compression function over a 64-byte block (512 wires).
pub fn sha256_compress(c: &mut Circuit, state_in: &[Word32; 8], block_bits: &[Wire]) -> [Word32; 8] {
    assert_eq!(block_bits.len(), 512);
    let mut w = [[WIRE_ZERO; 32]; 64];
    for i in 0..16 {
        w[i].copy_from_slice(&block_bits[i * 32..(i + 1) * 32]);
    }
    for i in 16..64 {
        let s0_a = rotr32(&w[i - 15], 7);
        let s0_b = rotr32(&w[i - 15], 18);
        let s0_c = shr32(&w[i - 15], 3);
        let s0_ab = xor32(c, &s0_a, &s0_b);
        let s0 = xor32(c, &s0_ab, &s0_c);

        let s1_a = rotr32(&w[i - 2], 17);
        let s1_b = rotr32(&w[i - 2], 19);
        let s1_c = shr32(&w[i - 2], 10);
        let s1_ab = xor32(c, &s1_a, &s1_b);
        let s1 = xor32(c, &s1_ab, &s1_c);

        let t1 = add32(c, &w[i - 16], &s0);
        let t2 = add32(c, &w[i - 7], &s1);
        w[i] = add32(c, &t1, &t2);
    }

    let [mut a, mut b, mut c_st, mut d, mut e, mut f, mut g, mut h] = *state_in;
    for i in 0..64 {
        let se_a = rotr32(&e, 6);
        let se_b = rotr32(&e, 11);
        let se_c = rotr32(&e, 25);
        let se_ab = xor32(c, &se_a, &se_b);
        let se = xor32(c, &se_ab, &se_c);

        let ef = and32(c, &e, &f);
        let not_e = not32(c, &e);
        let neg = and32(c, &not_e, &g);
        let ch = xor32(c, &ef, &neg);

        let k_i = const_word32(c, SHA256_K[i]);
        let t1a = add32(c, &h, &se);
        let t1b = add32(c, &ch, &k_i);
        let t1c = add32(c, &t1a, &t1b);
        let temp1 = add32(c, &t1c, &w[i]);

        let sa_a = rotr32(&a, 2);
        let sa_b = rotr32(&a, 13);
        let sa_c = rotr32(&a, 22);
        let sa_ab = xor32(c, &sa_a, &sa_b);
        let sa = xor32(c, &sa_ab, &sa_c);

        let ab = and32(c, &a, &b);
        let ac = and32(c, &a, &c_st);
        let bc = and32(c, &b, &c_st);
        let ab_ac = xor32(c, &ab, &ac);
        let maj = xor32(c, &ab_ac, &bc);
        let temp2 = add32(c, &sa, &maj);

        h = g;
        g = f;
        f = e;
        e = add32(c, &d, &temp1);
        d = c_st;
        c_st = b;
        b = a;
        a = add32(c, &temp1, &temp2);
    }

    let mut out = *state_in;
    let finals = [a, b, c_st, d, e, f, g, h];
    for i in 0..8 {
        out[i] = add32(c, &state_in[i], &finals[i]);
    }
    out
}

/// Evaluates SHA-256 of an arbitrary byte-aligned wire slice (`msg_bits.len() % 8 == 0`).
pub fn sha256_bytes(c: &mut Circuit, msg_bits: &[Wire]) -> Vec<Wire> {
    assert_eq!(msg_bits.len() % 8, 0);
    let bit_len = msg_bits.len() as u64;
    let mut padded = msg_bits.to_vec();
    padded.push(WIRE_ONE);
    while (padded.len() + 64) % 512 != 0 {
        padded.push(WIRE_ZERO);
    }
    for i in (0..64).rev() {
        padded.push(c.const_bit(((bit_len >> i) & 1) as u8));
    }
    let mut h: [Word32; 8] = std::array::from_fn(|i| const_word32(c, SHA256_IV[i]));
    for chunk in padded.chunks_exact(512) {
        h = sha256_compress(c, &h, chunk);
    }
    let mut digest = Vec::with_capacity(256);
    for word in &h {
        digest.extend_from_slice(word);
    }
    digest
}

/// Native SHA-256 helper matching `sha256_bytes` bit-for-bit.
pub fn native_sha256(bytes: &[u8]) -> [u8; 32] {
    let d = Sha256::digest(bytes);
    let mut out = [0u8; 32];
    out.copy_from_slice(&d);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_circuit_matches_native_sha2() {
        let msg = b"bitcoin-csv-lean-voleith-test-64-bytes-payload-1234567890abcdef!";
        let mut c = Circuit::new();
        let w_msg = c.alloc_witness_bytes(msg);
        let digest_wires = sha256_bytes(&mut c, &w_msg);
        let expected = native_sha256(msg);
        c.assert_eq_bytes(&digest_wires, &expected);

        for ac in &c.and_constraints {
            assert_eq!(
                c.wire_values[ac.x.0] & c.wire_values[ac.y.0],
                c.wire_values[ac.z.0]
            );
        }
        let mut got = [0u8; 32];
        for i in 0..32 {
            let mut byte = 0u8;
            for b in 0..8 {
                byte = (byte << 1) | c.wire_values[digest_wires[i * 8 + b].0];
            }
            got[i] = byte;
        }
        assert_eq!(got, expected);
    }
}
