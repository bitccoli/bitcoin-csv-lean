//! VOLE-in-the-Head (VOLEitH) NIZK prover and verifier using a depth-8 GGM
//! all-but-one tree (16 repetitions = 128-bit soundness) and QuickSilver gate batching.

use rand::Rng;

use crate::circuit::{Circuit, LinearOp, WIRE_ONE, WIRE_ZERO};
use crate::gf128::{gf128_mul, Gf128};

pub const TAU: usize = 16;
pub const TREE_DEPTH: usize = 8;
pub const NUM_LEAVES: usize = 1 << TREE_DEPTH; // 256
pub const ZK_MASK_BITS: usize = 128;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VoleProof {
    pub h_com: [u8; 32],
    pub deltas: Vec<Vec<u8>>, // TAU × packed witness bytes
    pub sibling_paths: Vec<[[u8; 16]; TREE_DEPTH]>, // TAU × 8 × 16 B = 2,048 B
    pub missing_coms: Vec<[u8; 16]>, // TAU × 16 B = 256 B
    pub a0_masked: Gf128,
    pub a1_masked: Gf128,
}

impl VoleProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.h_com);
        let d_len = self.deltas.first().map_or(0, Vec::len) as u32;
        out.extend_from_slice(&d_len.to_le_bytes());
        for d in &self.deltas {
            out.extend_from_slice(d);
        }
        for path in &self.sibling_paths {
            for sib in path {
                out.extend_from_slice(sib);
            }
        }
        for c in &self.missing_coms {
            out.extend_from_slice(c);
        }
        out.extend_from_slice(&self.a0_masked.to_le_bytes());
        out.extend_from_slice(&self.a1_masked.to_le_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, &'static str> {
        if bytes.len() < 36 {
            return Err("VOLE proof too short");
        }
        let mut h_com = [0u8; 32];
        h_com.copy_from_slice(&bytes[..32]);
        let d_len = u32::from_le_bytes(bytes[32..36].try_into().unwrap()) as usize;
        let expected_len = 36 + TAU * d_len + TAU * TREE_DEPTH * 16 + TAU * 16 + 32;
        if bytes.len() != expected_len {
            return Err("VOLE proof length mismatch");
        }
        let mut idx = 36;
        let mut deltas = Vec::with_capacity(TAU);
        for _ in 0..TAU {
            deltas.push(bytes[idx..idx + d_len].to_vec());
            idx += d_len;
        }
        let mut sibling_paths = Vec::with_capacity(TAU);
        for _ in 0..TAU {
            let mut path = [[0u8; 16]; TREE_DEPTH];
            for sib in &mut path {
                sib.copy_from_slice(&bytes[idx..idx + 16]);
                idx += 16;
            }
            sibling_paths.push(path);
        }
        let mut missing_coms = Vec::with_capacity(TAU);
        for _ in 0..TAU {
            let mut c = [0u8; 16];
            c.copy_from_slice(&bytes[idx..idx + 16]);
            idx += 16;
            missing_coms.push(c);
        }
        let a0_masked = Gf128::from_le_bytes(bytes[idx..idx + 16].try_into().unwrap());
        let a1_masked = Gf128::from_le_bytes(bytes[idx + 16..idx + 32].try_into().unwrap());
        Ok(Self {
            h_com,
            deltas,
            sibling_paths,
            missing_coms,
            a0_masked,
            a1_masked,
        })
    }
}

fn ggm_expand_node(seed: &[u8; 16]) -> ([u8; 16], [u8; 16]) {
    let h = blake2b_simd::Params::new()
        .hash_length(32)
        .personal(b"csv-ggm-node-v1\0")
        .hash(seed);
    let mut left = [0u8; 16];
    let mut right = [0u8; 16];
    left.copy_from_slice(&h.as_bytes()[..16]);
    right.copy_from_slice(&h.as_bytes()[16..32]);
    (left, right)
}

fn leaf_commit(rep: usize, leaf: usize, seed: &[u8; 16]) -> [u8; 16] {
    let mut s = blake2b_simd::Params::new()
        .hash_length(16)
        .personal(b"csv-ggm-com-v1\0\0")
        .to_state();
    s.update(&[rep as u8, leaf as u8]);
    s.update(seed);
    let mut out = [0u8; 16];
    out.copy_from_slice(s.finalize().as_bytes());
    out
}

fn prg_expand_into(seed: &[u8; 16], out_bytes: &mut [u8]) {
    let mut offset = 0usize;
    let mut ctr = 0u32;
    while offset < out_bytes.len() {
        let mut s = blake2b_simd::Params::new()
            .hash_length(64)
            .personal(b"csv-ggm-prg-v1\0\0")
            .to_state();
        s.update(seed);
        s.update(&ctr.to_le_bytes());
        let h = s.finalize();
        let take = (out_bytes.len() - offset).min(64);
        out_bytes[offset..offset + take].copy_from_slice(&h.as_bytes()[..take]);
        offset += take;
        ctr += 1;
    }
}

fn build_ggm_tree(root: &[u8; 16]) -> Vec<[u8; 16]> {
    let mut tree = vec![[0u8; 16]; 2 * NUM_LEAVES];
    tree[1] = *root;
    for node in 1..NUM_LEAVES {
        let (l, r) = ggm_expand_node(&tree[node]);
        tree[2 * node] = l;
        tree[2 * node + 1] = r;
    }
    tree
}

fn open_ggm_path(tree: &[[u8; 16]], missing_leaf: u8) -> [[u8; 16]; TREE_DEPTH] {
    let mut path = [[0u8; 16]; TREE_DEPTH];
    let mut node = NUM_LEAVES + (missing_leaf as usize);
    for slot in &mut path {
        *slot = tree[node ^ 1];
        node >>= 1;
    }
    path
}

fn reconstruct_ggm_leaves(path: &[[u8; 16]; TREE_DEPTH], missing_leaf: u8) -> Vec<Option<[u8; 16]>> {
    let mut tree = vec![None; 2 * NUM_LEAVES];
    let mut missing_node = NUM_LEAVES + (missing_leaf as usize);
    for &sib in path {
        tree[missing_node ^ 1] = Some(sib);
        missing_node >>= 1;
    }
    for node in 1..NUM_LEAVES {
        if let Some(seed) = tree[node] {
            let (l, r) = ggm_expand_node(&seed);
            tree[2 * node] = Some(l);
            tree[2 * node + 1] = Some(r);
        }
    }
    tree[NUM_LEAVES..2 * NUM_LEAVES].to_vec()
}

fn pack_bits(bits: &[u8], extra_rand: &[u8; 16]) -> Vec<u8> {
    let total_bits = bits.len() + ZK_MASK_BITS;
    let total_bytes = total_bits.div_ceil(8);
    let mut out = vec![0u8; total_bytes];
    for (i, &b) in bits.iter().enumerate() {
        if (b & 1) != 0 {
            out[i / 8] |= 1u8 << (i % 8);
        }
    }
    let off = bits.len();
    for i in 0..ZK_MASK_BITS {
        let b = (extra_rand[i / 8] >> (i % 8)) & 1;
        if b != 0 {
            let idx = off + i;
            out[idx / 8] |= 1u8 << (idx % 8);
        }
    }
    out
}

#[inline]
fn get_bit(bytes: &[u8], idx: usize) -> u8 {
    (bytes[idx / 8] >> (idx % 8)) & 1
}

fn fs_challenges(h_com: &[u8; 32], deltas: &[Vec<u8>], ctx_bind: &[u8]) -> [u8; TAU] {
    let mut s = blake2b_simd::Params::new()
        .hash_length(TAU)
        .personal(b"csv-vole-fs1-v1\0")
        .to_state();
    s.update(ctx_bind);
    s.update(h_com);
    for d in deltas {
        s.update(d);
    }
    let h = s.finalize();
    let mut out = [0u8; TAU];
    out.copy_from_slice(h.as_bytes());
    out
}

fn fs_gate_seed(chal: &[u8; TAU], h_com: &[u8; 32]) -> [u8; 32] {
    let mut s = blake2b_simd::Params::new()
        .hash_length(32)
        .personal(b"csv-vole-fs2-v1\0")
        .to_state();
    s.update(h_com);
    s.update(chal);
    let mut out = [0u8; 32];
    out.copy_from_slice(s.finalize().as_bytes());
    out
}

#[inline]
fn next_chi(seed: &[u8; 32], idx: usize) -> Gf128 {
    let mut s = blake2b_simd::Params::new()
        .hash_length(16)
        .personal(b"csv-vole-chi-v1\0")
        .to_state();
    s.update(seed);
    s.update(&(idx as u64).to_le_bytes());
    let h = s.finalize();
    Gf128::from_le_bytes(h.as_bytes().try_into().unwrap())
}

#[inline]
fn lift_planes_to_gf128(planes: &[[Vec<u8>; 8]], bit_idx: usize) -> Gf128 {
    let byte_idx = bit_idx / 8;
    let bit_off = bit_idx % 8;
    let mut acc: u128 = 0;
    for (rep, rep_planes) in planes.iter().enumerate() {
        let mut byte_val = 0u8;
        for (b, plane) in rep_planes.iter().enumerate() {
            byte_val |= ((plane[byte_idx] >> bit_off) & 1) << b;
        }
        acc |= (byte_val as u128) << (rep * 8);
    }
    acc
}

/// Proves satisfiability of `circuit` (evaluated on `witness_values` and `wire_values`).
pub fn prove_circuit(circuit: &Circuit, ctx_bind: &[u8]) -> VoleProof {
    prove_circuit_with_eval(
        circuit,
        &circuit.witness_values,
        &circuit.wire_values,
        ctx_bind,
    )
}

/// Proves satisfiability of a cached `circuit` given pre-evaluated `(witness_values, wire_values)`.
pub fn prove_circuit_with_eval(
    circuit: &Circuit,
    witness_values: &[u8],
    wire_values: &[u8],
    ctx_bind: &[u8],
) -> VoleProof {
    let mut zk_rand = [0u8; 16];
    rand::rng().fill_bytes(&mut zk_rand);
    let w_packed = pack_bits(witness_values, &zk_rand);
    let byte_len = w_packed.len();

    let mut roots = [[0u8; 16]; TAU];
    for r in &mut roots {
        rand::rng().fill_bytes(r);
    }

    // Parallelize across all TAU = 16 repetitions
    let rep_results: Vec<_> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..TAU)
            .map(|rep| {
                let root = roots[rep];
                let w_ref = &w_packed;
                s.spawn(move || {
                    let tree = build_ggm_tree(&root);
                    let mut coms = [[0u8; 16]; NUM_LEAVES];
                    let mut u_rep = vec![0u8; byte_len];
                    let mut planes: [Vec<u8>; 8] = std::array::from_fn(|_| vec![0u8; byte_len]);
                    let mut prg_buf = vec![0u8; byte_len];
                    for leaf in 0..NUM_LEAVES {
                        let seed = &tree[NUM_LEAVES + leaf];
                        coms[leaf] = leaf_commit(rep, leaf, seed);
                        prg_expand_into(seed, &mut prg_buf);
                        for (u, &p) in u_rep.iter_mut().zip(prg_buf.iter()) {
                            *u ^= p;
                        }
                        for b in 0..8 {
                            if ((leaf >> b) & 1) != 0 {
                                for (vp, &p) in planes[b].iter_mut().zip(prg_buf.iter()) {
                                    *vp ^= p;
                                }
                            }
                        }
                    }
                    let mut delta = vec![0u8; byte_len];
                    for i in 0..byte_len {
                        delta[i] = w_ref[i] ^ u_rep[i];
                    }
                    (tree, coms, planes, delta)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let mut trees = Vec::with_capacity(TAU);
    let mut coms_all = Vec::with_capacity(TAU);
    let mut v_planes: Vec<[Vec<u8>; 8]> = Vec::with_capacity(TAU);
    let mut deltas = Vec::with_capacity(TAU);

    let mut h_com_state = blake2b_simd::Params::new()
        .hash_length(32)
        .personal(b"csv-vole-hcom-1\0")
        .to_state();

    for (tree, coms, planes, delta) in rep_results {
        for c in &coms {
            h_com_state.update(c);
        }
        trees.push(tree);
        coms_all.push(coms);
        v_planes.push(planes);
        deltas.push(delta);
    }

    let mut h_com = [0u8; 32];
    h_com.copy_from_slice(h_com_state.finalize().as_bytes());

    let chal = fs_challenges(&h_com, &deltas, ctx_bind);
    let gate_seed = fs_gate_seed(&chal, &h_com);

    let mut sibling_paths = Vec::with_capacity(TAU);
    let mut missing_coms = Vec::with_capacity(TAU);
    for rep in 0..TAU {
        let m = chal[rep];
        sibling_paths.push(open_ggm_path(&trees[rep], m));
        missing_coms.push(coms_all[rep][m as usize]);
    }

    // Populate wire VOLE masks V[wire] (public wires remain 0)
    let mut v_wires = vec![0u128; circuit.num_wires];
    for (w_idx, &wire_id) in circuit.witness_wire_ids.iter().enumerate() {
        v_wires[wire_id] = lift_planes_to_gf128(&v_planes, w_idx);
    }
    for op in &circuit.linear_ops {
        let LinearOp::Xor { out, a, b } = *op;
        v_wires[out.0] = v_wires[a.0] ^ v_wires[b.0];
    }

    // Batch AND constraints with QuickSilver
    let mut a0: Gf128 = 0;
    let mut a1: Gf128 = 0;
    for (g_idx, ac) in circuit.and_constraints.iter().enumerate() {
        let vx = v_wires[ac.x.0];
        let vy = v_wires[ac.y.0];
        let vz = v_wires[ac.z.0];
        let x = wire_values[ac.x.0];
        let y = wire_values[ac.y.0];
        let g_a0 = gf128_mul(vx, vy);
        let mut g_a1 = vz;
        if x != 0 {
            g_a1 ^= vy;
        }
        if y != 0 {
            g_a1 ^= vx;
        }
        let chi = next_chi(&gate_seed, g_idx);
        a0 ^= gf128_mul(chi, g_a0);
        a1 ^= gf128_mul(chi, g_a1);
    }

    let mut u_mask: Gf128 = 0;
    let mut v_mask: Gf128 = 0;
    let off = circuit.num_witness;
    for k in 0..ZK_MASK_BITS {
        let bit = get_bit(&w_packed, off + k);
        if bit != 0 {
            u_mask |= 1u128 << k;
        }
        let vk = lift_planes_to_gf128(&v_planes, off + k);
        v_mask ^= gf128_mul(vk, 1u128 << k);
    }

    VoleProof {
        h_com,
        deltas,
        sibling_paths,
        missing_coms,
        a0_masked: a0 ^ v_mask,
        a1_masked: a1 ^ u_mask,
    }
}

/// Verifies a VOLEitH + QuickSilver proof against `circuit` (no public wires).
pub fn verify_circuit(circuit: &Circuit, proof: &VoleProof, ctx_bind: &[u8]) -> Result<(), &'static str> {
    verify_circuit_with_publics(circuit, &[], proof, ctx_bind)
}

/// Verifies a VOLEitH + QuickSilver proof against a cached `circuit` with `public_bits`.
pub fn verify_circuit_with_publics(
    circuit: &Circuit,
    public_bits: &[u8],
    proof: &VoleProof,
    ctx_bind: &[u8],
) -> Result<(), &'static str> {
    if public_bits.len() != circuit.num_public {
        return Err("public_bits length mismatch");
    }
    let total_bits = circuit.num_witness + ZK_MASK_BITS;
    let byte_len = total_bits.div_ceil(8);
    if proof.deltas.len() != TAU
        || proof.sibling_paths.len() != TAU
        || proof.missing_coms.len() != TAU
        || proof.deltas.iter().any(|d| d.len() != byte_len)
    {
        return Err("malformed VOLE proof dimensions");
    }

    let chal = fs_challenges(&proof.h_com, &proof.deltas, ctx_bind);
    let gate_seed = fs_gate_seed(&chal, &proof.h_com);

    // Parallelize GGM leaf reconstruction & PRG expansion across all TAU = 16 repetitions
    let rep_results: Vec<Result<([Vec<u8>; 8], Vec<[u8; 16]>), &'static str>> =
        std::thread::scope(|s| {
            let handles: Vec<_> = (0..TAU)
                .map(|rep| {
                    let m = chal[rep];
                    let path = &proof.sibling_paths[rep];
                    let missing_com = proof.missing_coms[rep];
                    let delta_rep = &proof.deltas[rep];
                    s.spawn(move || {
                        let leaves = reconstruct_ggm_leaves(path, m);
                        let mut planes: [Vec<u8>; 8] = std::array::from_fn(|_| vec![0u8; byte_len]);
                        let mut coms = vec![[0u8; 16]; NUM_LEAVES];
                        let mut prg_buf = vec![0u8; byte_len];
                        for leaf in 0..NUM_LEAVES {
                            if leaf == m as usize {
                                coms[leaf] = missing_com;
                                continue;
                            }
                            let seed = leaves[leaf].ok_or("missing GGM leaf")?;
                            coms[leaf] = leaf_commit(rep, leaf, &seed);
                            prg_expand_into(&seed, &mut prg_buf);
                            let k = (leaf as u8) ^ m;
                            for b in 0..8 {
                                if ((k >> b) & 1) != 0 {
                                    for (qp, &p) in planes[b].iter_mut().zip(prg_buf.iter()) {
                                        *qp ^= p;
                                    }
                                }
                            }
                        }
                        for b in 0..8 {
                            if ((m >> b) & 1) != 0 {
                                for (qp, &d) in planes[b].iter_mut().zip(delta_rep.iter()) {
                                    *qp ^= d;
                                }
                            }
                        }
                        Ok((planes, coms))
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });

    let mut q_planes: Vec<[Vec<u8>; 8]> = Vec::with_capacity(TAU);
    let mut h_com_state = blake2b_simd::Params::new()
        .hash_length(32)
        .personal(b"csv-vole-hcom-1\0")
        .to_state();

    for res in rep_results {
        let (planes, coms) = res?;
        for c in &coms {
            h_com_state.update(c);
        }
        q_planes.push(planes);
    }

    let mut expected_h_com = [0u8; 32];
    expected_h_com.copy_from_slice(h_com_state.finalize().as_bytes());
    if expected_h_com != proof.h_com {
        return Err("VOLE GGM commitment mismatch");
    }

    let mut delta_full: Gf128 = 0;
    for (rep, &m) in chal.iter().enumerate() {
        delta_full |= (m as u128) << (rep * 8);
    }

    let mut q_wires = vec![0u128; circuit.num_wires];
    q_wires[WIRE_ZERO.0] = 0;
    q_wires[WIRE_ONE.0] = delta_full;
    for (i, &w_id) in circuit.public_wire_ids.iter().enumerate() {
        if (public_bits[i] & 1) != 0 {
            q_wires[w_id] = delta_full;
        }
    }
    for (w_idx, &wire_id) in circuit.witness_wire_ids.iter().enumerate() {
        q_wires[wire_id] = lift_planes_to_gf128(&q_planes, w_idx);
    }
    for op in &circuit.linear_ops {
        let LinearOp::Xor { out, a, b } = *op;
        q_wires[out.0] = q_wires[a.0] ^ q_wires[b.0];
    }

    let mut b_acc: Gf128 = 0;
    for (g_idx, ac) in circuit.and_constraints.iter().enumerate() {
        let qx = q_wires[ac.x.0];
        let qy = q_wires[ac.y.0];
        let qz = q_wires[ac.z.0];
        let b_g = gf128_mul(qx, qy) ^ gf128_mul(delta_full, qz);
        let chi = next_chi(&gate_seed, g_idx);
        b_acc ^= gf128_mul(chi, b_g);
    }

    let mut q_mask: Gf128 = 0;
    let off = circuit.num_witness;
    for k in 0..ZK_MASK_BITS {
        let qk = lift_planes_to_gf128(&q_planes, off + k);
        q_mask ^= gf128_mul(qk, 1u128 << k);
    }

    let lhs = proof.a0_masked ^ gf128_mul(delta_full, proof.a1_masked);
    let rhs = b_acc ^ q_mask;
    if lhs != rhs {
        return Err("VOLE QuickSilver gate check failed");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn voleith_proves_and_verifies_and_rejects_bad_witness() {
        let mut c = Circuit::new();
        let a = c.alloc_witness_u64_le(700);
        let b = c.alloc_witness_u64_le(290);
        let fee = c.alloc_witness_u64_le(10);
        let in_v = c.alloc_witness_u64_le(1000);
        let (s1, c1) = c.add_u64(&a, &b);
        let (s2, c2) = c.add_u64(&s1, &fee);
        c.assert_zero(c1);
        c.assert_zero(c2);
        c.assert_eq_u64(&s2, &in_v);

        let proof = prove_circuit(&c, b"test-ctx");
        verify_circuit(&c, &proof, b"test-ctx").unwrap();
        assert!(verify_circuit(&c, &proof, b"wrong-ctx").is_err());

        let mut bad = Circuit::new();
        let ba = bad.alloc_witness_u64_le(701);
        let bb = bad.alloc_witness_u64_le(290);
        let bfee = bad.alloc_witness_u64_le(10);
        let bin_v = bad.alloc_witness_u64_le(1000);
        let (bs1, bc1) = bad.add_u64(&ba, &bb);
        let (bs2, bc2) = bad.add_u64(&bs1, &bfee);
        bad.assert_zero(bc1);
        bad.assert_zero(bc2);
        bad.assert_eq_u64(&bs2, &bin_v);
        let bad_proof = prove_circuit(&bad, b"test-ctx");
        assert!(verify_circuit(&bad, &bad_proof, b"test-ctx").is_err());
    }
}
