//! Binary extension field GF(2^128) modulo x^128 + x^7 + x^2 + x + 1.

/// Element of GF(2^128) represented as a little-endian 128-bit integer.
pub type Gf128 = u128;

/// Portable scalar GF(2^128) multiplication (fallback).
#[inline]
pub fn gf128_mul_scalar(mut a: Gf128, mut b: Gf128) -> Gf128 {
    let mut res: u128 = 0;
    const POLY: u128 = 0x87; // x^7 + x^2 + x + 1
    for _ in 0..128 {
        if (b & 1) != 0 {
            res ^= a;
        }
        let hi = a >> 127;
        a <<= 1;
        if hi != 0 {
            a ^= POLY;
        }
        b >>= 1;
    }
    res
}

/// Hardware-accelerated GF(2^128) multiplication on aarch64 using NEON `vmull_p64`.
#[cfg(target_arch = "aarch64")]
#[inline]
pub fn gf128_mul(a: Gf128, b: Gf128) -> Gf128 {
    use std::arch::aarch64::vmull_p64;
    let a_lo = a as u64;
    let a_hi = (a >> 64) as u64;
    let b_lo = b as u64;
    let b_hi = (b >> 64) as u64;

    // SAFETY: `vmull_p64` (AES/PMULL) is baseline on Apple Silicon / ARMv8-A crypto.
    unsafe {
        let p0 = vmull_p64(a_lo, b_lo);
        let p1 = vmull_p64(a_lo, b_hi) ^ vmull_p64(a_hi, b_lo);
        let p2 = vmull_p64(a_hi, b_hi);

        let lo = p0 ^ (p1 << 64);
        let hi = p2 ^ (p1 >> 64);

        // Reduce hi * 2^128 mod (x^128 + x^7 + x^2 + x + 1), where 2^128 ≡ 0x87
        let q1 = vmull_p64((hi >> 64) as u64, 0x87);
        let hi_rem = (hi as u64) ^ ((q1 >> 64) as u64);
        let q0 = vmull_p64(hi_rem, 0x87);
        lo ^ (q1 << 64) ^ q0
    }
}

/// Fallback GF(2^128) multiplication on non-aarch64 targets.
#[cfg(not(target_arch = "aarch64"))]
#[inline]
pub fn gf128_mul(a: Gf128, b: Gf128) -> Gf128 {
    gf128_mul_scalar(a, b)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gf128_field_laws_and_hw_matches_scalar() {
        let a: Gf128 = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;
        let b: Gf128 = 0x8000_0000_0000_0000_0000_0000_0000_0001;
        let c: Gf128 = 0xdead_beef_cafe_babe_1122_3344_5566_7788;
        assert_eq!(gf128_mul(a, b), gf128_mul_scalar(a, b));
        assert_eq!(gf128_mul(a, c), gf128_mul_scalar(a, c));
        assert_eq!(gf128_mul(b, c), gf128_mul_scalar(b, c));
        assert_eq!(gf128_mul(a, 1), a);
        assert_eq!(gf128_mul(a, 0), 0);
        assert_eq!(gf128_mul(a, b), gf128_mul(b, a));
        assert_eq!(gf128_mul(gf128_mul(a, b), c), gf128_mul(a, gf128_mul(b, c)));
        assert_eq!(gf128_mul(a, b ^ c), gf128_mul(a, b) ^ gf128_mul(a, c));
    }
}
