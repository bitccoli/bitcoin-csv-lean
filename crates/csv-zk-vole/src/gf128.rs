//! Binary extension field GF(2^128) modulo x^128 + x^7 + x^2 + x + 1.

/// Element of GF(2^128) represented as a little-endian 128-bit integer.
pub type Gf128 = u128;

/// Multiplies two GF(2^128) elements modulo x^128 + x^7 + x^2 + x + 1.
#[inline]
pub fn gf128_mul(mut a: Gf128, mut b: Gf128) -> Gf128 {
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

/// Embeds an 8-bit element (0..255) into GF(2^128).
#[inline]
pub fn gf128_from_u8(x: u8) -> Gf128 {
    x as u128
}

/// Multiplies a GF(2^128) element by a bit in {0, 1}.
#[inline]
pub fn gf128_scale_bit(a: Gf128, bit: u8) -> Gf128 {
    if (bit & 1) != 0 {
        a
    } else {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gf128_field_laws() {
        let a: Gf128 = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;
        let b: Gf128 = 0x8000_0000_0000_0000_0000_0000_0000_0001;
        let c: Gf128 = 0xdead_beef_cafe_babe_1122_3344_5566_7788;
        assert_eq!(gf128_mul(a, 1), a);
        assert_eq!(gf128_mul(a, 0), 0);
        assert_eq!(gf128_mul(a, b), gf128_mul(b, a));
        assert_eq!(gf128_mul(gf128_mul(a, b), c), gf128_mul(a, gf128_mul(b, c)));
        assert_eq!(gf128_mul(a, b ^ c), gf128_mul(a, b) ^ gf128_mul(a, c));
    }
}
