// SPDX-License-Identifier: Apache-2.0
//! An exact rational number: a numerator and a positive denominator, always reduced.
//!
//! The arithmetic is checked. Each of [`Fraction::checked_add`], [`Fraction::checked_sub`],
//! [`Fraction::checked_mul`], [`Fraction::checked_div`], [`Fraction::checked_mul_add`] and
//! [`Fraction::checked_mul_sub`] returns `None` exactly when the reduced result does not fit, and
//! the algorithms of this module turn that `None` into [`LpError::TooLarge`]. There are no `+`,
//! `-`, `*` or `/` operators: an operator could only report overflow by panicking. A product
//! cross-reduces first (`a/b · c/d` divides `a` and `d` by their gcd, and `c` and `b` by theirs), so
//! what is left is already reduced; a sum divides by the gcd of the denominators first (Knuth,
//! *Seminumerical Algorithms*, §4.5.1). When a step inside a sum, or the product inside
//! `v ± a·b`, outgrows 128 bits although the result may fit, the operation is done again on
//! integers of up to 512 bits, held on the stack, by the same method, so no result that fits is
//! refused; every gcd and every division in it is still by a number of at most 128 bits. When the
//! numerators and denominators of both operands fit 64 bits, a product and a sum take a faster
//! path: gcds on 64-bit numbers, and products into 128 bits that cannot overflow.
//! Comparison is exact for every pair of values, through a 256-bit product when the 128-bit one
//! overflows.
//!
//! Lean counterpart: Mathlib's `ℚ`.

use super::LpError;
use std::cmp::Ordering;
use std::fmt;
use std::num::IntErrorKind;
use std::str::FromStr;

/// An exact rational number `num/den`, reduced, with `den > 0`.
///
/// The numerator is never `i128::MIN`, so every numerator can be negated: a result that would
/// need it is too large. Equal values have equal fields, since the reduced form is unique.
/// Printed as `3/2`, or `3` when the denominator is 1, and read back from the same text.
///
/// # Examples
///
/// ```
/// use algodesign::lp::Fraction;
///
/// let half: Fraction = "1/2".parse().unwrap();
/// let third = Fraction::new(2, 6).unwrap();
/// assert_eq!(half.checked_add(third).unwrap().to_string(), "5/6");
/// assert!(third < half);
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Fraction {
    /// The numerator, never `i128::MIN`.
    num: i128,
    /// The denominator, positive, sharing no factor with the numerator.
    den: i128,
}

impl Fraction {
    /// Zero, `0/1`.
    pub const ZERO: Fraction = Fraction { num: 0, den: 1 };

    /// The fraction `num/den`, reduced, with the sign moved to the numerator.
    ///
    /// # Errors
    ///
    /// [`LpError::ZeroDenominator`] if `den` is 0; [`LpError::TooLarge`] if the reduced numerator
    /// is `i128::MIN` or the reduced denominator is `2^127`.
    pub fn new(num: i128, den: i128) -> Result<Fraction, LpError> {
        if den == 0 {
            return Err(LpError::ZeroDenominator);
        }
        let (n, d) = (num.unsigned_abs(), den.unsigned_abs());
        let g = gcd(n, d);
        let num = signed((num < 0) != (den < 0), n / g).ok_or(LpError::TooLarge)?;
        let den = signed(false, d / g).ok_or(LpError::TooLarge)?;
        Ok(Fraction { num, den })
    }

    /// The numerator, carrying the sign.
    #[must_use]
    pub const fn num(self) -> i128 {
        self.num
    }

    /// The denominator, always positive.
    #[must_use]
    pub const fn den(self) -> i128 {
        self.den
    }

    /// `self + other`, or `None` if it does not fit.
    ///
    /// Cost: two gcds and a few multiplications; one addition when both are integers. A step that
    /// outgrows 128 bits is done again on 512-bit integers.
    #[must_use]
    #[inline]
    pub fn checked_add(self, other: Fraction) -> Option<Fraction> {
        // Two integers whose sum fits take the short path inline; the rest is one call away.
        if self.den == 1 && other.den == 1 {
            if let Some(num) = self.num.checked_add(other.num).filter(|&n| n != i128::MIN) {
                return Some(Fraction { num, den: 1 });
            }
        }
        self.add_general(other)
    }

    /// `self + other` for any pair, the body of [`Fraction::checked_add`].
    #[inline(never)]
    fn add_general(self, other: Fraction) -> Option<Fraction> {
        let fast = if self.den == 1 && other.den == 1 {
            self.num.checked_add(other.num).and_then(integer)
        } else {
            self.sum(other, i128::checked_add)
        };
        fast.or_else(|| exact_sum(self, wide(other), false))
    }

    /// `self - other`, or `None` if it does not fit.
    ///
    /// Cost: two gcds and a few multiplications; one subtraction when both are integers. A step
    /// that outgrows 128 bits is done again on 512-bit integers.
    #[must_use]
    pub fn checked_sub(self, other: Fraction) -> Option<Fraction> {
        let fast = if self.den == 1 && other.den == 1 {
            self.num.checked_sub(other.num).and_then(integer)
        } else {
            self.sum(other, i128::checked_sub)
        };
        fast.or_else(|| exact_sum(self, wide(other), true))
    }

    /// `self + a · b` in one step, or `None` if it does not fit, even when `a · b` alone does not.
    ///
    /// Cost: as [`Fraction::checked_mul`] then [`Fraction::checked_add`].
    #[must_use]
    pub fn checked_mul_add(self, a: Fraction, b: Fraction) -> Option<Fraction> {
        match a.checked_mul(b) {
            Some(product) => self.checked_add(product),
            None => exact_sum(self, wide_product(a, b), false),
        }
    }

    /// `self - a · b` in one step, or `None` if it does not fit, even when `a · b` alone does not.
    ///
    /// Cost: as [`Fraction::checked_mul`] then [`Fraction::checked_sub`].
    #[must_use]
    pub fn checked_mul_sub(self, a: Fraction, b: Fraction) -> Option<Fraction> {
        match a.checked_mul(b) {
            Some(product) => self.checked_sub(product),
            None => exact_sum(self, wide_product(a, b), true),
        }
    }

    /// `self · other`, or `None` if the reduced product does not fit.
    ///
    /// Cost: two gcds and two multiplications; one multiplication when both are integers.
    #[must_use]
    pub fn checked_mul(self, other: Fraction) -> Option<Fraction> {
        if self.den == 1 && other.den == 1 {
            return integer(self.num.checked_mul(other.num)?);
        }
        if let (Some(a), Some(b), Some(c), Some(d)) = (
            small(self.num),
            small(self.den),
            small(other.num),
            small(other.den),
        ) {
            return Some(small_mul(a, b, c, d));
        }
        if self.num == 0 || other.num == 0 {
            return Some(Fraction::ZERO);
        }
        // a/b · c/d: a and d share g1, c and b share g2; what is left shares nothing.
        let g1 = magnitude_gcd(self.num, other.den);
        let g2 = magnitude_gcd(other.num, self.den);
        let num = (self.num / g1).checked_mul(other.num / g2)?;
        let den = (self.den / g2).checked_mul(other.den / g1)?;
        fraction(num, den)
    }

    /// `self / other`, or `None` if `other` is 0 or the reduced quotient does not fit.
    ///
    /// Cost: as [`Fraction::checked_mul`].
    #[must_use]
    pub fn checked_div(self, other: Fraction) -> Option<Fraction> {
        if other.num == 0 {
            return None;
        }
        // The reciprocal is reduced already; the numerator is never i128::MIN, so it negates.
        let reciprocal = if other.num < 0 {
            Fraction {
                num: -other.den,
                den: -other.num,
            }
        } else {
            Fraction {
                num: other.den,
                den: other.num,
            }
        };
        self.checked_mul(reciprocal)
    }

    /// `a/b ± c/d` by Knuth's method: with `g = gcd(b, d)`, the numerator `t = a·(d/g) ± c·(b/g)`
    /// shares with the denominator only what it shares with `g`.
    fn sum(self, other: Fraction, op: fn(i128, i128) -> Option<i128>) -> Option<Fraction> {
        if let (Some(a), Some(b), Some(c), Some(d)) = (
            small(self.num),
            small(self.den),
            small(other.num),
            small(other.den),
        ) {
            // Each product is below 2^126 in magnitude, so `op` cannot overflow.
            let g = gcd64(b.unsigned_abs(), d.unsigned_abs()) as i64;
            let t = op(
                i128::from(a) * i128::from(d / g),
                i128::from(c) * i128::from(b / g),
            )?;
            let g2 = if g == 1 {
                1
            } else {
                gcd64(
                    (t.unsigned_abs() % u128::from(g.unsigned_abs())) as u64,
                    g.unsigned_abs(),
                ) as i64
            };
            let num = if g2 == 1 { t } else { t / i128::from(g2) };
            return fraction(num, i128::from(b / g) * i128::from(d / g2));
        }
        let g = magnitude_gcd(self.den, other.den);
        let t = op(
            self.num.checked_mul(other.den / g)?,
            other.num.checked_mul(self.den / g)?,
        )?;
        let g2 = magnitude_gcd(t, g);
        fraction(t / g2, (self.den / g).checked_mul(other.den / g2)?)
    }
}

/// A reduced fraction `±p/q` whose parts may outgrow 128 bits: the sign, then `p` and `q > 0`.
type WideFraction = (bool, Wide, Wide);

/// A fraction as a [`WideFraction`].
fn wide(v: Fraction) -> WideFraction {
    (
        v.num < 0,
        Wide::from(v.num.unsigned_abs()),
        Wide::from(v.den.unsigned_abs()),
    )
}

/// The product `a · b`, cross-reduced as in [`Fraction::checked_mul`], so it is reduced; each part
/// is below `2^254`.
fn wide_product(a: Fraction, b: Fraction) -> WideFraction {
    if a.num == 0 || b.num == 0 {
        return (false, Wide::ZERO, Wide::from(1));
    }
    let g1 = magnitude_gcd(a.num, b.den).unsigned_abs();
    let g2 = magnitude_gcd(b.num, a.den).unsigned_abs();
    let p = Wide::from(a.num.unsigned_abs() / g1).mul(&Wide::from(b.num.unsigned_abs() / g2));
    let q = Wide::from(a.den.unsigned_abs() / g2).mul(&Wide::from(b.den.unsigned_abs() / g1));
    ((a.num < 0) != (b.num < 0), p, q)
}

/// `v ± p/q` by Knuth's method, as in `Fraction::sum`, for a reduced `p/q` with parts below
/// `2^254`; `None` if the reduced result does not fit. With `g = gcd(v.den, q)`, the numerator
/// `t = v.num·(q/g) ± p·(v.den/g)` is below `2^382`, shares with the denominator only what it
/// shares with `g`, and every gcd and division is by `g` or a divisor of it, below `2^127`.
fn exact_sum(v: Fraction, (negative, p, q): WideFraction, subtract: bool) -> Option<Fraction> {
    let vd = v.den.unsigned_abs();
    let g = gcd(vd, q.div_rem(vd).1);
    let left = q.div_rem(g).0.mul(&Wide::from(v.num.unsigned_abs()));
    let right = p.mul(&Wide::from(vd / g));
    let (t_negative, t) = signed_sum(v.num < 0, left, negative != subtract, right);
    if t == Wide::ZERO {
        return Some(Fraction::ZERO);
    }
    let g2 = gcd(g, t.div_rem(g).1);
    let num = signed(t_negative, t.div_rem(g2).0.to_u128()?)?;
    let den = signed(false, (vd / g).checked_mul(q.div_rem(g2).0.to_u128()?)?)?;
    Some(Fraction { num, den })
}

/// A sum of products `a · b` of fractions, added in order and kept exact. Each partial sum is a
/// [`Fraction`] while it fits. From the first one that does not, the sum goes on as a
/// [`WideFraction`] in lowest terms, each step by Knuth's method on 1024-bit integers. A step fails
/// only when a part of the partial sum, in lowest terms, reaches `2^512`; with integer factors
/// that cannot happen, since `k` products of numbers below `2^127` add up to less than
/// `k · 2^254`.
#[derive(Debug, Clone, Copy)]
pub(super) struct ExactSum(Partial);

/// A partial sum of an [`ExactSum`].
#[derive(Debug, Clone, Copy)]
enum Partial {
    /// A partial sum that fits a [`Fraction`].
    Narrow(Fraction),
    /// A partial sum that did not fit, or one after it; parts below `2^512`.
    Wide(WideFraction),
}

impl ExactSum {
    /// The empty sum.
    pub(super) const ZERO: ExactSum = ExactSum(Partial::Narrow(Fraction::ZERO));

    /// The sum with `a · b` added, or `None` if a part of it, in lowest terms, reaches `2^512`.
    pub(super) fn mul_add(self, a: Fraction, b: Fraction) -> Option<ExactSum> {
        let next = match self.0 {
            Partial::Narrow(v) => match v.checked_mul_add(a, b) {
                Some(sum) => Partial::Narrow(sum),
                None => Partial::Wide(wide_sum(wide(v), wide_product(a, b))?),
            },
            Partial::Wide(s) => Partial::Wide(wide_sum(s, wide_product(a, b))?),
        };
        Some(ExactSum(next))
    }

    /// The sum, or `None` if it does not fit a [`Fraction`].
    pub(super) fn value(self) -> Option<Fraction> {
        match self.0 {
            Partial::Narrow(v) => Some(v),
            Partial::Wide((negative, p, q)) => {
                let num = signed(negative, p.to_u128()?)?;
                let den = signed(false, q.to_u128()?)?;
                Some(Fraction { num, den })
            }
        }
    }
}

/// `s + p/q` for a reduced `s` with parts below `2^512` and a reduced `p/q` with parts below
/// `2^254`, in lowest terms, or `None` if a part of the result reaches `2^512`. By Knuth's method,
/// as in `Fraction::sum`: with `g = gcd(s.den, q)`, the numerator `t = s.num·(q/g) ± p·(s.den/g)`
/// shares with the denominator only what it shares with `g`. Every intermediate is below `2^767`.
fn wide_sum(
    (s_negative, n, d): WideFraction,
    (negative, p, q): WideFraction,
) -> Option<WideFraction> {
    let widen = |w: Wide| -> Double { w.resize().unwrap_or(Double::ZERO) };
    let (n, d, p, q) = (widen(n), widen(d), widen(p), widen(q));
    let g = wide_gcd(d, q);
    let (left, right) = (n.mul(&q.div(&g)), p.mul(&d.div(&g)));
    let (t_negative, t) = signed_sum(s_negative, left, negative, right);
    if t == Double::ZERO {
        return Some((false, Wide::ZERO, Wide::from(1)));
    }
    let g2 = wide_gcd(t, g);
    let num = t.div(&g2).resize()?;
    let den = d.div(&g).mul(&q.div(&g2)).resize()?;
    Some((t_negative, num, den))
}

/// `(±a) + (±b)` for two signed magnitudes, as a sign and a magnitude.
fn signed_sum<const L: usize>(
    a_negative: bool,
    a: Wide<L>,
    b_negative: bool,
    b: Wide<L>,
) -> (bool, Wide<L>) {
    if a_negative == b_negative {
        return (a_negative, a.add(&b));
    }
    match a.cmp(&b) {
        Ordering::Less => (b_negative, b.sub(&a)),
        _ => (a_negative, a.sub(&b)),
    }
}

/// A magnitude below `2^(64·L)`, for the rare step whose numbers outgrow 128 bits: `L` 64-bit
/// limbs, lowest first, on the stack; 512 bits unless said otherwise. Every caller keeps its
/// results below `2^(64·L)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Wide<const L: usize = 8>([u64; L]);

/// The integers an [`ExactSum`] step computes on: 1024 bits, room for the product of a part of
/// the sum, below `2^512`, and a part of a product of two fractions, below `2^254`.
type Double = Wide<16>;

impl<const L: usize> From<u128> for Wide<L> {
    fn from(v: u128) -> Wide<L> {
        let mut limbs = [0u64; L];
        limbs[0] = v as u64;
        limbs[1] = (v >> 64) as u64;
        Wide(limbs)
    }
}

impl<const L: usize> Wide<L> {
    /// Zero.
    const ZERO: Wide<L> = Wide([0; L]);

    /// The product, for factors whose product is below `2^(64·L)`.
    fn mul(&self, other: &Wide<L>) -> Wide<L> {
        let mut out = [0u64; L];
        for (i, &a) in self.0.iter().enumerate() {
            if a == 0 {
                continue;
            }
            let mut carry = 0u128;
            for (j, &b) in other.0.iter().enumerate().take(L - i) {
                let t = u128::from(a) * u128::from(b) + u128::from(out[i + j]) + carry;
                out[i + j] = t as u64;
                carry = t >> 64;
            }
        }
        Wide(out)
    }

    /// The sum, for terms whose sum is below `2^(64·L)`.
    fn add(&self, other: &Wide<L>) -> Wide<L> {
        let mut out = [0u64; L];
        let mut carry = 0u128;
        for (i, slot) in out.iter_mut().enumerate() {
            let t = u128::from(self.0[i]) + u128::from(other.0[i]) + carry;
            *slot = t as u64;
            carry = t >> 64;
        }
        Wide(out)
    }

    /// `self - other`, for `self ≥ other`.
    fn sub(&self, other: &Wide<L>) -> Wide<L> {
        let mut out = [0u64; L];
        let mut borrow = false;
        for (i, slot) in out.iter_mut().enumerate() {
            let (d, b1) = self.0[i].overflowing_sub(other.0[i]);
            let (d, b2) = d.overflowing_sub(u64::from(borrow));
            *slot = d;
            borrow = b1 || b2;
        }
        Wide(out)
    }

    /// The quotient and remainder by `d`, for `0 < d < 2^127`: 64 bits at a time when `d` fits
    /// 64 bits, otherwise one bit at a time from the highest set bit. The remainder stays below
    /// `d`, so shifting it left by one bit, or by 64 bits when `d < 2^64`, cannot overflow.
    fn div_rem(&self, d: u128) -> (Wide<L>, u128) {
        let mut q = [0u64; L];
        let mut r = 0u128;
        if d >> 64 == 0 {
            for i in (0..L).rev() {
                let cur = (r << 64) | u128::from(self.0[i]);
                q[i] = (cur / d) as u64;
                r = cur % d;
            }
            return (Wide(q), r);
        }
        let top = self.bits();
        for bit in (0..top).rev() {
            r = (r << 1) | u128::from(self.bit(bit));
            if r >= d {
                r -= d;
                q[bit / 64] |= 1 << (bit % 64);
            }
        }
        (Wide(q), r)
    }

    /// The quotient by `d`, for `0 < d < 2^(64·L - 1)`: one bit at a time from the highest set
    /// bit, as in [`Wide::div_rem`], with a remainder as wide as `d`.
    fn div(&self, d: &Wide<L>) -> Wide<L> {
        let mut q = [0u64; L];
        let mut r = Wide::<L>::ZERO;
        for bit in (0..self.bits()).rev() {
            r = r.shl(1);
            r.0[0] |= self.bit(bit);
            if r >= *d {
                r = r.sub(d);
                q[bit / 64] |= 1 << (bit % 64);
            }
        }
        Wide(q)
    }

    /// The number of bits up to the highest set bit; 0 for zero.
    fn bits(&self) -> usize {
        self.0
            .iter()
            .rposition(|&x| x != 0)
            .map_or(0, |i| 64 * i + 64 - self.0[i].leading_zeros() as usize)
    }

    /// Bit `i`, as 0 or 1.
    fn bit(&self, i: usize) -> u64 {
        (self.0[i / 64] >> (i % 64)) & 1
    }

    /// The number of zero bits below the lowest set bit, for a value that is not zero.
    fn trailing_zeros(&self) -> usize {
        let i = self.0.iter().position(|&x| x != 0).unwrap_or(0);
        64 * i + self.0[i].trailing_zeros() as usize
    }

    /// `self · 2^k`, for a product below `2^(64·L)`.
    fn shl(&self, k: usize) -> Wide<L> {
        let (limbs, bits) = (k / 64, k % 64);
        let mut out = [0u64; L];
        for i in (limbs..L).rev() {
            out[i] = self.0[i - limbs] << bits;
            if bits > 0 && i > limbs {
                out[i] |= self.0[i - limbs - 1] >> (64 - bits);
            }
        }
        Wide(out)
    }

    /// `self / 2^k`, rounded down.
    fn shr(&self, k: usize) -> Wide<L> {
        let (limbs, bits) = (k / 64, k % 64);
        let mut out = [0u64; L];
        for (i, slot) in out.iter_mut().enumerate().take(L.saturating_sub(limbs)) {
            *slot = self.0[i + limbs] >> bits;
            if bits > 0 && i + limbs + 1 < L {
                *slot |= self.0[i + limbs + 1] << (64 - bits);
            }
        }
        Wide(out)
    }

    /// The same value on `M` limbs, if it is below `2^(64·M)`.
    fn resize<const M: usize>(&self) -> Option<Wide<M>> {
        let mut out = [0u64; M];
        for (i, &x) in self.0.iter().enumerate() {
            match out.get_mut(i) {
                Some(slot) => *slot = x,
                None if x != 0 => return None,
                None => {}
            }
        }
        Some(Wide(out))
    }

    /// The value, if it is below `2^128`.
    fn to_u128(self) -> Option<u128> {
        self.0[2..]
            .iter()
            .all(|&x| x == 0)
            .then(|| u128::from(self.0[0]) | (u128::from(self.0[1]) << 64))
    }
}

impl<const L: usize> PartialOrd for Wide<L> {
    fn partial_cmp(&self, other: &Wide<L>) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<const L: usize> Ord for Wide<L> {
    fn cmp(&self, other: &Wide<L>) -> Ordering {
        self.0.iter().rev().cmp(other.0.iter().rev())
    }
}

/// The greatest common divisor of two wide magnitudes, by Stein's binary method as in [`gcd`];
/// `wide_gcd(0, b) = b`.
fn wide_gcd<const L: usize>(mut a: Wide<L>, mut b: Wide<L>) -> Wide<L> {
    if a == Wide::ZERO {
        return b;
    }
    if b == Wide::ZERO {
        return a;
    }
    let shift = a.trailing_zeros().min(b.trailing_zeros());
    a = a.shr(a.trailing_zeros());
    loop {
        b = b.shr(b.trailing_zeros());
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b = b.sub(&a);
        if b == Wide::ZERO {
            return a.shl(shift);
        }
    }
}

/// The value, if it fits an `i64`: the fast path computes with 64-bit gcds and divisions and
/// multiplies into 128 bits, where no product can overflow.
fn small(v: i128) -> Option<i64> {
    i64::try_from(v).ok()
}

/// `a/b · c/d` for parts that fit an `i64`, `b, d > 0`, cross-reduced: it always fits.
fn small_mul(a: i64, b: i64, c: i64, d: i64) -> Fraction {
    if a == 0 || c == 0 {
        return Fraction::ZERO;
    }
    // Each gcd divides a positive denominator below 2^63, so it fits an `i64`.
    let g1 = gcd64(a.unsigned_abs(), d.unsigned_abs()) as i64;
    let g2 = gcd64(c.unsigned_abs(), b.unsigned_abs()) as i64;
    Fraction {
        num: i128::from(a / g1) * i128::from(c / g2),
        den: i128::from(b / g2) * i128::from(d / g1),
    }
}

/// The greatest common divisor of two `u64`s, by Stein's binary method; `gcd64(0, b) = b`.
fn gcd64(mut a: u64, mut b: u64) -> u64 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

/// The value `num/1`, or `None` if `num` is `i128::MIN`.
fn integer(num: i128) -> Option<Fraction> {
    fraction(num, 1)
}

/// The already reduced pair `num/den` with `den > 0`, or `None` if `num` is `i128::MIN`.
fn fraction(num: i128, den: i128) -> Option<Fraction> {
    (num != i128::MIN).then_some(Fraction { num, den })
}

/// The value with this sign and magnitude, or `None` if the magnitude is above `i128::MAX`.
fn signed(negative: bool, magnitude: u128) -> Option<i128> {
    let v = i128::try_from(magnitude).ok()?;
    Some(if negative { -v } else { v })
}

/// The gcd of `|a|` and `b`, for `b > 0`; it divides both and fits an `i128`.
fn magnitude_gcd(a: i128, b: i128) -> i128 {
    // At most b, so it fits.
    gcd(a.unsigned_abs(), b.unsigned_abs()) as i128
}

/// The greatest common divisor, by Stein's binary method; `gcd(0, b) = b`.
pub(super) fn gcd(mut a: u128, mut b: u128) -> u128 {
    if (a | b) >> 64 == 0 {
        return u128::from(gcd64(a as u64, b as u64));
    }
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

/// The full 256-bit product of two `u128`s, as (high, low) halves.
pub(super) fn wide_mul(a: u128, b: u128) -> (u128, u128) {
    const LOW: u128 = u64::MAX as u128;
    let (a1, a0) = (a >> 64, a & LOW);
    let (b1, b0) = (b >> 64, b & LOW);
    let (p00, p01, p10, p11) = (a0 * b0, a0 * b1, a1 * b0, a1 * b1);
    // At most 3 · (2^64 - 1), so the middle column cannot overflow.
    let mid = (p00 >> 64) + (p01 & LOW) + (p10 & LOW);
    let low = (p00 & LOW) | (mid << 64);
    let high = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    (high, low)
}

impl Ord for Fraction {
    /// By cross-multiplication, `a/b` against `c/d` as `a·d` against `c·b`, exact for all values.
    #[inline]
    fn cmp(&self, other: &Fraction) -> Ordering {
        // Equal denominators compare inline; the rest is one call away.
        if self.den == other.den {
            return self.num.cmp(&other.num);
        }
        self.cmp_general(other)
    }
}

impl Fraction {
    /// The body of `Ord::cmp` for unequal denominators.
    #[inline(never)]
    fn cmp_general(&self, other: &Fraction) -> Ordering {
        if let (Some(l), Some(r)) = (
            self.num.checked_mul(other.den),
            other.num.checked_mul(self.den),
        ) {
            return l.cmp(&r);
        }
        // The products overflow: compare the signs, then the magnitudes in 256 bits.
        let (s, o) = (self.num.signum(), other.num.signum());
        if s != o {
            return s.cmp(&o);
        }
        let l = wide_mul(self.num.unsigned_abs(), other.den.unsigned_abs());
        let r = wide_mul(other.num.unsigned_abs(), self.den.unsigned_abs());
        if s < 0 {
            r.cmp(&l)
        } else {
            l.cmp(&r)
        }
    }
}

impl PartialOrd for Fraction {
    #[inline]
    fn partial_cmp(&self, other: &Fraction) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl From<i64> for Fraction {
    fn from(v: i64) -> Fraction {
        Fraction {
            num: i128::from(v),
            den: 1,
        }
    }
}

impl fmt::Display for Fraction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl FromStr for Fraction {
    type Err = LpError;

    /// Reads `num/den` or `num`, each an `i128`, and reduces it: `"6/4"` is `3/2`.
    ///
    /// # Errors
    ///
    /// [`LpError::Parse`] if the text is not of that form; [`LpError::TooLarge`] if a number does
    /// not fit an `i128` or the reduced value does not fit a [`Fraction`];
    /// [`LpError::ZeroDenominator`] if the denominator is 0.
    fn from_str(s: &str) -> Result<Fraction, LpError> {
        let (num, den) = match s.split_once('/') {
            Some((num, den)) => (parse_integer(num)?, parse_integer(den)?),
            None => (parse_integer(s)?, 1),
        };
        Fraction::new(num, den)
    }
}

/// One `i128` of a fraction's text.
fn parse_integer(s: &str) -> Result<i128, LpError> {
    s.parse()
        .map_err(|e: std::num::ParseIntError| match e.kind() {
            IntErrorKind::PosOverflow | IntErrorKind::NegOverflow => LpError::TooLarge,
            _ => LpError::Parse,
        })
}

#[cfg(test)]
#[path = "unit_tests/fraction.rs"]
mod tests;
