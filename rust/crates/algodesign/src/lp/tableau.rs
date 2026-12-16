// SPDX-License-Identifier: Apache-2.0
//! The tableau of the simplex methods as integers over one common denominator: fraction-free
//! pivoting (Edmonds, "Systems of distinct representatives and linear algebra", *Journal of
//! Research of the National Bureau of Standards* 71B (1967); Bareiss, "Sylvester's identity and
//! multistep integer-preserving Gaussian elimination", *Mathematics of Computation* 22 (1968)).
//!
//! The tableau holds integers `T` and one denominator `d > 0`; the tableau the methods read is
//! `T / d`, each entry reduced to a [`Fraction`] only when it is read. Before the start each row of
//! the problem is multiplied by the least common denominator of its own entries, constraint `i`
//! with its right-hand side by `s_i` and the objective by `s_0`: an equivalent problem with integer
//! data, whose starting tableau is the data over `d = 1`. Then for every basis `B` a pivot reaches,
//! `d = |det B|` and `T = d · B⁻¹` times the scaled problem, an integer matrix by Cramer's rule.
//!
//! The scaling changes no pivot: a positive factor keeps every entry's sign, and multiplies the
//! ratios one ratio test compares by one common factor. It changes only what an entry reads as,
//! which [`Scale`] undoes: the scaled problem's slack `i` is `s_i` times the problem's, and its
//! objective value `s_0` times the problem's, so the problem's entry in row `r` and column `k` is
//! `T[r][k] · c_k / (d · f_r)`, with `c_k = s_i` for slack `i`'s column and 1 for every other
//! column, and `f_r` the factor of the variable basic in row `r` (`s_0` for the objective row, 1
//! for a decision variable). A pivot on row `r` and column `e`, with `p = T[r][e] > 0`, keeps the
//! pivot row, makes `p` the new denominator, and sets every other entry, the objective row's
//! included, to `(T[i][j] · p − T[i][e] · T[r][j]) / d`: an entry of the next such matrix, so the
//! division is exact. A row with 0 in column `e`, and an entry with 0 in the pivot row, become
//! `T[i][j] · p / d`, unchanged when `p = d`.
//!
//! Each division by `d = 2^k · d'`, `d'` odd, is a shift by `k` and one multiplication by the
//! inverse of `d'` modulo `2^128`, computed once per pivot (Jebelean, "An algorithm for exact
//! division", *Journal of Symbolic Computation* 15 (1993)). A product or a difference that
//! outgrows 128 bits is computed again in 256 bits; when an entry or the denominator does not fit
//! an `i128`, the run ends with [`LpError::TooLarge`]. No entry is ever `i128::MIN`, so every entry
//! negates and reads as a fraction.

use super::duality::Problem;
use super::fraction::{gcd, wide_mul, Fraction};
use super::LpError;
use std::cmp::Ordering;

/// The starting tableau of the problem scaled to integer data, over the denominator 1, and the
/// factors of the scaling: the objective row `-s_0 · c`, then constraint `i` as row `i + 1`, its
/// entries and `b_i` last times `s_i`, with 1 in its slack's column `n + i`; `s_0` is the least
/// common denominator of `c` and `s_i` that of constraint `i` with its right-hand side.
///
/// # Errors
///
/// [`LpError::TooLarge`] if a factor or an entry does not fit an `i128`.
pub(super) fn start(p: &Problem) -> Result<(Vec<i128>, Scale), LpError> {
    let (m, n) = (p.m(), p.n());
    let stride = n + m + 1;
    let lcd = |row: &[Fraction], last: Option<Fraction>| {
        row.iter()
            .chain(last.iter())
            .try_fold(1i128, |l, v| lcm(l, v.den()))
    };
    let scaled =
        |v: Fraction, s: i128| v.num().checked_mul(s / v.den()).filter(|&t| t != i128::MIN);
    let built = (|| {
        let mut factors = Vec::with_capacity(m + 1);
        let mut tableau = vec![0; (m + 1) * stride];
        let s = lcd(p.c(), None)?;
        factors.push(s);
        for (cell, &c) in tableau.iter_mut().zip(p.c()) {
            *cell = -scaled(c, s)?;
        }
        for i in 0..m {
            let s = lcd(p.row(i), Some(p.b()[i]))?;
            factors.push(s);
            let row = &mut tableau[(i + 1) * stride..(i + 2) * stride];
            for (cell, &a) in row.iter_mut().zip(p.row(i)) {
                *cell = scaled(a, s)?;
            }
            row[n + i] = 1;
            row[n + m] = scaled(p.b()[i], s)?;
        }
        Some((tableau, Scale::new(n, factors)))
    })();
    built.ok_or(LpError::TooLarge)
}

/// The factors each row of the problem was multiplied by before the start, and how an entry of
/// the scaled problem's tableau reads in the problem's (see the module documentation). Integer
/// data has every factor 1 and keeps no factors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Scale {
    /// The number of decision variables.
    n: usize,
    /// `s_0` for the objective, then `s_i` for constraint `i`; empty when all are 1.
    factors: Vec<i128>,
}

impl Scale {
    /// The factors `s_0, s_1, …, s_m`, kept only if one is not 1.
    pub(super) fn new(n: usize, factors: Vec<i128>) -> Self {
        let factors = if factors.iter().all(|&s| s == 1) {
            Vec::new()
        } else {
            factors
        };
        Self { n, factors }
    }

    /// No scaling: every factor 1.
    pub(super) fn none() -> Self {
        Self {
            n: 0,
            factors: Vec::new(),
        }
    }

    /// `c_k`: `s_i` for slack `i`'s column, 1 for every other column.
    fn column(&self, k: usize) -> i128 {
        match k.checked_sub(self.n) {
            Some(i) if i + 1 < self.factors.len() => self.factors[i + 1],
            _ => 1,
        }
    }

    /// `f_r`: `s_0` for the objective row, the factor of the variable basic in row `r` for a
    /// constraint row, 1 for a row with a decision variable basic or with no basic variable.
    fn row(&self, basis: &[usize], r: usize) -> i128 {
        if self.factors.is_empty() {
            1
        } else if r == 0 {
            self.factors[0]
        } else {
            basis.get(r - 1).map_or(1, |&b| self.column(b))
        }
    }

    /// The problem's entry in row `r` and column `k`, for the integer `t` of the scaled problem's
    /// tableau over `den`: `t · c_k / (den · f_r)`, reduced.
    ///
    /// # Panics
    ///
    /// If `t · c_k` or `den · f_r` does not fit an `i128`, which [`Scale::check`] rules out after
    /// every pivot.
    pub(super) fn read(&self, t: i128, den: i128, basis: &[usize], r: usize, k: usize) -> Fraction {
        let (c, f) = (self.column(k), self.row(basis, r));
        if c == 1 && f == 1 {
            return fraction(t, den);
        }
        // Both at most a positive factor, so they fit and divide exactly.
        let g = gcd(c.unsigned_abs(), den.unsigned_abs()) as i128;
        let h = gcd(t.unsigned_abs(), f.unsigned_abs()) as i128;
        let num = (t / h).checked_mul(c / g);
        let bottom = (den / g).checked_mul(f / h);
        match (num, bottom) {
            (Some(num), Some(bottom)) => fraction(num, bottom),
            _ => panic!("an entry read in the problem's terms fits, as checked after each pivot"),
        }
    }

    /// Whether every entry of the tableau reads as a fraction in the problem's terms: each
    /// `t · c_k` and each `den · f_r` fits an `i128`, and no `t · c_k` is `i128::MIN`. Only the
    /// slack columns and the denominator need a product; with every factor 1 there is nothing to
    /// check.
    ///
    /// # Errors
    ///
    /// [`LpError::TooLarge`] if one does not.
    pub(super) fn check(
        &self,
        tableau: &[i128],
        den: i128,
        stride: usize,
        basis: &[usize],
    ) -> Result<(), LpError> {
        if self.factors.is_empty() {
            return Ok(());
        }
        let slacks = self.factors.len() - 1;
        for (r, row) in tableau.chunks_exact(stride).enumerate() {
            den.checked_mul(self.row(basis, r))
                .ok_or(LpError::TooLarge)?;
            for (&t, &c) in row[self.n..self.n + slacks].iter().zip(&self.factors[1..]) {
                if t.checked_mul(c).is_none_or(|v| v == i128::MIN) {
                    return Err(LpError::TooLarge);
                }
            }
        }
        Ok(())
    }
}

/// Fractions over their least common denominator: the numerators and that denominator, or `None`
/// if one of them does not fit an `i128` or a numerator would be `i128::MIN`.
pub(super) fn common(values: &[Fraction]) -> Option<(Vec<i128>, i128)> {
    let den = values.iter().try_fold(1i128, |l, v| lcm(l, v.den()))?;
    let numerators = values
        .iter()
        .map(|v| {
            v.num()
                .checked_mul(den / v.den())
                .filter(|&t| t != i128::MIN)
        })
        .collect::<Option<Vec<_>>>()?;
    Some((numerators, den))
}

/// The entry `t / den` as a reduced fraction. An entry is never `i128::MIN` and `den > 0`, so it
/// always is one.
pub(super) fn fraction(t: i128, den: i128) -> Fraction {
    Fraction::new(t, den).expect("an entry is never i128::MIN and the denominator is positive")
}

/// The pivot on tableau row `r` and column `e`, in place, for `T[r][e] ≠ 0`: the next tableau
/// over its denominator `|T[r][e]|`, which is stored in `den`. A negative pivot entry, which the
/// dual and criss-cross pivots take, is handled by negating the pivot row first.
///
/// # Errors
///
/// [`LpError::TooLarge`] if a new entry does not fit an `i128`; the tableau is then part-way
/// through the pivot.
pub(super) fn pivot(
    tableau: &mut [i128],
    den: &mut i128,
    stride: usize,
    r: usize,
    e: usize,
) -> Result<(), LpError> {
    let (above, rest) = tableau.split_at_mut(r * stride);
    let (pivot_row, below) = rest.split_at_mut(stride);
    if pivot_row[e] < 0 {
        // Negating row r changes no result, as the pivot divides that row by its own entry; it
        // flips the sign of det B alone, so d = |det B| and every quotient below stay exact.
        for v in pivot_row.iter_mut() {
            *v = -*v;
        }
    }
    let pivot_row: &[i128] = pivot_row;
    let p = pivot_row[e];
    let div = Divisor::new(*den);
    let same = p == *den;
    let unit = same && p == 1;
    for row in above
        .chunks_exact_mut(stride)
        .chain(below.chunks_exact_mut(stride))
    {
        let f = row[e];
        if f == 0 {
            // T[i][j] · p / d, unchanged when p = d.
            if !same {
                for v in row.iter_mut().filter(|v| **v != 0) {
                    *v = div.scale(*v, p)?;
                }
            }
        } else if unit {
            // p = d = 1: T[i][j] − T[i][e] · T[r][j], nothing to scale or divide.
            for (v, &pj) in row.iter_mut().zip(pivot_row) {
                if pj != 0 {
                    *v = minus(*v, f, pj)?;
                }
            }
        } else {
            for (v, &pj) in row.iter_mut().zip(pivot_row) {
                if pj != 0 {
                    *v = div.update(*v, p, f, pj)?;
                } else if *v != 0 && !same {
                    *v = div.scale(*v, p)?;
                }
            }
        }
    }
    *den = p;
    Ok(())
}

/// A ratio `top / bottom` of two entries of one tableau, `bottom > 0`. The common denominator
/// cancels, and two ratios compare exactly by cross-multiplication, in 256 bits when the 128-bit
/// products overflow.
#[derive(Debug, Clone, Copy)]
pub(super) struct Ratio {
    /// The dividend.
    top: i128,
    /// The divisor, positive.
    bottom: i128,
}

impl Ratio {
    /// The ratio `top / bottom`, for `bottom > 0`.
    pub(super) fn new(top: i128, bottom: i128) -> Ratio {
        debug_assert!(bottom > 0, "a ratio's divisor is positive");
        Ratio { top, bottom }
    }
}

impl PartialEq for Ratio {
    fn eq(&self, other: &Ratio) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Ratio {}

impl PartialOrd for Ratio {
    fn partial_cmp(&self, other: &Ratio) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Ratio {
    /// `t/b` against `u/c` as `t·c` against `u·b`, both divisors positive.
    fn cmp(&self, other: &Ratio) -> Ordering {
        match (
            self.top.checked_mul(other.bottom),
            other.top.checked_mul(self.bottom),
        ) {
            (Some(left), Some(right)) => left.cmp(&right),
            _ => I256::mul(self.top, other.bottom).cmp(&I256::mul(other.top, self.bottom)),
        }
    }
}

/// The least common multiple of two positive numbers, or `None` if it does not fit an `i128`.
fn lcm(a: i128, b: i128) -> Option<i128> {
    // The gcd divides a, which is positive, so it fits.
    let g = gcd(a.unsigned_abs(), b.unsigned_abs()) as i128;
    (a / g).checked_mul(b)
}

/// `v − f · pj` for `p = d = 1`, or [`LpError::TooLarge`] if it does not fit or is `i128::MIN`.
#[inline]
fn minus(v: i128, f: i128, pj: i128) -> Result<i128, LpError> {
    match f.checked_mul(pj).and_then(|b| v.checked_sub(b)) {
        Some(t) if t != i128::MIN => Ok(t),
        Some(_) => Err(LpError::TooLarge),
        None => I256::from(v)
            .sub(I256::mul(f, pj))
            .narrow()
            .ok_or(LpError::TooLarge),
    }
}

/// Exact division by the common denominator `d > 0`, set up once per pivot: `d = 2^k · odd`, and
/// `inv` the inverse of `odd` modulo `2^128`.
struct Divisor {
    /// The denominator.
    d: i128,
    /// The number of factors 2 in `d`.
    k: u32,
    /// `d / 2^k`.
    odd: i128,
    /// The inverse of `odd` modulo `2^128`.
    inv: u128,
}

impl Divisor {
    fn new(d: i128) -> Divisor {
        debug_assert!(d > 0, "the denominator is positive");
        let k = d.trailing_zeros();
        let odd = d >> k;
        let a = odd as u128;
        // Newton's iteration: a · a ≡ 1 (mod 8) for odd a, and each step doubles the number of
        // correct low bits, 3 to 192 in six steps.
        let mut inv = a;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u128.wrapping_sub(a.wrapping_mul(inv)));
        }
        debug_assert_eq!(a.wrapping_mul(inv), 1);
        Divisor { d, k, odd, inv }
    }

    /// `n / d` for a multiple `n` of `d`: the quotient is at most `|n|` in size, so it fits.
    #[inline(always)]
    fn exact(&self, n: i128) -> i128 {
        let q = ((n >> self.k) as u128).wrapping_mul(self.inv) as i128;
        debug_assert_eq!(q.checked_mul(self.d), Some(n), "an inexact division");
        q
    }

    /// `n / d` for a 256-bit multiple `n` of `d`, or `None` if the quotient does not fit an
    /// `i128` or is `i128::MIN`.
    #[cold]
    #[inline(never)]
    fn exact_wide(&self, n: I256) -> Option<i128> {
        debug_assert_eq!(n.lo & ((1u128 << self.k) - 1), 0, "an inexact division");
        let shifted = n.shr(self.k);
        let q = shifted.lo.wrapping_mul(self.inv) as i128;
        (q != i128::MIN && I256::mul(q, self.odd) == shifted).then_some(q)
    }

    /// `(v · p − f · pj) / d`, or [`LpError::TooLarge`] if the quotient does not fit.
    #[inline(always)]
    fn update(&self, v: i128, p: i128, f: i128, pj: i128) -> Result<i128, LpError> {
        let q = match v
            .checked_mul(p)
            .and_then(|a| f.checked_mul(pj).and_then(|b| a.checked_sub(b)))
        {
            Some(n) => self.exact(n),
            None => {
                let n = I256::mul(v, p).sub(I256::mul(f, pj));
                return self.exact_wide(n).ok_or(LpError::TooLarge);
            }
        };
        if q == i128::MIN {
            Err(LpError::TooLarge)
        } else {
            Ok(q)
        }
    }

    /// `v · p / d`, or [`LpError::TooLarge`] if the quotient does not fit.
    #[inline(always)]
    fn scale(&self, v: i128, p: i128) -> Result<i128, LpError> {
        let q = match v.checked_mul(p) {
            Some(n) => self.exact(n),
            None => return self.exact_wide(I256::mul(v, p)).ok_or(LpError::TooLarge),
        };
        if q == i128::MIN {
            Err(LpError::TooLarge)
        } else {
            Ok(q)
        }
    }
}

/// A signed 256-bit integer, two's complement: `hi · 2^128 + lo`. Ordered as numbers: the high
/// half first, signed, then the low half.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct I256 {
    /// The high half, carrying the sign.
    hi: i128,
    /// The low half.
    lo: u128,
}

impl From<i128> for I256 {
    fn from(v: i128) -> I256 {
        I256 {
            hi: v >> 127,
            lo: v as u128,
        }
    }
}

impl I256 {
    /// `a · b`.
    fn mul(a: i128, b: i128) -> I256 {
        let (hi, lo) = wide_mul(a.unsigned_abs(), b.unsigned_abs());
        // Each magnitude is at most 2^127, so the product is at most 2^254 and `hi` below 2^126.
        let product = I256 { hi: hi as i128, lo };
        if (a < 0) != (b < 0) {
            product.neg()
        } else {
            product
        }
    }

    /// `-self`.
    fn neg(self) -> I256 {
        let lo = (!self.lo).wrapping_add(1);
        let hi = (!self.hi).wrapping_add(i128::from(lo == 0));
        I256 { hi, lo }
    }

    /// `self − other`, for a difference below `2^255` in size.
    fn sub(self, other: I256) -> I256 {
        let (lo, borrow) = self.lo.overflowing_sub(other.lo);
        let hi = self
            .hi
            .wrapping_sub(other.hi)
            .wrapping_sub(i128::from(borrow));
        I256 { hi, lo }
    }

    /// `self / 2^k`, rounded down, for `k < 128`.
    fn shr(self, k: u32) -> I256 {
        if k == 0 {
            self
        } else {
            I256 {
                lo: (self.lo >> k) | ((self.hi as u128) << (128 - k)),
                hi: self.hi >> k,
            }
        }
    }

    /// The value, if it fits an `i128` and is not `i128::MIN`.
    fn narrow(self) -> Option<i128> {
        let v = self.lo as i128;
        (self.hi == v >> 127 && v != i128::MIN).then_some(v)
    }
}

#[cfg(test)]
#[path = "unit_tests/tableau.rs"]
mod tests;
