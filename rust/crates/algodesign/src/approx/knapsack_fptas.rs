// SPDX-License-Identifier: Apache-2.0
//! The knapsack FPTAS: a packing within `(1 − ε)` of the optimum, in time polynomial in the number
//! of items and `1/ε`.
//!
//! Each item has a value and a weight; a packing is a set of items whose weights fit the capacity.
//! The method:
//!
//! - drops every item heavier than the capacity, which no packing can hold;
//! - sets `K = ε · v_max / n`, `v_max` the largest value and `n` the number of items left;
//! - rounds each value down to `⌊v / K⌋`;
//! - fills a table, item by item, of the least weight that reaches each rounded value exactly
//!   (none while a value is unreachable), a tie keeping the packing found first;
//! - answers with the packing of the largest rounded value whose weight fits.
//!
//! Rounding loses less than `K` per item, `ε · v_max` in all, and `v_max` is at most the optimum
//! (the most valuable item fits alone), so the answer's value is at least `(1 − ε)` times the
//! optimum (Vazirani, *Approximation Algorithms*, §8.2, p. 70; Williamson and Shmoys, *The Design
//! of Approximation Algorithms*, §3.1, p. 68). The table has at most `n · ⌊n/ε⌋ + 1` entries. When
//! every value left is 0 (or no item is left), `K` is 0 and every packing is worth 0: the answer is
//! the empty packing. Every number is an exact [`Fraction`].
//!
//! **Against the Python, and how fast.** The Python keeps, in each entry, the least weight and its
//! items; this module keeps the least weights in one row and, per item, which entries the item
//! improved as one bit each, packed 64 to a word, and reads the packing back from the last item to
//! the first, so an entry costs one fraction and one bit per item.
//! The bench is `cargo bench -p algodesign --bench approx -- knapsack_fptas`.
//!
//! Lean counterpart: `AlgoDesign.Approx.KnapsackFPTAS` (`KnapsackFPTAS.lean`): `fptas`,
//! `fptas_fits` and `fptas_value_ge`.
//!
//! # Examples
//!
//! The chapter's freezer: tubs 1 to 5 are items 0 to 4, values in cents, weights in grams, a
//! 10 kg freezer and `ε = 1/10`; the packing is tubs 1, 2 and 3, worth 16,210 cents.
//!
//! ```
//! use algodesign::approx::knapsack_fptas::knapsack_fptas;
//! use algodesign::lp::Fraction;
//!
//! let cents = [3360, 6440, 6410, 2610, 7270].map(Fraction::from);
//! let grams = [3500, 4500, 2000, 3000, 5000].map(Fraction::from);
//! let eps = Fraction::new(1, 10).unwrap();
//! let packing = knapsack_fptas(&cents, &grams, Fraction::from(10_000), eps).unwrap();
//! assert_eq!((packing.items, packing.value), (vec![0, 1, 2], Fraction::from(16_210)));
//! ```

use super::ApproxError;
use crate::lp::Fraction;

/// The FPTAS's answer: the items packed, their value and weight, and the scale `K`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Packing {
    /// The items packed, in increasing order.
    pub items: Vec<usize>,
    /// Their total value.
    pub value: Fraction,
    /// Their total weight, at most the capacity.
    pub weight: Fraction,
    /// The scale `K = ε · v_max / n` the values were rounded with (0 when every value left is 0).
    pub scale: Fraction,
}

/// The most entries [`knapsack_fptas`]'s table may have.
pub const TABLE_LIMIT: usize = 1 << 24;

/// The most bytes [`knapsack_fptas`]'s table may take: its least weights and its bits, one per
/// item and entry.
pub const MEMORY_LIMIT: usize = 1 << 30;

/// **The knapsack FPTAS**: a packing whose weight fits `capacity` and whose value is at least
/// `(1 − eps)` times every packing's.
///
/// Cost: `O(n · T)` time for a table of `T ≤ n · ⌊n/ε⌋ + 1` entries; memory `T` least weights and
/// `n · T` bits.
///
/// Lean: `KnapsackFPTAS.fptas`, `KnapsackFPTAS.fptas_fits`, `KnapsackFPTAS.fptas_value_ge`.
///
/// # Errors
///
/// [`ApproxError::Items`] if there is not one weight per value; [`ApproxError::Negative`] if a
/// value, a weight or the capacity is negative; [`ApproxError::Epsilon`] if `eps` is not positive;
/// [`ApproxError::TooLarge`] if a number does not fit a [`Fraction`], the table would have more
/// than [`TABLE_LIMIT`] entries, or it would take more than [`MEMORY_LIMIT`] bytes.
///
/// # Examples
///
/// ```
/// use algodesign::approx::knapsack_fptas::knapsack_fptas;
/// use algodesign::lp::Fraction;
///
/// let f = |v: &[i64]| v.iter().map(|&k| Fraction::from(k)).collect::<Vec<_>>();
/// // Item 4 is too heavy; K = 1/2 · 56 / 4 = 7; the table keeps items 0, 1, 2 (value 81).
/// let p = knapsack_fptas(&f(&[11, 56, 14, 16, 77]), &f(&[2, 3, 4, 5, 14]), Fraction::from(10),
///     Fraction::new(1, 2).unwrap()).unwrap();
/// assert_eq!((p.items, p.value, p.scale), (vec![0, 1, 2], Fraction::from(81), Fraction::from(7)));
/// ```
pub fn knapsack_fptas(
    values: &[Fraction],
    weights: &[Fraction],
    capacity: Fraction,
    eps: Fraction,
) -> Result<Packing, ApproxError> {
    if values.len() != weights.len() {
        return Err(ApproxError::Items {
            values: values.len(),
            weights: weights.len(),
        });
    }
    if values.iter().chain(weights).any(|&x| x < Fraction::ZERO) || capacity < Fraction::ZERO {
        return Err(ApproxError::Negative);
    }
    if eps <= Fraction::ZERO {
        return Err(ApproxError::Epsilon);
    }
    let kept: Vec<usize> = (0..values.len())
        .filter(|&i| weights[i] <= capacity)
        .collect();
    let v_max = kept
        .iter()
        .map(|&i| values[i])
        .max()
        .unwrap_or(Fraction::ZERO);
    let n = i64::try_from(kept.len()).map_err(|_| ApproxError::TooLarge)?;
    let scale = if v_max == Fraction::ZERO {
        Fraction::ZERO
    } else {
        eps.checked_mul(v_max)
            .and_then(|x| x.checked_div(Fraction::from(n)))
            .ok_or(ApproxError::TooLarge)?
    };
    let mut rounded = Vec::with_capacity(kept.len());
    for &i in &kept {
        rounded.push(if scale == Fraction::ZERO {
            0
        } else {
            floor(values[i].checked_div(scale).ok_or(ApproxError::TooLarge)?)?
        });
    }
    let total = rounded
        .iter()
        .try_fold(0usize, |s, &r| s.checked_add(r))
        .filter(|&t| t < TABLE_LIMIT)
        .ok_or(ApproxError::TooLarge)?;
    // least[r]: the least weight reaching rounded value r so far; took: one bit per item and
    // entry, set when item kept[k] improved entry r, in row k of `words` words.
    let words = (total + 1).div_ceil(64);
    (total + 1)
        .checked_mul(std::mem::size_of::<Option<Fraction>>())
        .zip(words.checked_mul(8 * kept.len()))
        .and_then(|(a, b)| a.checked_add(b))
        .filter(|&bytes| bytes <= MEMORY_LIMIT)
        .ok_or(ApproxError::TooLarge)?;
    let mut least: Vec<Option<Fraction>> = vec![None; total + 1];
    least[0] = Some(Fraction::ZERO);
    let mut took = vec![0u64; words * kept.len()];
    for (k, &i) in kept.iter().enumerate() {
        let rv = rounded[k];
        let row = &mut took[k * words..(k + 1) * words];
        // downward, so each entry reads entries this item has not changed yet: each item
        // enters a packing at most once
        for r in (rv..=total).rev() {
            if let Some(prev) = least[r - rv] {
                let w = prev.checked_add(weights[i]).ok_or(ApproxError::TooLarge)?;
                if least[r].is_none_or(|cur| w < cur) {
                    least[r] = Some(w);
                    row[r / 64] |= 1 << (r % 64);
                }
            }
        }
    }
    let best = (0..=total)
        .rev()
        .find(|&r| least[r].is_some_and(|w| w <= capacity))
        .unwrap_or(0);
    let mut items = Vec::new();
    let mut r = best;
    for k in (0..kept.len()).rev() {
        if took[k * words + r / 64] >> (r % 64) & 1 == 1 {
            items.push(kept[k]);
            r -= rounded[k];
        }
    }
    items.reverse();
    let mut value = Fraction::ZERO;
    let mut weight = Fraction::ZERO;
    for &i in &items {
        value = value.checked_add(values[i]).ok_or(ApproxError::TooLarge)?;
        weight = weight
            .checked_add(weights[i])
            .ok_or(ApproxError::TooLarge)?;
    }
    Ok(Packing {
        items,
        value,
        weight,
        scale,
    })
}

/// `⌊x⌋` of a non-negative fraction, or [`ApproxError::TooLarge`].
fn floor(x: Fraction) -> Result<usize, ApproxError> {
    usize::try_from(x.num().div_euclid(x.den())).map_err(|_| ApproxError::TooLarge)
}

#[cfg(test)]
#[path = "unit_tests/knapsack_fptas.rs"]
mod tests;
