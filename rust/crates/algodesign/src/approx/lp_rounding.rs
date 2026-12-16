// SPDX-License-Identifier: Apache-2.0
//! Set cover by LP rounding: solve the covering LP, then turn its fractional answer into a cover.
//!
//! The instance is greedy set cover's [`Instance`]: elements `0, …, n - 1` and sets, each with a
//! cost. Its LP relaxation gives each set `i` a value `xᵢ ≥ 0` and asks to minimize `Σ cᵢ xᵢ`
//! subject to `Σ_{i : e ∈ Sᵢ} xᵢ ≥ 1` for every element `e`. A cover is a solution with every `xᵢ`
//! 0 or 1, so the LP's optimum, the LP value, is at most an optimal cover's cost.
//! [`solve_cover_lp`] solves it with the Linear programming chapter's generalized simplex method
//! ([`general::solve`](crate::lp::general::solve)), written in standard form as maximize `−cᵀx`
//! subject to `−A x ≤ −1`, `x ≥ 0`. Two methods round its answer.
//!
//! - [`lp_rounding`], threshold rounding (Vazirani, *Approximation Algorithms*, Theorem 14.2,
//!   pp. 119–120): keep every set with `xᵢ ≥ 1/f`, `f` the largest frequency, the most sets any
//!   one element lies in. An element's at most `f` sets have values adding up to at least 1, so
//!   one of them is kept; every kept set has `f·xᵢ ≥ 1`, so the cover costs at most `f` times the
//!   LP value, and so at most `f` times an optimal cover.
//! - [`randomized_rounding`] (Williamson and Shmoys, *The Design of Approximation Algorithms*,
//!   §1.7, pp. 28–31, and Theorem 1.17, p. 30): a trial takes each set `i` with probability
//!   `min(xᵢ, 1)`; a batch is the union of `k = ⌈ln 2n⌉` trials ([`trials_per_batch`]), and
//!   batches are drawn until one covers every element. A trial misses an element with probability
//!   at most `1/e`, all `k` trials with probability at most `e^(−k) ≤ 1/(2n)`, so a batch covers
//!   every element with probability at least 1/2. A batch's expected cost is at most `k` times
//!   the LP value, and the batch returned, a batch conditioned on covering, at most `2k` times it.
//!
//! A coin takes set `i` with probability `min(xᵢ, 1)` rounded up to a multiple of `2⁻⁶⁴`: the
//! draw `u`, a 64-bit integer from SplitMix64 seeded by the given seed, takes set `i` when
//! `u / 2⁶⁴ < min(xᵢ, 1)`, decided exactly as `u < ⌈min(xᵢ, 1) · 2⁶⁴⌉`. The rounding up adds at
//! most `k · 2⁻⁶⁴` times the sets' total cost to a batch's expected cost. These bounds, as the
//! Lean proves them, are for independent coins; a seeded run draws its coins from one SplitMix64
//! stream, which makes the run reproducible but is not independent coins. Every trial draws once
//! for every set, in index order, so a seed gives the same draws, and the same cover, as the
//! Python's `randomized_rounding` with the same seed.
//!
//! The bounds need every cost non-negative, and the LP needs it too: with a negative cost its
//! minimum is unbounded, so a negative cost is [`ApproxError::NegativeCost`]. An element in no set
//! makes the LP infeasible and a cover impossible: [`ApproxError::Uncovered`] names the lowest
//! such element. Every number is an exact [`Fraction`], a pair of 128-bit integers, and the run
//! ends with [`ApproxError::TooLarge`] when a number outgrows that: an entry or the common
//! denominator of the simplex method's integer tableau past 128 bits, or a numerator or
//! denominator past `i128`. Costs with large denominators reach it on instances of a few sets,
//! where the Python's `Fraction` answers.
//!
//! **Against the Python, and how fast.** The same LP and the same rounding; this module turns each
//! `min(xᵢ, 1)` into its integer threshold once, so a coin is one comparison of integers, and
//! reads `k` from a table of `⌊e^k⌋`, where the Python decides `e^k ≥ 2n` from the series of `e^k`.
//! The bench is `cargo bench -p algodesign --bench approx -- lp_rounding`.
//!
//! Lean counterpart: `LPRounding.lpRounding_covers`, `LPRounding.lpRounding_le_f_lp`,
//! `RandomizedRounding.returned_covers`, `RandomizedRounding.expected_batch_cost_le_lp`.
//!
//! # Examples
//!
//! The chapter's plaza: streets 0 to 5, set 0 the plaza zone over all six at €61, and sets 1 to 6
//! the streets' solo zones at €10, €12, €15, €20, €30 and €60. The LP puts 1 on the plaza zone
//! and 0 on the rest, so both methods buy the plaza zone alone, for €61.
//!
//! ```
//! use algodesign::approx::lp_rounding::{lp_rounding, randomized_rounding};
//! use algodesign::approx::Instance;
//! use algodesign::lp::Fraction;
//!
//! let zones: Vec<Vec<usize>> = [vec![0, 1, 2, 3, 4, 5]].into_iter()
//!     .chain((0..6).map(|s| vec![s])).collect();
//! let fees = [61, 10, 12, 15, 20, 30, 60].map(Fraction::from).to_vec();
//! let plaza = Instance::new(6, &zones, fees).unwrap();
//! let rounded = lp_rounding(&plaza).unwrap();
//! assert_eq!((rounded.chosen, rounded.cost), (vec![0], Fraction::from(61)));
//! assert_eq!(randomized_rounding(&plaza, 1).unwrap().chosen, vec![0]);
//! ```

use super::set_cover::Instance;
use super::ApproxError;
use crate::lp::general::{solve, Outcome};
use crate::lp::{Fraction, Problem};
use crate::rng::SplitMix64;

/// A rounding's answer: the chosen sets in increasing order, the LP's optimal `x`, the LP value,
/// and the cover's cost.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Rounding {
    /// The chosen sets, in increasing order.
    pub chosen: Vec<usize>,
    /// The LP's optimal solution, one value per set.
    pub x: Vec<Fraction>,
    /// The LP's optimum, `Σ cᵢ xᵢ`.
    pub lp_value: Fraction,
    /// The cover's cost.
    pub cost: Fraction,
}

/// The covering LP's optimal `x`, one value per set, and its optimum, the LP value.
///
/// Cost: one generalized simplex run on `n` constraints and `m` variables.
///
/// # Errors
///
/// [`ApproxError::Uncovered`] naming the lowest element in no set; [`ApproxError::NegativeCost`]
/// naming the first set with a negative cost; [`ApproxError::TooLarge`] if a number the simplex
/// method computes does not fit a [`Fraction`].
///
/// # Examples
///
/// ```
/// use algodesign::approx::lp_rounding::solve_cover_lp;
/// use algodesign::approx::Instance;
/// use algodesign::lp::Fraction;
///
/// // Three streets around a small square, three zones of cost 1, each covering two.
/// let sets = [vec![0, 1], vec![1, 2], vec![0, 2]];
/// let square = Instance::new(3, &sets, vec![Fraction::from(1); 3]);
/// let (x, lp_value) = solve_cover_lp(&square.unwrap()).unwrap();
/// assert_eq!(x, vec![Fraction::new(1, 2).unwrap(); 3]);
/// assert_eq!(lp_value, Fraction::new(3, 2).unwrap());
/// ```
pub fn solve_cover_lp(instance: &Instance) -> Result<(Vec<Fraction>, Fraction), ApproxError> {
    let (n, m) = (instance.n(), instance.m());
    if let Some(element) = (0..n).find(|&e| instance.containing(e).is_empty()) {
        return Err(ApproxError::Uncovered { element });
    }
    if let Some(set) = (0..m).find(|&i| instance.cost(i) < Fraction::ZERO) {
        return Err(ApproxError::NegativeCost { set });
    }
    // maximize −cᵀx subject to −A x ≤ −1: one row per element, −1 under every set holding it
    let minus_one = Fraction::from(-1);
    let mut rows = vec![vec![Fraction::ZERO; m]; n];
    for (e, row) in rows.iter_mut().enumerate() {
        for &i in instance.containing(e) {
            row[i] = minus_one;
        }
    }
    let c = (0..m)
        .map(|i| neg(instance.cost(i)))
        .collect::<Result<_, _>>()?;
    let problem = Problem::new(&rows, vec![minus_one; n], c).map_err(|_| ApproxError::TooLarge)?;
    // On a problem of the right shape, the only error the simplex method returns is "too large".
    match solve(&problem).map_err(|_| ApproxError::TooLarge)? {
        Outcome::Optimal { x, value, .. } => Ok((x, neg(value)?)),
        // x = 1 for every set is feasible, and with no negative cost the minimum is at least 0.
        Outcome::Unbounded { .. } | Outcome::Infeasible { .. } => {
            unreachable!("the checks above rule out an infeasible or unbounded covering LP")
        }
    }
}

/// Threshold rounding: every set whose LP value is at least `1/f`, `f` the largest frequency (1
/// when there is no element, so that nothing is kept). With non-negative costs the cover costs at
/// most `f` times the LP value, which is at most an optimal cover's cost.
///
/// Cost: one LP solve, then one pass over the sets.
///
/// Lean: `LPRounding.lpRounding_covers`, `LPRounding.lpRounding_le_f_lp`.
///
/// # Errors
///
/// As [`solve_cover_lp`].
///
/// # Examples
///
/// ```
/// use algodesign::approx::lp_rounding::lp_rounding;
/// use algodesign::approx::Instance;
/// use algodesign::lp::Fraction;
///
/// // The small square: x = 1/2 on every zone, f = 2, so all three zones are kept.
/// let sets = [vec![0, 1], vec![1, 2], vec![0, 2]];
/// let square = Instance::new(3, &sets, vec![Fraction::from(1); 3]);
/// let answer = lp_rounding(&square.unwrap()).unwrap();
/// assert_eq!(answer.chosen, vec![0, 1, 2]);
/// assert_eq!(answer.cost, Fraction::from(3));
/// ```
pub fn lp_rounding(instance: &Instance) -> Result<Rounding, ApproxError> {
    let (x, lp_value) = solve_cover_lp(instance)?;
    let f = (0..instance.n())
        .map(|e| instance.containing(e).len())
        .max()
        .unwrap_or(1);
    let threshold = Fraction::new(1, i128::try_from(f).map_err(|_| ApproxError::TooLarge)?)
        .map_err(|_| ApproxError::TooLarge)?;
    let chosen: Vec<usize> = (0..x.len()).filter(|&i| x[i] >= threshold).collect();
    let cost = cost_of(instance, &chosen)?;
    Ok(Rounding {
        chosen,
        x,
        lp_value,
        cost,
    })
}

/// `⌊e^k⌋` for `k = 0, …, 46`. `e^k` is irrational for `k ≥ 1`, so `e^k ≥ 2n` exactly when
/// `⌊e^k⌋ ≥ 2n`; and `⌊e^46⌋ ≥ 2 (2⁶⁴ − 1)`, so the table answers every `n` a `usize` holds.
const FLOOR_EXP: [u128; 47] = [
    1,
    2,
    7,
    20,
    54,
    148,
    403,
    1_096,
    2_980,
    8_103,
    22_026,
    59_874,
    162_754,
    442_413,
    1_202_604,
    3_269_017,
    8_886_110,
    24_154_952,
    65_659_969,
    178_482_300,
    485_165_195,
    1_318_815_734,
    3_584_912_846,
    9_744_803_446,
    26_489_122_129,
    72_004_899_337,
    195_729_609_428,
    532_048_240_601,
    1_446_257_064_291,
    3_931_334_297_144,
    10_686_474_581_524,
    29_048_849_665_247,
    78_962_960_182_680,
    214_643_579_785_916,
    583_461_742_527_454,
    1_586_013_452_313_430,
    4_311_231_547_115_195,
    11_719_142_372_802_611,
    31_855_931_757_113_756,
    86_593_400_423_993_746,
    235_385_266_837_019_985,
    639_843_493_530_054_949,
    1_739_274_941_520_501_047,
    4_727_839_468_229_346_561,
    12_851_600_114_359_308_275,
    34_934_271_057_485_095_348,
    94_961_194_206_024_488_745,
];

/// The number of trials in a batch: `⌈ln 2n⌉` for `n ≥ 1` elements, and 0 for none; the least
/// `k ≥ 0` with `e^k ≥ 2n`, read from a table of `⌊e^k⌋`, with no floating point.
///
/// # Examples
///
/// ```
/// use algodesign::approx::lp_rounding::trials_per_batch;
///
/// // e^2 ≈ 7.39 ≥ 6 > e^1, and e^3 ≈ 20.09 ≥ 8.
/// assert_eq!((trials_per_batch(0), trials_per_batch(3), trials_per_batch(4)), (0, 2, 3));
/// ```
#[must_use]
pub fn trials_per_batch(n: usize) -> usize {
    let twice = 2 * n as u128;
    // Always found: the last entry is at least 2n for every usize n.
    FLOOR_EXP
        .iter()
        .position(|&floor| floor >= twice)
        .unwrap_or(FLOOR_EXP.len() - 1)
}

/// The integer `⌈min(x, 1) · 2⁶⁴⌉` for `x ≥ 0`: a draw `u` below `2⁶⁴` has `u / 2⁶⁴ < min(x, 1)`
/// exactly when `u` is below it. For `0 < x < 1`, `x = p/q`, it is `⌈p · 2⁶⁴ / q⌉`, found by 64
/// steps of binary long division, whose remainder stays below `q < 2¹²⁷`.
fn coin_threshold(x: Fraction) -> u128 {
    let (p, q) = (x.num(), x.den());
    if p <= 0 {
        return 0;
    }
    if p >= q {
        return 1 << 64;
    }
    let (q, mut rest, mut quotient) = (q.unsigned_abs(), p.unsigned_abs(), 0u128);
    for _ in 0..64 {
        rest <<= 1;
        quotient <<= 1;
        if rest >= q {
            rest -= q;
            quotient |= 1;
        }
    }
    quotient + u128::from(rest != 0)
}

/// Randomized rounding: batches of [`trials_per_batch`] trials, each taking set `i` with
/// probability `min(xᵢ, 1)` from SplitMix64 seeded by `seed`, until a batch's union covers every
/// element; that batch, in increasing order. With non-negative costs its expected cost is at most
/// `2k` times the LP value, plus at most `2k · 2⁻⁶⁴` times the sets' total cost from the coins'
/// rounding up.
///
/// Cost: one LP solve, then one draw per set per trial, `k` trials a batch and, for independent
/// coins (see the module doc), on average at most 2 batches.
///
/// Lean: `RandomizedRounding.returned_covers`, `RandomizedRounding.expected_batch_cost_le_lp`.
///
/// # Errors
///
/// As [`solve_cover_lp`].
///
/// # Examples
///
/// ```
/// use algodesign::approx::lp_rounding::randomized_rounding;
/// use algodesign::approx::Instance;
/// use algodesign::lp::Fraction;
///
/// // The small square: x = 1/2 on every zone; seed 1 covers it with zones 0 and 1.
/// let sets = [vec![0, 1], vec![1, 2], vec![0, 2]];
/// let square = Instance::new(3, &sets, vec![Fraction::from(1); 3]);
/// let answer = randomized_rounding(&square.unwrap(), 1).unwrap();
/// assert_eq!((answer.chosen, answer.cost), (vec![0, 1], Fraction::from(2)));
/// ```
pub fn randomized_rounding(instance: &Instance, seed: u64) -> Result<Rounding, ApproxError> {
    let (x, lp_value) = solve_cover_lp(instance)?;
    let k = trials_per_batch(instance.n());
    let thresholds: Vec<u128> = x.iter().map(|&xi| coin_threshold(xi)).collect();
    let mut rng = SplitMix64::new(seed);
    loop {
        let mut taken = vec![false; x.len()];
        for _ in 0..k {
            for (i, &threshold) in thresholds.iter().enumerate() {
                if u128::from(rng.next_u64()) < threshold {
                    taken[i] = true;
                }
            }
        }
        let mut covered = vec![false; instance.n()];
        for i in (0..x.len()).filter(|&i| taken[i]) {
            for &e in instance.set(i) {
                covered[e] = true;
            }
        }
        if covered.iter().all(|&c| c) {
            let chosen: Vec<usize> = (0..x.len()).filter(|&i| taken[i]).collect();
            let cost = cost_of(instance, &chosen)?;
            return Ok(Rounding {
                chosen,
                x,
                lp_value,
                cost,
            });
        }
    }
}

/// The chosen sets' total cost, or [`ApproxError::TooLarge`].
fn cost_of(instance: &Instance, chosen: &[usize]) -> Result<Fraction, ApproxError> {
    chosen.iter().try_fold(Fraction::ZERO, |sum, &i| {
        sum.checked_add(instance.cost(i))
            .ok_or(ApproxError::TooLarge)
    })
}

/// `−a`, or [`ApproxError::TooLarge`].
fn neg(a: Fraction) -> Result<Fraction, ApproxError> {
    Fraction::ZERO.checked_sub(a).ok_or(ApproxError::TooLarge)
}

#[cfg(test)]
#[path = "unit_tests/lp_rounding.rs"]
mod tests;
