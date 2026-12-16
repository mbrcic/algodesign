// SPDX-License-Identifier: Apache-2.0
//! Multiplicative weights: choose among `n` options round after round, each option's cost
//! revealed only after the choice, and do nearly as well as the best option in hindsight.
//!
//! The method keeps one weight per option, all 1 at the start, and chooses in proportion to the
//! weights. After each round it is told every option's cost, a number in `[-1, 1]`, and:
//!
//! - multiplies each option's weight by `e^(-η · its cost)`, `η` the learning rate;
//! - divides each weight by the total, which gives the distribution for the next round.
//!
//! Each weight is then `e^(-η · its total past cost)`. Your expected cost in a round is the
//! round's costs weighted by the distribution reported before them; over `T` rounds and for
//! `η > 0` your expected total cost exceeds every option's total by at most `ln n / η + η T`,
//! and with `η = √(ln n / T)` ([`tuned_rate`]) by at most `2 √(T ln n)`. This is the Hedge form
//! of Arora, Hazan and Kale, "The Multiplicative Weights Update Method: a Meta-Algorithm and
//! Applications", *Theory of Computing* 8 (2012), the update (2.6), p. 128, and Theorem 2.3,
//! p. 129. A cost outside `[-1, 1]` (or not a number) is refused, and the state is unchanged.
//!
//! The numbers are `f64`, since `e^(-η · cost)` is irrational. Each weight is
//! `e^(-η · total past cost)`, as the method states it, so it leaves the range of `f64` once `η`
//! times the option's total past cost passes about 745 (to zero) or about -709 (to infinity). The
//! distribution does not: it is computed from the past costs in the log domain, each share
//! `e^(-η · (past cost - b))` over their total, `b` the past cost of the heaviest weight (the
//! least past cost for `η ≥ 0`, the greatest for `η < 0`), so the largest term is 1 and nothing
//! underflows to 0/0 or overflows. The past costs are `f64` sums, so a cost below the rounding
//! unit of a past cost is lost when it is added: after a round of cost 1, a cost of 2⁻⁵⁴ leaves
//! the past cost at 1, and a learning rate near 2⁵⁴ would have turned that lost difference into a
//! visible change of the distribution. [`State`]'s two checks compare in relative terms, within
//! `1e-9`.
//!
//! [`State`] is a state of the method: [`State::start`] and [`State::round`] run it one round at
//! a time, with one check per piece of the Lean `Valid` on every state.
//!
//! **Against the Python, and how fast.** The Python keeps the weights and multiplies each by
//! `e^(-η · cost)` every round, then divides by their total; once the weights pass the range of
//! `f64`, its distribution drifts or is not a number. This module keeps the past costs and the
//! distribution only, and computes a weight when asked: a round is one exponential and one
//! division per option, with no allocation.
//! The bench is `cargo bench -p algodesign --bench approx -- multiplicative_weights`.
//!
//! Lean counterpart: `AlgoDesign.Approx.MultiplicativeWeights` (the start and the round in
//! `MultiplicativeWeights/Step.lean`), the contract
//! `AlgoDesign.Approx.MultiplicativeWeights.Contract` in `MultiplicativeWeights/Spec.lean`, met by
//! `AlgoDesign.Approx.MultiplicativeWeights.contract`.
//!
//! # Examples
//!
//! The chapter's forecasts: forecasts 1 to 4 are options 0 to 3, over ten days, each with cost 1
//! on a day it was wrong and 0 on a day it was right, and `η = ln 2`. Your expected total cost is
//! 193/35 up to the floats' rounding.
//!
//! ```
//! use algodesign::approx::hedge;
//!
//! let wrong = [[1, 0, 0, 0], [0, 1, 1, 1], [1, 0, 0, 0], [0, 1, 1, 1], [1, 1, 0, 0],
//!     [1, 1, 0, 0], [0, 0, 1, 1], [1, 0, 1, 0], [0, 0, 1, 1], [0, 1, 1, 0]];
//! let days = wrong.map(|day| day.map(f64::from).to_vec());
//! let run = hedge(&days, std::f64::consts::LN_2).unwrap();
//! assert!((run.total - 193.0 / 35.0).abs() < 1e-12);
//! ```

use super::ApproxError;

/// The relative difference [`State::check_valid`] allows between a stored number and its value
/// recomputed from its definition.
pub const TOLERANCE: f64 = 1e-9;

/// The labels [`State::check_valid`] gives, in the order of the Lean `Valid`.
const LABELS: [&str; 2] = [
    "invariant 1 (weights_from_past_cost)",
    "invariant 2 (distribution_is_normalized)",
];

/// A state of the method: the learning rate, and for each option its total past cost and its
/// share of the distribution for the next round. Each option's weight,
/// `e^(-η · its total past cost)`, is computed from its past cost when asked.
///
/// A state comes from [`State::start`] and changes only by [`State::round`]. Test builds and the
/// `unchecked` feature also build states from their parts, to judge states no run reaches:
/// `cargo test --features unchecked`.
///
/// Lean: `MultiplicativeWeights.State`; the checks below are the pieces of its `Valid`.
///
/// # Examples
///
/// ```
/// use algodesign::approx::multiplicative_weights::State;
///
/// // Three options, eta = ln 2: a cost of 1 halves a weight, a cost of -1 doubles it.
/// let mut s = State::start(3, 2f64.ln()).unwrap();
/// assert_eq!(s.round(&[0.0, 1.0, -1.0]).unwrap(), 0.0);
/// let d = s.distribution();
/// assert!((d[0] - 2.0 / 7.0).abs() < 1e-12 && (d[2] - 4.0 / 7.0).abs() < 1e-12);
/// assert_eq!(s.check_valid(), None);
/// ```
#[derive(Debug, Clone, PartialEq)]
pub struct State {
    /// The learning rate, `η`.
    eta: f64,
    /// Each option's total past cost.
    past: Vec<f64>,
    /// The distribution for the next round.
    dist: Vec<f64>,
    /// The weights of a state built from its parts, held in place of `e^(-η · past cost)`; `None`
    /// on every state a run reaches.
    #[cfg(any(test, feature = "unchecked"))]
    given: Option<Vec<f64>>,
}

impl State {
    /// The first state for `n` options and learning rate `eta`: no past cost, every weight 1, and
    /// the uniform distribution.
    ///
    /// Cost: one pass over the options.
    ///
    /// Lean: `MultiplicativeWeights.start`, `MultiplicativeWeights.start_valid`.
    ///
    /// # Errors
    ///
    /// [`ApproxError::Rate`] if `eta` is not a finite number.
    pub fn start(n: usize, eta: f64) -> Result<State, ApproxError> {
        if !eta.is_finite() {
            return Err(ApproxError::Rate);
        }
        #[allow(clippy::cast_precision_loss)] // n options, far below 2^53
        let share = 1.0 / n as f64;
        Ok(State {
            eta,
            past: vec![0.0; n],
            dist: vec![share; n],
            #[cfg(any(test, feature = "unchecked"))]
            given: None,
        })
    }

    /// One round: your expected cost under the current distribution; then each option's cost is
    /// added to its past cost, which multiplies its weight by `e^(-η · cost)`, and the
    /// distribution becomes the weights divided by their total, computed in the log domain from
    /// the past costs.
    ///
    /// Cost: one exponential and one division per option. No allocation.
    ///
    /// Lean: `MultiplicativeWeights.step`, `MultiplicativeWeights.step_keeps`,
    /// `MultiplicativeWeights.updatesAllWeights`, `MultiplicativeWeights.refusesOutOfRange`.
    ///
    /// # Errors
    ///
    /// [`ApproxError::CostCount`] if there is not one cost per option, and
    /// [`ApproxError::CostOutOfRange`] if a cost lies outside `[-1, 1]` or is not a number; the
    /// state is then unchanged.
    pub fn round(&mut self, costs: &[f64]) -> Result<f64, ApproxError> {
        if costs.len() != self.past.len() {
            return Err(ApproxError::CostCount {
                options: self.past.len(),
                costs: costs.len(),
            });
        }
        if let Some(option) = costs.iter().position(|c| !(-1.0..=1.0).contains(c)) {
            return Err(ApproxError::CostOutOfRange { option });
        }
        let mut expected = 0.0;
        for (i, &c) in costs.iter().enumerate() {
            expected += self.dist[i] * c;
            self.past[i] += c;
        }
        // The past cost of the heaviest weight; measured from it, the largest exponent is 0 and
        // the others are below it, down to minus infinity (a share of 0).
        let heaviest = if self.eta >= 0.0 { f64::min } else { f64::max };
        let Some(base) = self.past.iter().copied().reduce(heaviest) else {
            return Ok(expected);
        };
        let mut total = 0.0;
        for (d, &p) in self.dist.iter_mut().zip(&self.past) {
            *d = (-self.eta * (p - base)).exp();
            total += *d;
        }
        for d in &mut self.dist {
            *d /= total;
        }
        Ok(expected)
    }

    /// The number of options.
    #[must_use]
    pub fn n(&self) -> usize {
        self.past.len()
    }

    /// The learning rate, `η`.
    #[must_use]
    pub fn eta(&self) -> f64 {
        self.eta
    }

    /// Each option's total past cost.
    #[must_use]
    pub fn past_costs(&self) -> &[f64] {
        &self.past
    }

    /// Each option's weight, `e^(-η · its total past cost)`, computed from its past cost; 0 or
    /// infinite once `η` times the past cost leaves the range of `f64`.
    ///
    /// Cost: one exponential per option.
    #[must_use]
    pub fn weights(&self) -> Vec<f64> {
        #[cfg(any(test, feature = "unchecked"))]
        if let Some(given) = &self.given {
            return given.clone();
        }
        self.past.iter().map(|&p| (-self.eta * p).exp()).collect()
    }

    /// The distribution for the next round.
    #[must_use]
    pub fn distribution(&self) -> &[f64] {
        &self.dist
    }

    /// Box invariant 1: each option's weight is `e^(-η · its total past cost)`, within
    /// [`TOLERANCE`].
    ///
    /// Lean: `WeightsFromPastCost`.
    #[must_use]
    pub fn is_weights_from_past_cost(&self) -> bool {
        let weights = self.weights();
        weights.len() == self.past.len()
            && weights
                .iter()
                .zip(&self.past)
                .all(|(&w, &p)| close(w, (-self.eta * p).exp()))
    }

    /// Box invariant 2: your distribution is the normalized weights, within [`TOLERANCE`]. The
    /// weights are normalized in the log domain, as a round computes the distribution. When every
    /// weight is `e^(-η · its past cost)`, as on every state a run reaches, its logarithm is taken
    /// from the past costs measured from the past cost of the heaviest weight, so it stays finite
    /// even where `η` times a past cost leaves the range of `f64`. Otherwise a weight that is
    /// `e^(-η · its past cost)` counts as that, any other as the number held. Each is divided by
    /// the largest before the total is taken.
    ///
    /// Lean: `DistributionIsNormalized`.
    #[must_use]
    pub fn is_distribution_is_normalized(&self) -> bool {
        let weights = self.weights();
        let from_past = weights.len() == self.past.len()
            && weights
                .iter()
                .zip(&self.past)
                .all(|(&w, &p)| w == (-self.eta * p).exp());
        let heaviest = if self.eta >= 0.0 { f64::min } else { f64::max };
        let logs: Vec<f64> = match self.past.iter().copied().reduce(heaviest) {
            Some(base) if from_past => self.past.iter().map(|&p| -self.eta * (p - base)).collect(),
            _ => weights
                .iter()
                .enumerate()
                .map(|(i, &w)| match self.past.get(i).map(|&p| -self.eta * p) {
                    Some(e) if w == e.exp() => e,
                    _ => w.ln(),
                })
                .collect(),
        };
        let top = logs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        let shares: Vec<f64> = logs.iter().map(|&l| (l - top).exp()).collect();
        let total: f64 = shares.iter().sum();
        self.dist.len() == shares.len()
            && self
                .dist
                .iter()
                .zip(&shares)
                .all(|(&d, &w)| close(d, w / total))
    }

    /// The Lean `Valid`: [`State::is_weights_from_past_cost`] and
    /// [`State::is_distribution_is_normalized`].
    #[must_use]
    pub fn is_valid(&self) -> bool {
        self.check_valid().is_none()
    }

    /// The first piece the state breaks, by its label, or `None`: `"invariant 1
    /// (weights_from_past_cost)"` or `"invariant 2 (distribution_is_normalized)"`.
    ///
    /// Cost: three exponentials and a logarithm per option at most, and one pass for the total.
    #[must_use]
    pub fn check_valid(&self) -> Option<&'static str> {
        if !self.is_weights_from_past_cost() {
            Some(LABELS[0])
        } else if !self.is_distribution_is_normalized() {
            Some(LABELS[1])
        } else {
            None
        }
    }

    /// A state from its parts, unchecked: the learning rate, each option's past cost, weight and
    /// share of the distribution. For tests that judge states no run reaches. Only in test builds
    /// and under the `unchecked` feature.
    #[cfg(any(test, feature = "unchecked"))]
    #[doc(hidden)]
    #[must_use]
    pub fn from_parts(eta: f64, past: Vec<f64>, weights: Vec<f64>, dist: Vec<f64>) -> State {
        State {
            eta,
            past,
            dist,
            given: Some(weights),
        }
    }
}

/// Whether `a` and `b` agree within [`TOLERANCE`], relative to the larger of the two; a value
/// that is not finite agrees only with itself.
fn close(a: f64, b: f64) -> bool {
    a == b || (a.is_finite() && b.is_finite() && (a - b).abs() <= TOLERANCE * a.abs().max(b.abs()))
}

/// The learning rate set from the number of options and of rounds, `√(ln n / rounds)`; 0 when
/// there are no rounds or no options.
///
/// Lean: `tunedRate`, `MultiplicativeWeights.tunedRegret`.
///
/// # Examples
///
/// ```
/// use algodesign::approx::multiplicative_weights::tuned_rate;
///
/// assert!((tuned_rate(4, 100) - (4f64.ln() / 100.0).sqrt()).abs() < 1e-15);
/// assert_eq!(tuned_rate(4, 0), 0.0);
/// ```
#[must_use]
pub fn tuned_rate(n: usize, rounds: usize) -> f64 {
    if n == 0 || rounds == 0 {
        return 0.0;
    }
    #[allow(clippy::cast_precision_loss)] // counts far below 2^53
    let (n, rounds) = (n as f64, rounds as f64);
    (n.ln() / rounds).sqrt()
}

/// The method's run over a sequence of rounds: the distribution reported before each round, your
/// expected cost in each, and their total.
#[derive(Debug, Clone, PartialEq)]
pub struct Run {
    /// The distribution reported before each round.
    pub distributions: Vec<Vec<f64>>,
    /// Your expected cost in each round.
    pub expected: Vec<f64>,
    /// Your expected total cost.
    pub total: f64,
}

/// Multiplicative weights, in the Hedge form, over the rounds `costs` (each a list of every
/// option's cost), with learning rate `eta`: the distribution before each round, your expected
/// cost in each, and the total. For costs in `[-1, 1]` the total exceeds every option's total
/// cost by at most `ln n / η + η T` for `η > 0`.
///
/// Cost: one round per row of `costs`, each one exponential per option.
///
/// Lean: `Ops.yourCost`, `MultiplicativeWeights.regretWithinRate`,
/// `MultiplicativeWeights.contract`.
///
/// # Errors
///
/// As [`State::start`] and [`State::round`]; the number of options is the first row's length (0
/// for no rounds).
///
/// # Examples
///
/// ```
/// use algodesign::approx::multiplicative_weights::hedge;
///
/// let costs = [vec![0.0, 1.0, -1.0], vec![1.0, -1.0, 0.0], vec![-1.0, 0.0, 1.0]];
/// let run = hedge(&costs, 2f64.ln()).unwrap();
/// assert!((run.total - 4.0 / 7.0).abs() < 1e-12); // 0 + 1/7 + 3/7
/// ```
pub fn hedge(costs: &[Vec<f64>], eta: f64) -> Result<Run, ApproxError> {
    let mut state = State::start(costs.first().map_or(0, Vec::len), eta)?;
    let mut run = Run {
        distributions: Vec::with_capacity(costs.len()),
        expected: Vec::with_capacity(costs.len()),
        total: 0.0,
    };
    for row in costs {
        let dist = state.dist.clone();
        let expected = state.round(row)?;
        run.distributions.push(dist);
        run.expected.push(expected);
        run.total += expected;
    }
    Ok(run)
}

#[cfg(test)]
#[path = "unit_tests/multiplicative_weights.rs"]
mod tests;
