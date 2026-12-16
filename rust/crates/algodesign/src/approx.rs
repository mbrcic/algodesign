// SPDX-License-Identifier: Apache-2.0
//! Approximation: methods with a proven bound on how far their answer is from the optimum.
//!
//! - [`set_cover`](mod@set_cover): greedy set cover with dual fitting, whose cover costs at most
//!   `H(d)` times an optimal one, `d` the largest set's size, and whose prices certify that bound.
//! - [`multiplicative_weights`](mod@multiplicative_weights): choosing among options round after
//!   round, within `ln n / η + η T` of the best option in hindsight.
//! - [`primal_dual`](mod@primal_dual): primal-dual vertex cover, within twice the optimum, its
//!   edge prices a certificate of the bound; and primal-dual set cover, within `f` times the
//!   optimum, `f` the most sets any element lies in, its element prices the certificate.
//! - [`lp_rounding`](mod@lp_rounding): set cover from the covering LP, by threshold rounding
//!   (within `f` times the optimum) and by randomized rounding (expected cost within
//!   `2⌈ln 2n⌉` times the LP value).
//! - [`tour`](mod@tour): tours of a metric, the double tree (within twice the optimum),
//!   Christofides' algorithm (within 3/2) and 2-opt.
//! - [`matching`](mod@matching): the minimum-weight perfect matching Christofides adds, by
//!   Edmonds' weighted matching algorithm.
//! - [`knapsack_fptas`](mod@knapsack_fptas): the knapsack FPTAS, within `(1 − ε)` of the
//!   optimum.
//!
//! Numbers are the Linear programming chapter's exact [`Fraction`](crate::lp::Fraction), so prices,
//! `H(d)` and the bounds compare exactly; multiplicative weights is in `f64`, since its weights are
//! irrational.
//!
//! Lean counterpart: `lean/AlgoDesign/Approx/`, one folder per method; greedy set cover's contract
//! is `AlgoDesign.Approx.SetCover.Contract`, met by `AlgoDesign.Approx.SetCover.contract`;
//! multiplicative weights' is `AlgoDesign.Approx.MultiplicativeWeights.Contract`, met by
//! `AlgoDesign.Approx.MultiplicativeWeights.contract`.

use std::fmt;

pub mod knapsack_fptas;
pub mod lp_rounding;
pub mod matching;
pub mod multiplicative_weights;
pub mod primal_dual;
pub mod set_cover;
pub mod tour;

#[cfg(any(test, feature = "unchecked"))]
#[doc(hidden)]
pub mod naive;

pub use lp_rounding::{lp_rounding, randomized_rounding, solve_cover_lp, Rounding};
pub use multiplicative_weights::{hedge, tuned_rate};
pub use primal_dual::{primal_dual_set_cover, SetCoverPricing};
pub use set_cover::{greedy_set_cover, greedy_set_cover_with_comparisons, Cover, Instance};

/// Why an instance could not be built, or a method could not finish.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ApproxError {
    /// The number of costs is not the number of sets.
    Costs {
        /// How many sets were given.
        sets: usize,
        /// How many costs were given.
        costs: usize,
    },
    /// A set names an element outside `0..n`.
    Element {
        /// The set, counted from 0.
        set: usize,
        /// The element it names.
        element: usize,
    },
    /// An element lies in no set, so no cover exists: the lowest such element.
    Uncovered {
        /// The element, counted from 0.
        element: usize,
    },
    /// A set with a negative cost, where a method needs every cost non-negative: the first such
    /// set.
    NegativeCost {
        /// The set, counted from 0.
        set: usize,
    },
    /// A result of the arithmetic does not fit the fraction type.
    TooLarge,
    /// A learning rate that is not a finite number.
    Rate,
    /// The number of costs in a round is not the number of options.
    CostCount {
        /// How many options there are.
        options: usize,
        /// How many costs were given.
        costs: usize,
    },
    /// An edge names a vertex outside `0..n`.
    Vertex {
        /// The edge, counted from 0.
        edge: usize,
        /// The vertex it names.
        vertex: usize,
    },
    /// A distance table with no points.
    NoPoints,
    /// A distance table that is not square, not symmetric, not zero on the diagonal, or has a
    /// negative entry: the first row of the wrong length, and otherwise the first such entry, row
    /// by row.
    DistanceTable {
        /// The row, counted from 0.
        row: usize,
        /// The column, counted from 0.
        col: usize,
    },
    /// A list of points that is not a closed tour of the table's points.
    NotATour,
    /// The number of weights is not the number of values.
    Items {
        /// How many values were given.
        values: usize,
        /// How many weights were given.
        weights: usize,
    },
    /// A negative value, weight or capacity.
    Negative,
    /// An `ε` that is not positive.
    Epsilon,
    /// A cost outside `[-1, 1]`, or not a number: the first such option.
    CostOutOfRange {
        /// The option, counted from 0.
        option: usize,
    },
}

impl fmt::Display for ApproxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Costs { sets, costs } => write!(f, "{costs} costs for {sets} sets"),
            Self::Element { set, element } => {
                write!(f, "set {set} names element {element}, outside the elements")
            }
            Self::Uncovered { element } => {
                write!(f, "element {element} lies in no set, so no cover exists")
            }
            Self::NegativeCost { set } => {
                write!(
                    f,
                    "set {set} has a negative cost, so the covering LP is unbounded"
                )
            }
            Self::TooLarge => write!(f, "too large for exact arithmetic"),
            Self::Rate => write!(f, "the learning rate is not a finite number"),
            Self::CostCount { options, costs } => {
                write!(f, "{costs} costs for {options} options")
            }
            Self::Vertex { edge, vertex } => {
                write!(f, "edge {edge} names vertex {vertex}, outside the vertices")
            }
            Self::NoPoints => write!(f, "a distance table with no points"),
            Self::DistanceTable { row, col } => write!(
                f,
                "the distance table is not square, symmetric, zero on the diagonal and \
                 non-negative at row {row}, column {col}"
            ),
            Self::NotATour => write!(f, "not a closed tour of the table's points"),
            Self::Items { values, weights } => write!(f, "{weights} weights for {values} values"),
            Self::Negative => write!(f, "a negative value, weight or capacity"),
            Self::Epsilon => write!(f, "epsilon is not positive"),
            Self::CostOutOfRange { option } => {
                write!(f, "option {option}'s cost lies outside [-1, 1]")
            }
        }
    }
}

impl std::error::Error for ApproxError {}

/// What this module keeps out of reach, as doctests: `cargo test --doc` collects them.
#[cfg(doctest)]
#[path = "approx/unit_tests/unchecked.rs"]
mod unchecked_doctests;
