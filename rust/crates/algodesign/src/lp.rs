// SPDX-License-Identifier: Apache-2.0
//! Linear programming: exact fractions, the duality certificate check, the simplex method, and
//! the min-cost flow lower bound from node potentials.
//!
//! - [`fraction`]: [`Fraction`], an exact rational number as a reduced pair of `i128`s, with
//!   checked arithmetic that reports a value too large instead of wrapping.
//! - [`duality`]: a linear program in standard form ([`Problem`]), a solution with one dual price
//!   per constraint ([`Certificate`]), and [`check`], which passes exactly when the prices prove
//!   the solution optimal.
//!   [`check_ray`] and [`check_farkas`] check the certificates of the other two answers: a ray
//!   along which the objective value grows without limit, and weights that prove no solution
//!   feasible.
//! - [`simplex`](mod@simplex): the simplex method on the tableau with Bland's rule, whose
//!   optimal answers come with dual prices that pass [`check`]. The tableau is kept as integers
//!   over one common denominator, and shown as fractions.
//! - [`general`]: the generalized simplex method, for right-hand sides of any sign: the tableau's
//!   signs pick primal, dual or criss-cross pivots, and every answer comes with its certificate.
//! - [`flow_bound`](mod@flow_bound): the lower bound node potentials give on the cost of a flow
//!   of a given value on the Flow chapter's network, and whether a flow meets complementary
//!   slackness, which holds exactly when it costs the bound.
//!
//! The check is the one of Vanderbei, *Linear Programming*, 5th ed. (2020), p. 69: one pass over
//! the constraint matrix, rows outside and columns inside, each entry adding to its row's
//! left-hand side and to its column's weighted sum; then four tests, in this order: every row
//! within its right-hand side and no value negative, no price negative, every column's weighted
//! sum at least its objective coefficient, and the two objective values equal. A fail names the
//! first test that fails.
//!
//! Lean counterpart: `lean/AlgoDesign/LP/Duality/Spec.lean`, the contract
//! `AlgoDesign.LP.Duality.Contract`, met by the check of `Duality/Check.lean`
//! (`AlgoDesign.LP.Duality.contract`).

use std::fmt;

pub mod duality;
pub mod flow_bound;
pub mod fraction;
pub mod general;
pub mod simplex;
mod tableau;

#[cfg(any(test, feature = "unchecked"))]
#[doc(hidden)]
pub mod naive;

pub use duality::{
    check, check_farkas, check_ray, check_with_reads, Certificate, Failure, Problem, Verdict,
};
pub use flow_bound::{flow_bound, FlowBound};
pub use fraction::Fraction;
pub use simplex::{simplex, simplex_with_pivots, Outcome};

/// Why a problem, a certificate or a fraction could not be built, or a check could not finish.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LpError {
    /// A list does not have the length the problem's shape asks for.
    Shape {
        /// The list: `"row"`, `"right-hand sides"`, `"values"` (the solution), `"prices"`, `"ray"`
        /// (one value per variable) or `"weights"` (one per constraint); for a flow network,
        /// `"costs"` or `"amounts"` (one per arrow) or `"potentials"` (one per vertex).
        what: &'static str,
        /// For a row, the row's index; for the other lists, the number of values given.
        index: usize,
    },
    /// A fraction with denominator 0.
    ZeroDenominator,
    /// A number, or a result of the arithmetic, does not fit the fraction type; in the simplex
    /// methods, an entry of the integer tableau or its denominator does not fit 128 bits.
    TooLarge,
    /// Text that is not a fraction: an integer, optionally followed by `/` and an integer.
    Parse,
}

impl fmt::Display for LpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Shape { what: "row", index } => {
                write!(f, "row {index} does not have one coefficient per variable")
            }
            Self::Shape { what, index } => {
                let per = match *what {
                    "values" | "ray" => "variable",
                    "costs" | "amounts" => "arrow",
                    "potentials" => "vertex",
                    _ => "constraint",
                };
                write!(f, "{index} {what}: one per {per} needed")
            }
            Self::ZeroDenominator => write!(f, "a fraction with denominator 0"),
            Self::TooLarge => write!(f, "too large for exact arithmetic: use a solver"),
            Self::Parse => write!(f, "not a fraction: expected an integer or num/den"),
        }
    }
}

impl std::error::Error for LpError {}

/// What this module keeps out of reach, as doctests: `cargo test --doc` collects them.
#[cfg(doctest)]
#[path = "lp/unit_tests/unchecked.rs"]
mod unchecked_doctests;
