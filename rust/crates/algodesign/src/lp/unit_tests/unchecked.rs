// SPDX-License-Identifier: Apache-2.0
//! What the lp module keeps out of reach, as doctests. Each example compiles only with the
//! `unchecked` feature, or not at all, and checks the error code it fails with; with the feature
//! on, the feature-gated ones run. Compiled only when rustdoc collects doctests, so no page of the
//! documentation shows them.

/// `simplex::State::from_parts` needs the `unchecked` feature.
///
#[cfg_attr(not(feature = "unchecked"), doc = "```compile_fail,E0599")]
#[cfg_attr(feature = "unchecked", doc = "```")]
/// use algodesign::lp::simplex::State;
/// use algodesign::lp::{Fraction, Problem};
///
/// // One constraint and no variable: the tableau is 2 rows of 2 numbers, here all 0.
/// let p = Problem::new(&[vec![]], vec![Fraction::from(1)], vec![]).unwrap();
/// let s = State::from_parts(&p, vec![0], vec![Fraction::ZERO; 4], Fraction::ZERO);
/// assert_eq!(s.check_valid(), Ok(Some("invariant 1 (basic_feasible)")));
/// ```
pub struct SimplexParts;
