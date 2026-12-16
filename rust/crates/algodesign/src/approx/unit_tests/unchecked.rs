// SPDX-License-Identifier: Apache-2.0
//! What the approx module keeps out of reach, as doctests. Each example compiles only with the
//! `unchecked` feature, or not at all, and checks the error code it fails with; with the feature
//! on, the feature-gated ones run. Compiled only when rustdoc collects doctests, so no page of the
//! documentation shows them.

/// `set_cover::State::from_parts` needs the `unchecked` feature.
///
#[cfg_attr(not(feature = "unchecked"), doc = "```compile_fail,E0599")]
#[cfg_attr(feature = "unchecked", doc = "```")]
/// use algodesign::approx::set_cover::State;
/// use algodesign::approx::Instance;
/// use algodesign::lp::Fraction;
///
/// // One element in one set of cost 1, chosen, but the element has no price.
/// let instance = Instance::new(1, &[vec![0]], vec![Fraction::from(1)]).unwrap();
/// let s = State::from_parts(&instance, vec![0], vec![None]);
/// assert_eq!(s.check_valid(), Ok(Some("invariant 1 (prices_sum_to_cost)")));
/// ```
pub struct SetCoverParts;

/// `multiplicative_weights::State::from_parts` needs the `unchecked` feature.
///
#[cfg_attr(not(feature = "unchecked"), doc = "```compile_fail,E0599")]
#[cfg_attr(feature = "unchecked", doc = "```")]
/// use algodesign::approx::multiplicative_weights::State;
///
/// // Past cost 0 but weight 2: invariant 1 fails.
/// let s = State::from_parts(1.0, vec![0.0], vec![2.0], vec![1.0]);
/// assert_eq!(s.check_valid(), Some("invariant 1 (weights_from_past_cost)"));
/// ```
pub struct MultiplicativeWeightsParts;
