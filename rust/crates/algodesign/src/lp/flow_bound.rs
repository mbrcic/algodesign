// SPDX-License-Identifier: Apache-2.0
//! The min-cost flow lower bound from node potentials, on the Flow chapter's network.
//!
//! Node potentials `π` put an integer on every vertex; they are the Flow chapter's node potentials.
//! Arrow `i` from `u` to `v`, with cost `c(u, v)`, has the reduced cost `c(u, v) + π(u) - π(v)`,
//! the Flow chapter's reduced cost along it. Every flow of value `d` from the source `s` to the
//! sink `t` costs at least `d · (π(t) - π(s))` plus, over every arrow with a negative reduced cost,
//! its capacity times that reduced cost. A flow of value `d` costs exactly the bound under
//! complementary slackness: every arrow with a negative reduced cost is full and every arrow with a
//! positive reduced cost is empty. On a flow within capacity that is the Flow chapter's
//! reduced-cost check (`MinCostFlow::is_reduced_costs_non_negative`), so the cheapest flow's
//! potentials give a bound equal to its cost (Ahuja, Magnanti and Orlin, *Network Flows*, Theorem
//! 9.5, p. 312; reduced costs pp. 308 and 312, with the opposite sign convention; the bound in
//! reduced costs, (9.15), p. 313).
//!
//! The costs and the potentials are any `i64`s, negative ones included. Cost: one pass over the
//! arrows.
//!
//! **Against the Python, and how fast.** The same single pass. The Rust sums in `i128` with
//! checked arithmetic; when a step outgrows it, it sums the bound again in 256 bits, which always
//! hold it. It reports a bound that does not fit an `i64` as an error, where the Python's integers
//! grow as far as they need to.
//!
//! Lean counterpart: `lean/AlgoDesign/LP/FlowBound.lean`, the bound `FlowBound.lowerBound_le` and
//! its equality `FlowBound.flowCost_eq_iff`.

use super::fraction::wide_mul;
use super::LpError;
use crate::flows::{Capacity, Network};

/// The bound node potentials give on a flow network, and whether a flow and the potentials meet
/// complementary slackness.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FlowBound {
    /// The demand times the sink's potential less the source's, plus, over every arrow with a
    /// negative reduced cost, its capacity times that reduced cost. Lean: `FlowBound.lowerBound`.
    pub bound: i64,
    /// Whether every arrow with a negative reduced cost is full and every arrow with a positive
    /// reduced cost is empty. Lean: `FlowBound.ComplementarySlackness`.
    pub complementary_slackness: bool,
}

/// The lower bound that the node potentials `potentials` give on the cost of a flow of value
/// `amount` on `net`, arrow `i` costing `cost[i]` per unit, and whether `flow` meets complementary
/// slackness under them. For a flow of value `amount`, its cost is at least the bound, and equal to
/// it exactly under complementary slackness. `O(n + m)` for `n` vertices and `m` arrows.
///
/// Lean: `FlowBound.lowerBound`, `FlowBound.ComplementarySlackness`; the bound
/// `FlowBound.lowerBound_le` and its equality `FlowBound.flowCost_eq_iff`.
///
/// # Errors
///
/// [`LpError::Shape`] when `cost` or `flow` does not have one entry per arrow, or `potentials` one
/// per vertex; [`LpError::TooLarge`] when the bound does not fit an `i64`.
///
/// # Examples
///
/// ```
/// use algodesign::flows::Network;
/// use algodesign::graphs::Digraph;
/// use algodesign::lp::flow_bound;
///
/// // s = 0, a = 1, b = 2, t = 3; four units, one along s → a → t and three along s → b → t.
/// let g = Digraph::new(4, &[(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]).unwrap();
/// let net = Network::new(g, vec![3u64, 3, 3, 3, 4], 0, 3).unwrap();
/// let b = flow_bound(&net, &[4, 4, 2, 4, 3], &[0, 4, 5, 8], 4, &[1, 3, 0, 1, 3]).unwrap();
/// // 4 · (8 - 0) plus s → b's reduced cost 4 + 0 - 5 = -1 times its capacity 3
/// assert_eq!(b.bound, 29);
/// assert!(b.complementary_slackness);
/// ```
pub fn flow_bound<C: Capacity>(
    net: &Network<C>,
    cost: &[i64],
    potentials: &[i64],
    amount: u64,
    flow: &[C],
) -> Result<FlowBound, LpError> {
    let arrows = net.arrow_count();
    for (what, given, needed) in [
        ("costs", cost.len(), arrows),
        ("potentials", potentials.len(), net.n()),
        ("amounts", flow.len(), arrows),
    ] {
        if given != needed {
            return Err(LpError::Shape { what, index: given });
        }
    }
    // The pass in `i128`; when a step outgrows it, the whole pass runs again in 256 bits.
    let (bound, complementary_slackness) = match narrow_pass(net, cost, potentials, amount, flow) {
        Some((bound, complementary_slackness)) => {
            (i64::try_from(bound).ok(), complementary_slackness)
        }
        None => wide_pass(net, cost, potentials, amount, flow),
    };
    let bound = bound.ok_or(LpError::TooLarge)?;
    Ok(FlowBound {
        bound,
        complementary_slackness,
    })
}

/// The bound in `i128` with complementary slackness, or `None` when a step outgrows an `i128`.
/// The shapes are already checked.
fn narrow_pass<C: Capacity>(
    net: &Network<C>,
    cost: &[i64],
    potentials: &[i64],
    amount: u64,
    flow: &[C],
) -> Option<(i128, bool)> {
    let g = net.graph();
    let pi = |v: u32| i128::from(potentials[v as usize]);
    let (s, t) = (net.source(), net.sink());
    let mut bound = i128::from(amount).checked_mul(pi(t) - pi(s))?;
    let mut complementary_slackness = true;
    for (i, (&c, &x)) in cost.iter().zip(flow).enumerate() {
        let (u, v) = g.arrow(i);
        // Three `i64`s fit an `i128` with room to spare.
        let reduced = i128::from(c) + pi(u) - pi(v);
        let capacity = net.arrow_capacity(i);
        if reduced < 0 {
            let term = reduced.checked_mul(i128::from(capacity.to_u64()))?;
            bound = bound.checked_add(term)?;
            complementary_slackness &= x == capacity;
        } else if reduced > 0 {
            complementary_slackness &= x == C::ZERO;
        }
    }
    Some((bound, complementary_slackness))
}

/// The same pass in 256 bits, which always hold the bound: the bound if it fits an `i64`, with
/// complementary slackness. Run only after the `i128` pass overflows.
fn wide_pass<C: Capacity>(
    net: &Network<C>,
    cost: &[i64],
    potentials: &[i64],
    amount: u64,
    flow: &[C],
) -> (Option<i64>, bool) {
    let g = net.graph();
    let pi = |v: u32| i128::from(potentials[v as usize]);
    let (s, t) = (net.source(), net.sink());
    let mut bound = Wide256::product(pi(t) - pi(s), amount);
    let mut complementary_slackness = true;
    for (i, (&c, &x)) in cost.iter().zip(flow).enumerate() {
        let (u, v) = g.arrow(i);
        let reduced = i128::from(c) + pi(u) - pi(v);
        let capacity = net.arrow_capacity(i);
        if reduced < 0 {
            bound = bound.add(Wide256::product(reduced, capacity.to_u64()));
            complementary_slackness &= x == capacity;
        } else if reduced > 0 {
            complementary_slackness &= x == C::ZERO;
        }
    }
    (bound.to_i64(), complementary_slackness)
}

/// A signed integer of 256 bits in two's complement, `high · 2^128 + low`, for a bound whose sum
/// outgrows an `i128`. Each term is below `2^130` in magnitude and there are at most `2^31`
/// arrows, so every sum stays below `2^161` and `high` never overflows.
#[derive(Debug, Clone, Copy)]
struct Wide256 {
    /// The high half, carrying the sign.
    high: i128,
    /// The low half.
    low: u128,
}

impl Wide256 {
    /// `a · b`, exactly.
    fn product(a: i128, b: u64) -> Wide256 {
        let (high, low) = wide_mul(a.unsigned_abs(), u128::from(b));
        // The magnitude is below 2^130, so `high` is at most 3.
        let magnitude = Wide256 {
            high: high as i128,
            low,
        };
        if a < 0 {
            // Two's complement: flip every bit, then add 1.
            let low = (!magnitude.low).wrapping_add(1);
            Wide256 {
                high: !magnitude.high + i128::from(low == 0),
                low,
            }
        } else {
            magnitude
        }
    }

    /// The sum.
    fn add(self, other: Wide256) -> Wide256 {
        let (low, carry) = self.low.overflowing_add(other.low);
        Wide256 {
            high: self.high + other.high + i128::from(carry),
            low,
        }
    }

    /// The value, if it fits an `i64`.
    fn to_i64(self) -> Option<i64> {
        // An `i128` is a high half of all zeros or all ones, the low half's top bit the same.
        let v = self.low as i128;
        let fits = self.high == if v < 0 { -1 } else { 0 };
        fits.then(|| i64::try_from(v).ok()).flatten()
    }
}

#[cfg(test)]
#[path = "unit_tests/flow_bound.rs"]
mod tests;
