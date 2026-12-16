// SPDX-License-Identifier: Apache-2.0
//! Primal-dual vertex cover, within twice the optimum, and primal-dual set cover, within `f`
//! times it.
//!
//! A graph has vertices `0, …, n - 1`, each with a weight, and edges in a stated order. Each edge
//! gets a price (its dual variable), and a vertex is tight when the prices of its edges add up to
//! its weight. The method takes the edges in order:
//!
//! - an edge with an endpoint already in the cover gets price 0;
//! - otherwise its price rises until an endpoint is tight, by the smaller of the two endpoints'
//!   slacks (weight minus the prices already on its edges), and every endpoint that became tight
//!   enters the cover, the first endpoint first.
//!
//! A loop `(u, u)` counts once at `u`, so its price rises until `u` is tight. This is the pricing
//! method of Kleinberg and Tardos, *Algorithm Design*, §11.4, pp. 618–623 ("Let S be the set of
//! all tight nodes", p. 621; Vazirani, *Approximation Algorithms*, p. 128). With non-negative
//! weights the prices are dual feasible, every cover vertex is tight and each price is counted at
//! most twice, so the cover weighs at most twice what the prices add up to, which by weak duality
//! is at most an optimal cover's weight. With a negative weight the method still runs, and the
//! bound can fail. Every number is an exact [`Fraction`]; a number too large for one ends the run
//! with [`ApproxError::TooLarge`].
//!
//! Set cover (greedy set cover's [`Instance`]) is priced the same way, an element for an edge and
//! a set for a vertex (Vazirani, *Approximation Algorithms*, Algorithm 15.2 and Theorem 15.3,
//! p. 128; Kleinberg and Tardos, *Algorithm Design*, §11.4, the pricing method).
//! [`primal_dual_set_cover`] takes the elements in increasing order: an element already covered
//! keeps price 0; otherwise its price rises by the least slack (cost minus the prices of its
//! elements) among the sets holding it, and every set holding it that is now tight and not yet
//! chosen is chosen, in index order, and covers its elements. With non-negative costs the prices
//! are dual feasible for the covering LP, every chosen set is tight and each price is counted at
//! most `f` times, `f` the most sets any element lies in, so the cover costs at most `f` times the
//! prices' sum, which is at most an optimal cover's cost.
//!
//! **Against the Python, and how fast.** The same loops; this module keeps, for each vertex, what
//! its edges have paid and whether it is in the cover, so an edge costs a constant number of
//! fraction operations; for set cover it keeps each set's slack, lowered when one of its elements'
//! prices rises, and which sets are chosen and which elements covered, so an element costs a
//! constant number of fraction operations per set holding it, where the Python recomputes each
//! slack from the set's elements.
//! The bench is `cargo bench -p algodesign --bench approx -- primal_dual`.
//!
//! Lean counterpart: `AlgoDesign.Approx.PrimalDual` (`PrimalDual.lean`): `primalDual`, and
//! `primalDual_covers`, `primalDual_pricesFeasible`, `primalDual_le_twice`; for set cover,
//! `PrimalDualSetCover.covers`, `PrimalDualSetCover.pricesFeasible`,
//! `PrimalDualSetCover.le_f_opt`.
//!
//! # Examples
//!
//! The chapter's plaza: streets 0 to 5, set 0 the plaza zone over all six at €61, and sets 1 to 6
//! the streets' solo zones at €10, €12, €15, €20, €30 and €60. The run buys four solo zones, then
//! the plaza zone, for €118, and its prices add up to €61.
//!
//! ```
//! use algodesign::approx::{primal_dual_set_cover, Instance};
//! use algodesign::lp::Fraction;
//!
//! let zones: Vec<Vec<usize>> = [vec![0, 1, 2, 3, 4, 5]].into_iter()
//!     .chain((0..6).map(|s| vec![s])).collect();
//! let fees = [61, 10, 12, 15, 20, 30, 60].map(Fraction::from).to_vec();
//! let pricing = primal_dual_set_cover(&Instance::new(6, &zones, fees).unwrap()).unwrap();
//! assert_eq!((pricing.chosen, pricing.cost), (vec![1, 2, 3, 4, 0], Fraction::from(118)));
//! assert_eq!(pricing.prices, [10, 12, 15, 20, 4, 0].map(Fraction::from));
//! ```

use super::set_cover::Instance;
use super::ApproxError;
use crate::lp::Fraction;

/// A vertex cover instance: each vertex's weight, and the edges in the stated order.
///
/// Lean: `PrimalDual.Instance`.
///
/// # Examples
///
/// ```
/// use algodesign::approx::primal_dual::WeightedGraph;
/// use algodesign::lp::Fraction;
///
/// let g = WeightedGraph::new(vec![Fraction::from(5), Fraction::from(5)], &[(0, 1)]).unwrap();
/// assert_eq!((g.n(), g.edges()), (2, &[(0, 1)][..]));
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WeightedGraph {
    /// Each vertex's weight.
    weights: Vec<Fraction>,
    /// The edges, in the stated order.
    edges: Vec<(usize, usize)>,
}

impl WeightedGraph {
    /// The graph with the given vertex weights and edges, in the order given.
    ///
    /// # Errors
    ///
    /// [`ApproxError::Vertex`] if an edge names a vertex outside `0..n`.
    pub fn new(weights: Vec<Fraction>, edges: &[(usize, usize)]) -> Result<Self, ApproxError> {
        let n = weights.len();
        for (edge, &(u, v)) in edges.iter().enumerate() {
            if let Some(vertex) = [u, v].into_iter().find(|&x| x >= n) {
                return Err(ApproxError::Vertex { edge, vertex });
            }
        }
        Ok(WeightedGraph {
            weights,
            edges: edges.to_vec(),
        })
    }

    /// The number of vertices.
    #[must_use]
    pub fn n(&self) -> usize {
        self.weights.len()
    }

    /// Vertex `v`'s weight.
    ///
    /// # Panics
    ///
    /// If `v` is not a vertex.
    #[must_use]
    pub fn weight(&self, v: usize) -> Fraction {
        self.weights[v]
    }

    /// The edges, in the stated order.
    #[must_use]
    pub fn edges(&self) -> &[(usize, usize)] {
        &self.edges
    }
}

/// The method's answer: the cover in the order its vertices entered, each edge's price, and the
/// cover's weight.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct VertexCover {
    /// The cover, in the order its vertices entered.
    pub cover: Vec<usize>,
    /// Each edge's price, in edge order.
    pub prices: Vec<Fraction>,
    /// The cover's weight.
    pub weight: Fraction,
}

/// Primal-dual vertex cover: the cover in the order its vertices entered, each edge's price, and
/// the cover's weight. With non-negative weights the cover weighs at most twice the prices' sum,
/// which is at most an optimal cover's weight.
///
/// Cost: one pass over the edges, a constant number of fraction operations each.
///
/// Lean: `PrimalDual.primalDual`, `PrimalDual.primalDual_covers`,
/// `PrimalDual.primalDual_pricesFeasible`, `PrimalDual.primalDual_le_twice`.
///
/// # Errors
///
/// [`ApproxError::TooLarge`] if a number the method computes does not fit a [`Fraction`].
///
/// # Examples
///
/// ```
/// use algodesign::approx::primal_dual::{primal_dual_vertex_cover, WeightedGraph};
/// use algodesign::lp::Fraction;
///
/// // One edge whose two endpoints weigh 5: one raise of 5 makes both tight, and both enter.
/// let g = WeightedGraph::new(vec![Fraction::from(5), Fraction::from(5)], &[(0, 1)]).unwrap();
/// let answer = primal_dual_vertex_cover(&g).unwrap();
/// assert_eq!(answer.cover, vec![0, 1]);
/// assert_eq!(answer.prices, vec![Fraction::from(5)]);
/// assert_eq!(answer.weight, Fraction::from(10));
/// ```
pub fn primal_dual_vertex_cover(graph: &WeightedGraph) -> Result<VertexCover, ApproxError> {
    let n = graph.n();
    let mut paid = vec![Fraction::ZERO; n];
    let mut in_cover = vec![false; n];
    let mut cover = Vec::new();
    let mut prices = Vec::with_capacity(graph.edges.len());
    for &(u, v) in &graph.edges {
        if in_cover[u] || in_cover[v] {
            prices.push(Fraction::ZERO);
            continue;
        }
        let slack_u = sub(graph.weights[u], paid[u])?;
        let slack_v = sub(graph.weights[v], paid[v])?;
        let raise = slack_u.min(slack_v);
        paid[u] = add(paid[u], raise)?;
        if v != u {
            paid[v] = add(paid[v], raise)?;
        }
        if paid[u] == graph.weights[u] {
            in_cover[u] = true;
            cover.push(u);
        }
        if v != u && paid[v] == graph.weights[v] {
            in_cover[v] = true;
            cover.push(v);
        }
        prices.push(raise);
    }
    let mut weight = Fraction::ZERO;
    for &v in &cover {
        weight = add(weight, graph.weights[v])?;
    }
    Ok(VertexCover {
        cover,
        prices,
        weight,
    })
}

/// Primal-dual set cover's answer: the chosen sets in the order they were chosen, each element's
/// price, and the cover's cost.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SetCoverPricing {
    /// The chosen sets, in the order they were chosen.
    pub chosen: Vec<usize>,
    /// Each element's price, in element order.
    pub prices: Vec<Fraction>,
    /// The cover's cost.
    pub cost: Fraction,
}

/// Primal-dual set cover: the chosen sets in the order they were chosen, each element's price,
/// and the cover's cost. With non-negative costs the cover costs at most `f` times the prices'
/// sum, `f` the most sets any element lies in, and the prices' sum is at most an optimal cover's
/// cost.
///
/// Cost: one pass over the elements, a constant number of fraction operations per set holding
/// each element not yet covered, and one pass over each chosen set's elements.
///
/// Lean: `PrimalDualSetCover.covers`, `PrimalDualSetCover.pricesFeasible`,
/// `PrimalDualSetCover.le_f_opt`.
///
/// # Errors
///
/// [`ApproxError::Uncovered`] naming the lowest element in no set; [`ApproxError::TooLarge`] if a
/// number the method computes does not fit a [`Fraction`].
///
/// # Examples
///
/// ```
/// use algodesign::approx::primal_dual::primal_dual_set_cover;
/// use algodesign::approx::Instance;
/// use algodesign::lp::Fraction;
///
/// // The small square: street 0's price rises to 1, which makes zones 0 and 2 tight.
/// let sets = [vec![0, 1], vec![1, 2], vec![0, 2]];
/// let square = Instance::new(3, &sets, vec![Fraction::from(1); 3]);
/// let answer = primal_dual_set_cover(&square.unwrap()).unwrap();
/// assert_eq!(answer.chosen, vec![0, 2]);
/// assert_eq!(answer.prices, vec![Fraction::from(1), Fraction::ZERO, Fraction::ZERO]);
/// assert_eq!(answer.cost, Fraction::from(2));
/// ```
pub fn primal_dual_set_cover(instance: &Instance) -> Result<SetCoverPricing, ApproxError> {
    let (n, m) = (instance.n(), instance.m());
    let mut slack: Vec<Fraction> = (0..m).map(|i| instance.cost(i)).collect();
    let mut prices = vec![Fraction::ZERO; n];
    let mut chosen = Vec::new();
    let mut is_chosen = vec![false; m];
    let mut covered = vec![false; n];
    for e in 0..n {
        if covered[e] {
            continue;
        }
        let containing = instance.containing(e);
        let Some(raise) = containing.iter().map(|&i| slack[i]).min() else {
            return Err(ApproxError::Uncovered { element: e });
        };
        prices[e] = add(prices[e], raise)?;
        for &i in containing {
            slack[i] = sub(slack[i], raise)?;
        }
        for &i in containing {
            if slack[i] == Fraction::ZERO && !is_chosen[i] {
                is_chosen[i] = true;
                chosen.push(i);
                for &u in instance.set(i) {
                    covered[u] = true;
                }
            }
        }
    }
    let mut cost = Fraction::ZERO;
    for &i in &chosen {
        cost = add(cost, instance.cost(i))?;
    }
    Ok(SetCoverPricing {
        chosen,
        prices,
        cost,
    })
}

/// `a + b`, or [`ApproxError::TooLarge`].
fn add(a: Fraction, b: Fraction) -> Result<Fraction, ApproxError> {
    a.checked_add(b).ok_or(ApproxError::TooLarge)
}

/// `a - b`, or [`ApproxError::TooLarge`].
fn sub(a: Fraction, b: Fraction) -> Result<Fraction, ApproxError> {
    a.checked_sub(b).ok_or(ApproxError::TooLarge)
}

#[cfg(test)]
#[path = "unit_tests/primal_dual.rs"]
mod tests;
