// SPDX-License-Identifier: Apache-2.0
//! Greedy set cover with dual fitting.
//!
//! An instance has elements `0, …, n - 1` and sets `0, …, m - 1`, each a set of elements with a
//! cost. The method starts with nothing chosen and takes one set per step:
//!
//! - it compares every set not yet chosen, and takes the one with the lowest cost per newly
//!   covered element, a tie going to the lowest set index;
//! - each element the set newly covers gets that cost per newly covered element as its price;
//! - it stops when every element is covered.
//!
//! An element that lies in no set makes a cover impossible, and the method reports the lowest such
//! element instead of starting. This is the plain loop of Williamson and Shmoys, *The Design of
//! Approximation Algorithms*, Algorithm 1.2, p. 25 (Kleinberg and Tardos, *Algorithm Design*,
//! p. 613); the tie rule is that of Cormen et al., Exercise 35.3-1; the prices are Vazirani's,
//! *Approximation Algorithms*, p. 16. With non-negative costs the cover costs at most `H(d)` times
//! an optimal one, `d` the largest set's size and `H(d) = 1 + 1/2 + … + 1/d`, and the prices
//! divided by `H(d)` are dual feasible, so they bound the optimum from below (Williamson and
//! Shmoys, Theorem 1.12, pp. 26–27). With a negative cost the method still runs, and the bound can
//! fail. Every number is an exact [`Fraction`]; a number too large for one ends the run with
//! [`ApproxError::TooLarge`].
//!
//! [`State`] is a state of the method: [`State::start`] and [`State::step`] run it one set at a
//! time. It has one check per piece of the Lean `Valid`, for a caller to run on any state
//! ([`State::check_valid`] names the first piece that fails); the method itself calls none.
//! [`greedy_set_cover_with_comparisons`] runs that plain loop to the end; [`greedy_set_cover`]
//! takes the same sets in the same order, with the same prices, through a lazy priority queue
//! when no cost is negative.
//!
//! **Against the Python, and how fast.** The Python finds each set's newly covered elements by a
//! set difference at every step; this module keeps, for each set, how many of its elements are not
//! yet covered, and lowers those counts through a list of the sets each element lies in when the
//! element is covered, so a step compares the remaining sets without reading their elements.
//! [`greedy_set_cover`] compares fewer: it keeps the sets in a priority queue by their cost per
//! newly covered element, ties to the lower index, and recomputes only the key of the set on top.
//! With non-negative costs a set's key never falls as elements get covered, so a key in the queue
//! is at most its set's key now; the set on top is taken when its key now still goes before the
//! next one, and otherwise goes back with its new key. A negative cost makes a key fall, and the
//! plain loop runs instead. The bench is `cargo bench -p algodesign --bench approx -- set_cover`.
//!
//! Lean counterpart: `AlgoDesign.Approx.SetCover` (`SetCover.lean`, the start and the step in
//! `SetCover/Greedy.lean`), the contract `AlgoDesign.Approx.SetCover.Contract` in
//! `SetCover/Spec.lean`, met by `AlgoDesign.Approx.SetCover.contract`.
//!
//! # Examples
//!
//! The chapter's east quarter: streets 1 to 8 are elements 0 to 7, zones P1 to P5 are sets 0 to
//! 4, and greedy takes P1, P2, P5 and P3 for €20.
//!
//! ```
//! use algodesign::approx::{greedy_set_cover, Instance};
//! use algodesign::lp::Fraction;
//!
//! let zones = [vec![0, 5, 7], vec![0, 2, 4], vec![1, 3, 4], vec![0, 5, 6, 7], vec![1, 6]];
//! let fees = [3, 3, 10, 12, 4].map(Fraction::from).to_vec();
//! let cover = greedy_set_cover(&Instance::new(8, &zones, fees).unwrap()).unwrap();
//! assert_eq!((cover.chosen, cover.cost), (vec![0, 1, 4, 2], Fraction::from(20)));
//! ```

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::ApproxError;
use crate::lp::Fraction;

/// A set cover instance: elements `0, …, n - 1`, and sets, each a set of elements with a cost.
///
/// Lean: `SetCover.Instance` (`Instance.ofLists` reads one from lists).
///
/// # Examples
///
/// ```
/// use algodesign::approx::Instance;
/// use algodesign::lp::Fraction;
///
/// let costs = vec![Fraction::from(3), Fraction::from(2)];
/// let instance = Instance::new(3, &[vec![0, 1], vec![2, 1, 2]], costs).unwrap();
/// assert_eq!((instance.n(), instance.m()), (3, 2));
/// assert_eq!(instance.set(1), &[1, 2]);
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Instance {
    /// The number of elements.
    n: usize,
    /// Each set's elements, in increasing order, each once.
    sets: Vec<Vec<usize>>,
    /// Each set's cost.
    costs: Vec<Fraction>,
    /// For each element, the sets it lies in, in increasing order.
    containing: Vec<Vec<usize>>,
}

impl Instance {
    /// The instance with `n` elements and the given sets and costs, one cost per set. A set may
    /// name an element twice; it holds it once.
    ///
    /// Cost: one pass over the sets' elements, and a sort of each set.
    ///
    /// # Errors
    ///
    /// [`ApproxError::Costs`] if there is not one cost per set; [`ApproxError::Element`] if a set
    /// names an element outside `0..n`.
    pub fn new(
        n: usize,
        sets: &[Vec<usize>],
        costs: Vec<Fraction>,
    ) -> Result<Instance, ApproxError> {
        if costs.len() != sets.len() {
            return Err(ApproxError::Costs {
                sets: sets.len(),
                costs: costs.len(),
            });
        }
        let mut held = Vec::with_capacity(sets.len());
        let mut containing = vec![Vec::new(); n];
        for (j, set) in sets.iter().enumerate() {
            if let Some(&element) = set.iter().find(|&&e| e >= n) {
                return Err(ApproxError::Element { set: j, element });
            }
            let mut set = set.clone();
            set.sort_unstable();
            set.dedup();
            for &e in &set {
                containing[e].push(j);
            }
            held.push(set);
        }
        Ok(Instance {
            n,
            sets: held,
            costs,
            containing,
        })
    }

    /// The number of elements.
    #[must_use]
    pub fn n(&self) -> usize {
        self.n
    }

    /// The number of sets.
    #[must_use]
    pub fn m(&self) -> usize {
        self.sets.len()
    }

    /// Set `j`'s elements, in increasing order.
    ///
    /// # Panics
    ///
    /// If `j` is not a set.
    #[must_use]
    pub fn set(&self, j: usize) -> &[usize] {
        &self.sets[j]
    }

    /// Set `j`'s cost.
    ///
    /// # Panics
    ///
    /// If `j` is not a set.
    #[must_use]
    pub fn cost(&self, j: usize) -> Fraction {
        self.costs[j]
    }

    /// The largest set's size, `d`.
    ///
    /// Lean: `maxSize`.
    #[must_use]
    pub fn max_size(&self) -> usize {
        self.sets.iter().map(Vec::len).max().unwrap_or(0)
    }

    /// The sets element `e` lies in, in increasing order.
    ///
    /// # Panics
    ///
    /// If `e` is not an element.
    pub(crate) fn containing(&self, e: usize) -> &[usize] {
        &self.containing[e]
    }
}

/// What one step of the method finds.
///
/// Lean: `SetCover.Step`; the Lean step also hands back the next state, which here is the state
/// itself, changed in place.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Step {
    /// No set covers an element not yet covered: every element is covered.
    Done,
    /// One set taken, after comparing `compared` sets, every set not yet chosen.
    Take {
        /// The set taken.
        set: usize,
        /// How many sets the step compared.
        compared: usize,
    },
}

/// The method's answer: the chosen sets, each element's price, and the cover's cost.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Cover {
    /// The chosen sets, in the order they were taken.
    pub chosen: Vec<usize>,
    /// Each element's price, which sum to `cost`.
    pub prices: Vec<Fraction>,
    /// The chosen sets' cost.
    pub cost: Fraction,
}

/// The labels [`State::check_valid`] gives, in the order of the Lean `Valid`.
const LABELS: [&str; 2] = [
    "invariant 1 (prices_sum_to_cost)",
    "invariant 2 (most_cost_effective)",
];

/// A state of the method: the instance, the sets chosen so far in the order they were taken, and
/// a price for each element that has one.
///
/// Beside these, the state keeps which elements are covered, how many are not, which sets are
/// chosen, and for each set how many of its elements are not yet covered: each is a function of
/// the chosen sets, kept so a step reads none of the sets' elements but the taken set's. A state
/// comes from [`State::start`] and changes only by [`State::step`]. Test builds and the
/// `unchecked` feature also build states from their parts, to judge states no run reaches:
/// `cargo test --features unchecked`.
///
/// Lean: `SetCover.State`; the checks below are the pieces of its `Valid`.
///
/// # Examples
///
/// ```
/// use algodesign::approx::set_cover::{State, Step};
/// use algodesign::approx::Instance;
/// use algodesign::lp::Fraction;
///
/// // Elements 0 to 3: {0, 1, 2} for 3 (1 per element), {2, 3} for 1 (1/2), {3} for 1 (1).
/// let costs = [3, 1, 1].map(Fraction::from).to_vec();
/// let instance = Instance::new(4, &[vec![0, 1, 2], vec![2, 3], vec![3]], costs).unwrap();
/// let mut s = State::start(&instance).unwrap();
/// assert_eq!(s.step(), Ok(Step::Take { set: 1, compared: 3 }));
/// // Set 0 now covers two new elements for 3: 3/2 each; set 2 nothing new.
/// assert_eq!(s.step(), Ok(Step::Take { set: 0, compared: 2 }));
/// assert_eq!(s.step(), Ok(Step::Done));
/// assert_eq!(s.chosen(), &[1, 0]);
/// assert_eq!(s.check_valid(), Ok(None));
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct State<'a> {
    /// The instance being covered.
    instance: &'a Instance,
    /// The chosen sets, in the order they were taken.
    chosen: Vec<usize>,
    /// Each element's price, `None` while it has none.
    price: Vec<Option<Fraction>>,
    /// Whether each element is covered by a chosen set.
    covered: Vec<bool>,
    /// How many elements are not yet covered.
    uncovered: usize,
    /// Whether each set is chosen.
    taken: Vec<bool>,
    /// For each set, how many of its elements are not yet covered.
    fresh: Vec<usize>,
}

impl<'a> State<'a> {
    /// The first state, nothing chosen and no price. Or, if some element lies in no set, the
    /// lowest such element.
    ///
    /// Cost: one pass over the elements.
    ///
    /// Lean: `SetCover.start`, `SetCover.start_valid`, `SetCover.reportsUncovered`.
    ///
    /// # Errors
    ///
    /// [`ApproxError::Uncovered`] with the lowest element that lies in no set.
    pub fn start(instance: &'a Instance) -> Result<State<'a>, ApproxError> {
        if let Some(element) = instance.containing.iter().position(Vec::is_empty) {
            return Err(ApproxError::Uncovered { element });
        }
        Ok(State {
            instance,
            chosen: Vec::new(),
            price: vec![None; instance.n],
            covered: vec![false; instance.n],
            uncovered: instance.n,
            taken: vec![false; instance.m()],
            fresh: instance.sets.iter().map(Vec::len).collect(),
        })
    }

    /// One step of the method: [`Step::Done`] if every element is covered; otherwise it compares
    /// every set not yet chosen and takes the one with the lowest cost per newly covered element,
    /// a tie going to the lowest index, and each element it newly covers gets that cost as its
    /// price. [`Step::Done`] also if no set covers anything new, which [`State::start`] rules out.
    ///
    /// Cost: one comparison per set not yet chosen, each a division of its cost by its count of
    /// elements not yet covered; then, for each newly covered element, one decrement per set it
    /// lies in. No allocation.
    ///
    /// Lean: `SetCover.step`, `SetCover.step_keeps`, `SetCover.pick_lowest`,
    /// `SetCover.oneStepPerSet`, `SetCover.comparesRemaining`.
    ///
    /// # Errors
    ///
    /// [`ApproxError::TooLarge`] if a cost per newly covered element does not fit a
    /// [`Fraction`]; the state is then unchanged.
    pub fn step(&mut self) -> Result<Step, ApproxError> {
        if self.uncovered == 0 {
            return Ok(Step::Done);
        }
        let mut best: Option<(usize, Fraction)> = None;
        let mut compared = 0;
        for j in 0..self.instance.m() {
            if self.taken[j] {
                continue;
            }
            compared += 1;
            if self.fresh[j] == 0 {
                continue;
            }
            let ratio = per_element(self.instance.costs[j], self.fresh[j])?;
            if best.is_none_or(|(_, least)| ratio < least) {
                best = Some((j, ratio));
            }
        }
        let Some((set, ratio)) = best else {
            return Ok(Step::Done);
        };
        self.taken[set] = true;
        self.chosen.push(set);
        for &e in &self.instance.sets[set] {
            if !self.covered[e] {
                self.covered[e] = true;
                self.uncovered -= 1;
                self.price[e] = Some(ratio);
                for &k in &self.instance.containing[e] {
                    self.fresh[k] -= 1;
                }
            }
        }
        Ok(Step::Take { set, compared })
    }

    /// The instance being covered.
    #[must_use]
    pub fn instance(&self) -> &'a Instance {
        self.instance
    }

    /// The chosen sets, in the order they were taken.
    #[must_use]
    pub fn chosen(&self) -> &[usize] {
        &self.chosen
    }

    /// Each element's price, `None` while it has none.
    #[must_use]
    pub fn prices(&self) -> &[Option<Fraction>] {
        &self.price
    }

    /// Box invariant 1: every covered element has a price, its set's cost per newly covered
    /// element when the set was taken; the prices sum to the chosen sets' cost. A priced element
    /// is one a chosen set covered, and its price is the cost per newly covered element of the
    /// first chosen set it lies in, when that set was taken. Computed from the chosen sets, not
    /// from the kept counts.
    ///
    /// Lean: `PricesSumToCost`.
    ///
    /// # Errors
    ///
    /// [`ApproxError::TooLarge`] if a sum or a cost per newly covered element does not fit a
    /// [`Fraction`].
    pub fn is_prices_sum_to_cost(&self) -> Result<bool, ApproxError> {
        let covered = self.covered_by(&self.chosen);
        if (0..self.instance.n).any(|e| covered[e] && self.price[e].is_none()) {
            return Ok(false);
        }
        for (e, price) in self.price.iter().enumerate() {
            let Some(p) = price else { continue };
            let Some(k) = self
                .chosen
                .iter()
                .position(|&j| self.instance.sets[j].binary_search(&e).is_ok())
            else {
                return Ok(false);
            };
            let before = self.covered_by(&self.chosen[..k]);
            let set = self.chosen[k];
            let new = self.instance.sets[set]
                .iter()
                .filter(|&&x| !before[x])
                .count();
            if *p != per_element(self.instance.costs[set], new)? {
                return Ok(false);
            }
        }
        let mut prices = Fraction::ZERO;
        for p in self.price.iter().flatten() {
            prices = add(prices, *p)?;
        }
        let mut cost = Fraction::ZERO;
        for &j in &self.chosen {
            cost = add(cost, self.instance.costs[j])?;
        }
        Ok(prices == cost)
    }

    /// Box invariant 2: each chosen set was the most cost-effective when it was taken: it covered
    /// some element not covered before it, and no set that would have covered one had a lower cost
    /// per newly covered element. Computed from the chosen sets, position by position.
    ///
    /// Lean: `MostCostEffective`.
    ///
    /// # Errors
    ///
    /// [`ApproxError::TooLarge`] if a cost per newly covered element does not fit a
    /// [`Fraction`].
    pub fn is_most_cost_effective(&self) -> Result<bool, ApproxError> {
        for k in 0..self.chosen.len() {
            let before = self.covered_by(&self.chosen[..k]);
            let fresh = |j: usize| {
                self.instance.sets[j]
                    .iter()
                    .filter(|&&e| !before[e])
                    .count()
            };
            let set = self.chosen[k];
            if fresh(set) == 0 {
                return Ok(false);
            }
            let ratio = per_element(self.instance.costs[set], fresh(set))?;
            for j in 0..self.instance.m() {
                let new = fresh(j);
                if new > 0 && per_element(self.instance.costs[j], new)? < ratio {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// The Lean `Valid`: [`State::is_prices_sum_to_cost`] and
    /// [`State::is_most_cost_effective`].
    ///
    /// # Errors
    ///
    /// As [`State::check_valid`].
    pub fn is_valid(&self) -> Result<bool, ApproxError> {
        Ok(self.check_valid()?.is_none())
    }

    /// The first piece the state breaks, by its label, or `None`: `"invariant 1
    /// (prices_sum_to_cost)"` or `"invariant 2 (most_cost_effective)"`. The label sits inside the
    /// arithmetic's `Result`, as the simplex state's does.
    ///
    /// Cost: each invariant reads every set at most once per chosen set or priced element.
    ///
    /// # Errors
    ///
    /// [`ApproxError::TooLarge`] if a sum or a cost per newly covered element does not fit a
    /// [`Fraction`].
    pub fn check_valid(&self) -> Result<Option<&'static str>, ApproxError> {
        Ok(if !self.is_prices_sum_to_cost()? {
            Some(LABELS[0])
        } else if !self.is_most_cost_effective()? {
            Some(LABELS[1])
        } else {
            None
        })
    }

    /// Whether each element lies in one of the sets `sets`.
    fn covered_by(&self, sets: &[usize]) -> Vec<bool> {
        let mut covered = vec![false; self.instance.n];
        for &j in sets {
            for &e in &self.instance.sets[j] {
                covered[e] = true;
            }
        }
        covered
    }

    /// A state from its parts, unchecked: the chosen sets in order and each element's price; what
    /// the state keeps beside them is computed from the chosen sets. For tests that judge states
    /// no run reaches. Only in test builds and under the `unchecked` feature.
    ///
    /// # Panics
    ///
    /// If a chosen set is not a set of the instance, or there is not one price per element.
    #[cfg(any(test, feature = "unchecked"))]
    #[doc(hidden)]
    #[must_use]
    pub fn from_parts(
        instance: &'a Instance,
        chosen: Vec<usize>,
        price: Vec<Option<Fraction>>,
    ) -> State<'a> {
        assert!(
            chosen.iter().all(|&j| j < instance.m()),
            "a chosen set out of range"
        );
        assert_eq!(price.len(), instance.n, "one price per element");
        let mut state = State {
            instance,
            chosen: Vec::new(),
            price,
            covered: vec![false; instance.n],
            uncovered: instance.n,
            taken: vec![false; instance.m()],
            fresh: instance.sets.iter().map(Vec::len).collect(),
        };
        let covered = state.covered_by(&chosen);
        for &j in &chosen {
            state.taken[j] = true;
        }
        for (j, set) in instance.sets.iter().enumerate() {
            state.fresh[j] = set.iter().filter(|&&e| !covered[e]).count();
        }
        state.uncovered = covered.iter().filter(|&&c| !c).count();
        state.covered = covered;
        state.chosen = chosen;
        state
    }
}

/// Greedy set cover: the chosen sets, in the order they were taken, each element's price, and
/// the cover's cost. With non-negative costs the cover costs at most `H(d)` times an optimal
/// cover, and the prices, which sum to its cost, divided by `H(d)` are dual feasible.
///
/// With no negative cost the sets come from a lazy priority queue keyed by cost per newly
/// covered element, ties to the lower index: the set on top has its key recomputed, and is taken
/// when that key still goes before the next one, otherwise pushed back. Its answer is that of
/// [`greedy_set_cover_with_comparisons`], the plain loop, which runs instead when a cost is
/// negative. The queue computes fewer costs per newly covered element, so it can answer where the
/// plain loop meets one too large for a [`Fraction`].
///
/// Cost: a heap of the sets, one key recomputed per pop, `O(log m)` per push and pop; one
/// decrement per newly covered element and set it lies in.
///
/// Lean: `Ops.solve`, `SetCover.coversWithinRatio`, `SetCover.pricesBoundOpt` and
/// `SetCover.contract` are about the plain loop; the queue is tested to take the same sets, in
/// the same order and at the same prices
/// (`the_lazy_queue_takes_the_plain_loops_sets_and_prices`). `SetCover.ratio_mono`: a set's key
/// never falls.
///
/// # Errors
///
/// [`ApproxError::Uncovered`] if an element lies in no set; [`ApproxError::TooLarge`] if a
/// number the method computes does not fit a [`Fraction`].
///
/// # Examples
///
/// ```
/// use algodesign::approx::{greedy_set_cover, Instance};
/// use algodesign::lp::Fraction;
///
/// // Elements 0 to 6; the third step ties at 5 per element between set 0 and set 4.
/// let sets = [vec![3, 6], vec![0, 1, 5], vec![0, 4, 5], vec![1, 2], vec![4, 5, 6]];
/// let costs = [10, 11, 4, 8, 5].map(Fraction::from).to_vec();
/// let cover = greedy_set_cover(&Instance::new(7, &sets, costs).unwrap()).unwrap();
/// assert_eq!(cover.chosen, vec![2, 3, 0]);
/// assert_eq!(cover.cost, Fraction::from(22));
/// assert_eq!(cover.prices[0], Fraction::new(4, 3).unwrap());
/// ```
pub fn greedy_set_cover(instance: &Instance) -> Result<Cover, ApproxError> {
    if instance.costs.iter().any(|&c| c < Fraction::ZERO) {
        return greedy_set_cover_with_comparisons(instance).map(|(cover, _)| cover);
    }
    if let Some(element) = instance.containing.iter().position(Vec::is_empty) {
        return Err(ApproxError::Uncovered { element });
    }
    let n = instance.n;
    // `fresh[j]`: how many of set `j`'s elements are not yet covered.
    let mut fresh: Vec<usize> = instance.sets.iter().map(Vec::len).collect();
    let mut queue = BinaryHeap::with_capacity(instance.m());
    for (j, &count) in fresh.iter().enumerate() {
        if count > 0 {
            queue.push(Reverse((per_element(instance.costs[j], count)?, j)));
        }
    }
    let mut covered = vec![false; n];
    let mut uncovered = n;
    let mut prices = vec![Fraction::ZERO; n];
    let mut chosen = Vec::new();
    while uncovered > 0 {
        let Some(Reverse((key, j))) = queue.pop() else {
            break;
        };
        if fresh[j] == 0 {
            continue;
        }
        let now = per_element(instance.costs[j], fresh[j])?;
        // No key falls, so every key in the queue is at most its set's key now: the set goes
        // first among all of them when its key now still goes before the next one.
        if now != key && queue.peek().is_some_and(|Reverse(next)| *next < (now, j)) {
            queue.push(Reverse((now, j)));
            continue;
        }
        chosen.push(j);
        for &e in &instance.sets[j] {
            if !covered[e] {
                covered[e] = true;
                uncovered -= 1;
                prices[e] = now;
                for &k in &instance.containing[e] {
                    fresh[k] -= 1;
                }
            }
        }
    }
    let mut cost = Fraction::ZERO;
    for &j in &chosen {
        cost = add(cost, instance.costs[j])?;
    }
    Ok(Cover {
        chosen,
        prices,
        cost,
    })
}

/// [`greedy_set_cover`]'s answer by the plain loop, [`State::start`] and then [`State::step`]
/// until every element is covered, with how many sets the steps compared in all.
///
/// Lean: `Ops.solve`, `SetCover.comparesRemaining`.
///
/// # Errors
///
/// As [`greedy_set_cover`]. Where both answer, both take the same sets at the same prices; but
/// the plain loop computes every set's cost per newly covered element at every step, the queue
/// only the keys it pops, so the plain loop may refuse as too large an instance the queue
/// answers.
///
/// # Examples
///
/// ```
/// use algodesign::approx::{greedy_set_cover_with_comparisons, Instance};
/// use algodesign::lp::Fraction;
///
/// // Three sets, two taken: the first step compares 3, the second 2.
/// let costs = [3, 1, 1].map(Fraction::from).to_vec();
/// let instance = Instance::new(4, &[vec![0, 1, 2], vec![2, 3], vec![3]], costs).unwrap();
/// let (cover, compared) = greedy_set_cover_with_comparisons(&instance).unwrap();
/// assert_eq!((cover.chosen, compared), (vec![1, 0], 5));
/// ```
pub fn greedy_set_cover_with_comparisons(
    instance: &Instance,
) -> Result<(Cover, usize), ApproxError> {
    let mut state = State::start(instance)?;
    let mut compared = 0;
    while let Step::Take { compared: c, .. } = state.step()? {
        compared += c;
    }
    let mut cost = Fraction::ZERO;
    for &j in &state.chosen {
        cost = add(cost, instance.costs[j])?;
    }
    let prices = state
        .price
        .iter()
        .map(|p| p.unwrap_or(Fraction::ZERO))
        .collect();
    let cover = Cover {
        chosen: state.chosen,
        prices,
        cost,
    };
    Ok((cover, compared))
}

/// `cost / count`, the cost per newly covered element, or [`ApproxError::TooLarge`].
fn per_element(cost: Fraction, count: usize) -> Result<Fraction, ApproxError> {
    let count = i64::try_from(count).map_err(|_| ApproxError::TooLarge)?;
    cost.checked_div(Fraction::from(count))
        .ok_or(ApproxError::TooLarge)
}

/// `a + b`, or [`ApproxError::TooLarge`].
fn add(a: Fraction, b: Fraction) -> Result<Fraction, ApproxError> {
    a.checked_add(b).ok_or(ApproxError::TooLarge)
}

#[cfg(test)]
#[path = "unit_tests/set_cover.rs"]
mod tests;
