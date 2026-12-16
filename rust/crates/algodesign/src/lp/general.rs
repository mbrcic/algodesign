// SPDX-License-Identifier: Apache-2.0
//! The generalized simplex method: any problem in standard form, solved on one tableau, the pivot
//! rule picked from the tableau's signs.
//!
//! A problem in standard form (maximize `cᵀx` subject to `A x ≤ b` and `x ≥ 0`, the right-hand
//! sides of any sign) gets one slack variable per constraint, so the slacks always make a first
//! basis; the tableau is the one of [`simplex`](mod@super::simplex), the objective row first. Its
//! solution may break constraints (a negative right-hand side) and its prices may break the dual
//! constraints (a negative entry in the objective row). Before each pivot the loop reads those
//! signs and picks one of four steps; once case 4 has started its criss-cross pivots, they go on
//! until no right-hand side is negative, whatever the objective row's signs:
//!
//! 1. no right-hand side and no objective-row entry negative: the solution is optimal, stop;
//! 2. only some objective-row entry negative: one primal pivot by Bland's rule, the box
//!    simplex's own rule: the lowest-index variable with a negative entry enters, the least
//!    ratio picks the leaving row, a tie going to the lowest-index basic variable;
//! 3. only some right-hand side negative: one dual pivot: the lowest-index basic variable with
//!    a negative value leaves; in its row, among the negative entries, the column with the least
//!    ratio of objective-row entry to the entry's absolute value enters, a tie going to the
//!    lowest index;
//! 4. both: criss-cross pivots on the feasibility problem alone, as if the objective were 0,
//!    until no right-hand side is negative; the objective row is carried along and never
//!    consulted. The lowest-index basic variable with a negative value leaves, and the
//!    lowest-index variable with a negative entry in its row enters. No ratio test. Then primal
//!    pivots take over.
//!
//! "Index" is always the variable's number, decision variables `0..n` before slacks `n..n + m`,
//! never a row's position. Every pivot is the same Gauss–Jordan elimination; only the check and
//! the choice of the pivot differ.
//!
//! The run ends on every problem. A primal pivot keeps every right-hand side non-negative and a
//! dual pivot keeps every objective-row entry non-negative, so a run that starts in case 2 or 3
//! stays there until it stops; within case 2 Bland's rule never repeats a basis, and within case
//! 3 the dual rule is Bland's rule on the dual, which never repeats one either. A run that starts
//! in case 4 makes criss-cross pivots until no right-hand side is negative, and primal pivots
//! after them. Its criss-cross pivots are the least-index criss-cross method run
//! on the problem with the objective 0 (Fukuda and Terlaky, "Criss-cross methods: a fresh view on
//! pivot algorithms", *Mathematical Programming* 79 (1997), pp. 377–378), which ends (Theorem 8,
//! pp. 382–383): at a feasible tableau, or at a row that proves the problem infeasible.
//!
//! Each end carries a certificate anyone can check without solving:
//!
//! - **Optimal**: the solution, its dual prices (the objective row under the slack columns) and
//!   the value; the prices pass [`check`](super::check).
//! - **Unbounded**: a feasible solution and a ray, from a column with a negative objective-row
//!   entry and no positive entry below it; they pass [`check_ray`](super::check_ray).
//! - **Infeasible**: Farkas weights, from a row with a negative right-hand side and no negative
//!   entry: its entries under the slack columns, which pass [`check_farkas`](super::check_farkas).
//!
//! The numbers are exact. The tableau is kept as the box simplex keeps its own, integers over one
//! common denominator, the problem's rows scaled to integer data before the start and read back
//! in the problem's own rows, and every pivot is its exact integer pivot; a pivot entry that is negative,
//! as the dual and criss-cross pivots take, is handled by negating the pivot row first, which
//! changes no result and keeps the denominator positive. Every number of an answer is a reduced
//! [`Fraction`]. When an integer entry or the denominator outgrows 128 bits, or an entry read back
//! would, the run ends with [`LpError::TooLarge`]. The run's [`Trace`] says which rule made each pivot.
//!
//! **Against the Python, and how fast.** The Python reuses the box simplex's `State` for the
//! tableau and its primal step, on fractions; this module keeps its own tableau, flat, as
//! integers, pivoting in place.
//!
//! No Lean counterpart: the contract of the box simplex, `AlgoDesign.LP.Simplex.Contract`, covers
//! [`simplex`](super::simplex()) alone.

use super::duality::Problem;
use super::fraction::Fraction;
use super::tableau::{self, Ratio, Scale};
use super::LpError;

/// The answer of the generalized simplex method, each with its certificate.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Outcome {
    /// An optimal solution and its dual prices, which pass [`check`](super::check).
    Optimal {
        /// The solution, one value per decision variable.
        x: Vec<Fraction>,
        /// The dual prices, one per constraint: the final objective row under the slack columns.
        y: Vec<Fraction>,
        /// The objective value `cᵀx`, the final objective row's right-hand side.
        value: Fraction,
        /// The basic variable of each constraint row of the final tableau.
        basis: Vec<usize>,
    },
    /// A feasible solution and a ray from it, which pass [`check_ray`](super::check_ray): every
    /// point `x + t · ray` with `t ≥ 0` is feasible, and the objective value grows by `cᵀray > 0`
    /// per unit of `t`.
    Unbounded {
        /// A feasible solution, one value per decision variable.
        x: Vec<Fraction>,
        /// The direction, one value per decision variable.
        ray: Vec<Fraction>,
    },
    /// No solution is feasible: Farkas weights, one per constraint, which pass
    /// [`check_farkas`](super::check_farkas).
    Infeasible {
        /// The weights: no weight negative, `Aᵀ y ≥ 0` and `bᵀy < 0`.
        y: Vec<Fraction>,
    },
}

/// The rule that made one pivot.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Rule {
    /// A primal pivot, Bland's rule: every right-hand side was non-negative.
    Primal,
    /// A dual pivot: every objective-row entry was non-negative.
    Dual,
    /// A criss-cross pivot on the feasibility problem, by the lowest index: some right-hand side
    /// was negative, and the objective row was not consulted.
    CrissCross,
}

/// Which rule made each pivot of a run, in order.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct Trace {
    /// The rule of each pivot.
    rules: Vec<Rule>,
}

impl Trace {
    /// The rule of each pivot, in order.
    #[must_use]
    pub fn rules(&self) -> &[Rule] {
        &self.rules
    }

    /// The number of pivots `rule` made.
    #[must_use]
    pub fn count(&self, rule: Rule) -> usize {
        self.rules.iter().filter(|&&r| r == rule).count()
    }

    /// The number of pivots.
    #[must_use]
    pub fn pivots(&self) -> usize {
        self.rules.len()
    }
}

/// The tableau of [`simplex`](mod@super::simplex): `m + 1` rows of `n + m + 1` numbers, the
/// objective row first, then constraint `i` as row `i + 1`; column `j < n` is decision variable
/// `j`, column `n + i` the slack of constraint `i`, the last column the right-hand side. Kept as
/// integers over one common denominator, as the box simplex keeps its tableau.
struct Tableau {
    /// The number of decision variables.
    n: usize,
    /// The number of constraints.
    m: usize,
    /// The tableau, row by row, integers over `den`.
    cells: Vec<i128>,
    /// The common denominator, positive.
    den: i128,
    /// The factors the problem's rows were scaled by before the start, which reading an entry
    /// undoes.
    scale: Scale,
    /// The basic variable of each constraint row, constraint row `i` being tableau row `i + 1`.
    basis: Vec<usize>,
}

impl Tableau {
    /// The first tableau, every slack basic, whatever the signs of the right-hand sides.
    ///
    /// # Errors
    ///
    /// [`LpError::TooLarge`] if its integers do not fit 128 bits.
    fn start(p: &Problem) -> Result<Tableau, LpError> {
        let (m, n) = (p.m(), p.n());
        let (cells, scale) = tableau::start(p)?;
        Ok(Tableau {
            n,
            m,
            cells,
            den: 1,
            scale,
            basis: (n..n + m).collect(),
        })
    }

    /// The number of variables, decision and slack.
    fn width(&self) -> usize {
        self.n + self.m
    }

    /// The integer of entry `(r, k)`; the entry is that over the common denominator.
    fn at(&self, r: usize, k: usize) -> i128 {
        self.cells[r * (self.width() + 1) + k]
    }

    /// Entry `(r, k)` as a reduced fraction, in the problem's own rows.
    fn value(&self, r: usize, k: usize) -> Fraction {
        self.scale.read(self.at(r, k), self.den, &self.basis, r, k)
    }

    /// The integer of the right-hand side of constraint row `i`, tableau row `i + 1`.
    fn rhs(&self, i: usize) -> i128 {
        self.at(i + 1, self.width())
    }

    /// The constraint row whose basic variable is the lowest-index one with a negative value.
    fn lowest_negative_row(&self) -> Option<usize> {
        (0..self.m)
            .filter(|&i| self.rhs(i) < 0)
            .min_by_key(|&i| self.basis[i])
    }

    /// The lowest-index variable with a negative objective-row entry. A basic variable's entry is
    /// 0, so it is nonbasic.
    fn lowest_negative_column(&self) -> Option<usize> {
        (0..self.width()).find(|&k| self.at(0, k) < 0)
    }

    /// The lowest-index variable with a negative entry in constraint row `i`.
    fn lowest_negative_in_row(&self, i: usize) -> Option<usize> {
        (0..self.width()).find(|&k| self.at(i + 1, k) < 0)
    }

    /// The minimum-ratio test for entering variable `e`: among the rows whose entry in column `e`
    /// is positive, one of least ratio, right-hand side to entry, a tie going to the lowest-index
    /// basic variable. The denominator is common, so a ratio of entries is that of their integers.
    fn primal_leaving(&self, e: usize) -> Option<usize> {
        let mut best: Option<(usize, Ratio)> = None;
        for i in 0..self.m {
            let entry = self.at(i + 1, e);
            if entry > 0 {
                let ratio = Ratio::new(self.rhs(i), entry);
                let better = best.is_none_or(|(b, least)| {
                    ratio < least || (ratio == least && self.basis[i] < self.basis[b])
                });
                if better {
                    best = Some((i, ratio));
                }
            }
        }
        best.map(|(i, _)| i)
    }

    /// The dual ratio test in constraint row `i`: among the negative entries, the column of least
    /// ratio, objective-row entry to the entry's absolute value, a tie going to the lowest index.
    fn dual_entering(&self, i: usize) -> Option<usize> {
        let mut best: Option<(usize, Ratio)> = None;
        for k in 0..self.width() {
            let entry = self.at(i + 1, k);
            if entry < 0 {
                // An entry is never i128::MIN, so it negates.
                let ratio = Ratio::new(self.at(0, k), -entry);
                if best.is_none_or(|(_, least)| ratio < least) {
                    best = Some((k, ratio));
                }
            }
        }
        best.map(|(k, _)| k)
    }

    /// Variable `e` enters in place of the basic variable of constraint row `i`: that row divided
    /// by its entry in column `e`, then from every other row, the objective row included, that
    /// row's entry in column `e` times the new row subtracted; on the integers, the box simplex's
    /// exact pivot, a negative pivot entry included.
    fn pivot(&mut self, i: usize, e: usize) -> Result<(), LpError> {
        let stride = self.width() + 1;
        tableau::pivot(&mut self.cells, &mut self.den, stride, i + 1, e)?;
        self.basis[i] = e;
        self.scale.check(&self.cells, self.den, stride, &self.basis)
    }

    /// The current solution: each basic decision variable takes its row's right-hand side, every
    /// other decision variable is 0.
    fn point(&self) -> Vec<Fraction> {
        let mut x = vec![Fraction::ZERO; self.n];
        for (i, &v) in self.basis.iter().enumerate() {
            if v < self.n {
                x[v] = self.value(i + 1, self.width());
            }
        }
        x
    }

    /// The ray when variable `e` grows by one: each basic decision variable changes by minus its
    /// row's entry in column `e`.
    fn ray(&self, e: usize) -> Vec<Fraction> {
        let mut d = vec![Fraction::ZERO; self.n];
        for (i, &v) in self.basis.iter().enumerate() {
            if v < self.n {
                d[v] = neg(self.value(i + 1, e));
            }
        }
        if e < self.n {
            d[e] = Fraction::from(1);
        }
        d
    }

    /// Row `r`'s entries under the slack columns: the weights of the starting constraint rows
    /// that add up to row `r`. For the objective row, the dual prices.
    fn slack_entries(&self, r: usize) -> Vec<Fraction> {
        (0..self.m).map(|i| self.value(r, self.n + i)).collect()
    }

    /// The optimal answer at this tableau.
    fn optimal(&self) -> Outcome {
        Outcome::Optimal {
            x: self.point(),
            y: self.slack_entries(0),
            value: self.value(0, self.width()),
            basis: self.basis.clone(),
        }
    }

    /// The infeasible answer from constraint row `i`, which has a negative right-hand side and no
    /// negative entry.
    fn infeasible(&self, i: usize) -> Outcome {
        Outcome::Infeasible {
            y: self.slack_entries(i + 1),
        }
    }
}

/// Solves any problem in standard form by the generalized simplex method, the pivot rule picked
/// from the tableau's signs: an optimal solution with its dual prices, a feasible
/// solution with a ray along which the objective value grows without limit, or Farkas weights
/// that prove no solution feasible. The run ends on every problem.
///
/// Cost: one tableau update of `(m + 1)(n + m + 1)` entries per pivot, and one scan of the
/// right-hand sides and the objective row before it.
///
/// # Errors
///
/// [`LpError::TooLarge`] if an entry of the integer tableau or its common denominator outgrows
/// 128 bits: the problem is then one for a floating-point solver.
///
/// # Examples
///
/// ```
/// use algodesign::lp::general::{solve, Outcome};
/// use algodesign::lp::{check, check_farkas, Certificate, Fraction, Problem, Verdict};
///
/// // The roastery with a wholesaler's order of at least 3.5 batches of a, written -a ≤ -7/2.
/// let f = |v: &[i64]| v.iter().map(|&k| Fraction::from(k)).collect::<Vec<_>>();
/// let half = |k: i128| Fraction::new(k, 2).unwrap();
/// let rows = [f(&[2, 1]), f(&[3, 4]), f(&[-1, 0])];
/// let p = Problem::new(&rows, vec![half(16), half(34), half(-7)], f(&[7, 6])).unwrap();
/// let Ok(Outcome::Optimal { x, y, value, .. }) = solve(&p) else { panic!() };
/// assert_eq!((&x, &y, value), (&vec![half(7), half(2)], &f(&[6, 0, 5]), half(61)));
/// assert_eq!(check(&Certificate::new(&p, x, y).unwrap()), Ok(Verdict::Pass));
///
/// // An order of at least 6 batches in all, -a - b ≤ -6, is more than the beans allow.
/// let rows = [f(&[2, 1]), f(&[3, 4]), f(&[-1, -1])];
/// let q = Problem::new(&rows, f(&[8, 17, -6]), f(&[7, 6])).unwrap();
/// let Ok(Outcome::Infeasible { y }) = solve(&q) else { panic!() };
/// assert_eq!(check_farkas(&q, &y), Ok(true));
/// ```
pub fn solve(problem: &Problem) -> Result<Outcome, LpError> {
    solve_with_trace(problem).map(|(outcome, _)| outcome)
}

/// [`solve`], also returning which rule made each pivot.
///
/// # Errors
///
/// As [`solve`].
///
/// # Examples
///
/// ```
/// use algodesign::lp::general::{solve_with_trace, Outcome, Rule};
/// use algodesign::lp::{Fraction, Problem};
///
/// // The roastery with an order of at least 2 batches of a, -a ≤ -2: the origin breaks the
/// // order, and the objective row still has negative entries. A criss-cross pivot lets a in for
/// // the order's slack, then two primal pivots reach the optimum.
/// let f = |v: &[i64]| v.iter().map(|&k| Fraction::from(k)).collect::<Vec<_>>();
/// let rows = [f(&[2, 1]), f(&[3, 4]), f(&[-1, 0])];
/// let p = Problem::new(&rows, f(&[8, 17, -2]), f(&[7, 6])).unwrap();
/// let (outcome, trace) = solve_with_trace(&p).unwrap();
/// let Outcome::Optimal { x, value, .. } = outcome else { panic!() };
/// assert_eq!((x, value), (f(&[3, 2]), Fraction::from(33)));
/// assert_eq!(trace.rules(), [Rule::CrissCross, Rule::Primal, Rule::Primal]);
/// ```
pub fn solve_with_trace(problem: &Problem) -> Result<(Outcome, Trace), LpError> {
    let mut run = Run::start(problem)?;
    loop {
        if let Some(outcome) = run.step()? {
            return Ok((outcome, run.trace));
        }
    }
}

/// A run of the method: the tableau, whether it has started criss-cross pivots, and the rules so
/// far.
struct Run {
    /// The current tableau.
    t: Tableau,
    /// Whether the criss-cross pivots have started; they go on until no right-hand side is
    /// negative.
    crossing: bool,
    /// The rule of each pivot so far.
    trace: Trace,
}

impl Run {
    /// The run at the first tableau, before any pivot.
    fn start(problem: &Problem) -> Result<Run, LpError> {
        Ok(Run {
            t: Tableau::start(problem)?,
            crossing: false,
            trace: Trace::default(),
        })
    }

    /// One step: the answer if the tableau gives one, or one pivot by the rule the tableau's signs
    /// pick, recorded in the trace.
    fn step(&mut self) -> Result<Option<Outcome>, LpError> {
        let t = &mut self.t;
        let (i, e, rule) = match (t.lowest_negative_row(), t.lowest_negative_column()) {
            // Criss-cross on the feasibility problem, until no right-hand side is negative.
            (Some(i), e) if self.crossing || e.is_some() => {
                self.crossing = true;
                let Some(k) = t.lowest_negative_in_row(i) else {
                    return Ok(Some(t.infeasible(i)));
                };
                (i, k, Rule::CrissCross)
            }
            (None, None) => return Ok(Some(t.optimal())),
            (None, Some(e)) => {
                let Some(i) = t.primal_leaving(e) else {
                    let (x, ray) = (t.point(), t.ray(e));
                    return Ok(Some(Outcome::Unbounded { x, ray }));
                };
                (i, e, Rule::Primal)
            }
            // No objective-row entry is negative.
            (Some(i), _) => {
                let Some(e) = t.dual_entering(i) else {
                    return Ok(Some(t.infeasible(i)));
                };
                (i, e, Rule::Dual)
            }
        };
        t.pivot(i, e)?;
        self.trace.rules.push(rule);
        Ok(None)
    }
}

/// `-v`. A numerator is never `i128::MIN`, so every fraction negates.
fn neg(v: Fraction) -> Fraction {
    Fraction::ZERO
        .checked_sub(v)
        .expect("a numerator is never i128::MIN, so it negates")
}

#[cfg(test)]
#[path = "unit_tests/general.rs"]
mod tests;
