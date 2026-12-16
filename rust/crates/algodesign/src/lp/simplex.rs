// SPDX-License-Identifier: Apache-2.0
//! The simplex method on the tableau, with Bland's rule at every pivot.
//!
//! A problem in standard form (maximize `cᵀx` subject to `A x ≤ b` and `x ≥ 0`) gets one slack
//! variable per constraint, numbered after the decision variables: with `n` decision variables
//! and `m` constraints the variables are `0, …, n + m - 1`. The tableau has the objective row
//! `z - cᵀx = 0` on top and one row per constraint under it, one column per variable and the
//! right-hand side last; each constraint row names its basic variable. The method starts at the
//! origin, every slack basic, and pivots one step at a time:
//!
//! - the entering variable is the one of lowest index with a negative entry in the objective row;
//! - a row limits it when its entry in the entering column is positive, by the ratio of its
//!   right-hand side to that entry; the leaving variable is the basic variable of a row with the
//!   least ratio, a tie going to the lowest variable index, not to the first row;
//! - the pivot is row operations: divide the pivot row by the pivot entry, then from every other
//!   row, the objective row included, subtract the pivot row times that row's entry in the
//!   entering column.
//!
//! It stops when no entry of the objective row is negative, the solution optimal and its dual
//! prices the objective row's entries under the slack columns; or when no row limits the entering
//! variable, the problem unbounded along a ray. A negative right-hand side makes the origin
//! infeasible, and the method reports those rows instead of running a first phase. Bland's rule
//! never returns to an earlier basis, so the method stops on every problem (Matoušek and Gärtner,
//! *Understanding and Using Linear Programming*, Theorem 5.8.1, p. 73; Vanderbei, *Linear
//! Programming*, 5th ed., Theorem 3.3, p. 34, and (5.4) for the prices).
//!
//! The numbers are exact. The tableau is kept as integers over one common denominator
//! (fraction-free pivoting: Edmonds, "Systems of distinct representatives and linear algebra",
//! *Journal of Research of the National Bureau of Standards* 71B (1967); Bareiss, "Sylvester's
//! identity and multistep integer-preserving Gaussian elimination", *Mathematics of Computation*
//! 22 (1968)): a pivot keeps the pivot row, makes the pivot entry the new denominator, and divides
//! every other updated entry by the old one, a division that is always exact. Before the start
//! each row of the problem, the objective too, is multiplied by the least common denominator of
//! its own entries, so the tableau starts from integer data over the denominator 1, and every
//! number a state shows (an entry, the solution, the prices, the value, a ray) is read back as a
//! reduced [`Fraction`] in the problem's own rows. When an integer entry or the denominator
//! outgrows 128 bits, at the start or in a pivot, or an entry read back would, the run ends with
//! [`LpError::TooLarge`]; a product inside a pivot that outgrows 128 bits is computed in 256 bits
//! first, so only an entry that does not fit is refused.
//!
//! [`State`] is a state of the method: [`State::start`] and [`State::step`] run it one pivot at a
//! time, with one check per piece of the Lean `Valid` and `WellFormed` on every state.
//!
//! Lean counterpart: `AlgoDesign.LP.Simplex` (`Simplex.lean`, the start and the step in
//! `Simplex/Pivot.lean`), the contract `AlgoDesign.LP.Simplex.Contract` in `Simplex/Spec.lean`, met
//! by `AlgoDesign.LP.Simplex.contract`; termination is `Simplex.terminates`.

use super::duality::Problem;
use super::fraction::Fraction;
use super::tableau::{self, Ratio, Scale};
use super::LpError;

/// The method's answer.
///
/// Lean: `Simplex.Outcome`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Outcome {
    /// An optimal solution and its dual prices, which pass the duality certificate's check.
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
    /// A feasible solution and a ray from it: every point `x + t · ray` with `t ≥ 0` is feasible,
    /// and the objective value grows by `cᵀray > 0` per unit of `t`.
    Unbounded {
        /// The solution where the method stopped, one value per decision variable.
        x: Vec<Fraction>,
        /// The direction, one value per decision variable.
        ray: Vec<Fraction>,
    },
    /// The origin is infeasible: these constraints, counted from 0, have a negative right-hand
    /// side. Feasible solutions may still exist.
    InfeasibleOrigin {
        /// The constraints with a negative right-hand side, in order.
        rows: Vec<usize>,
    },
}

/// What one step of the method finds.
///
/// Lean: `Simplex.Step`; the Lean pivot also hands back the next state, which here is the state
/// itself, changed in place.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Step {
    /// No entry of the objective row is negative: the solution is optimal.
    Optimal,
    /// Variable `entering` would enter, and no row limits it: the problem is unbounded.
    Unbounded {
        /// The variable that would enter.
        entering: usize,
    },
    /// One pivot: `entering` became basic in place of `leaving`.
    Pivot {
        /// The variable that entered the basis.
        entering: usize,
        /// The variable that left it.
        leaving: usize,
    },
}

/// The labels [`State::check_valid`] gives, in the order of the Lean `Valid` and `WellFormed`.
const LABELS: [&str; 4] = [
    "invariant 1 (basic_feasible)",
    "invariant 2 (equivalent_to_problem)",
    "invariant 3 (value_never_decreases)",
    "not in the box (well_formed)",
];

/// A state of the method: the problem, the tableau, its basis, and the objective value before the
/// last pivot.
///
/// The tableau has `m + 1` rows of `n + m + 1` numbers: the objective row first, then constraint
/// `i` as row `i + 1`; column `j < n` is decision variable `j`, column `n + i` the slack of
/// constraint `i`, the last column the right-hand side, kept as integers over one common
/// denominator; [`State::row`] and the other readers give each entry as a reduced [`Fraction`].
/// A state comes from [`State::start`] and changes
/// only by [`State::step`]. Test builds and the `unchecked` feature also build states from their
/// parts, to judge states no run reaches: `cargo test --features unchecked`.
///
/// Lean: `Simplex.State`; the checks below are the pieces of its `Valid` and `WellFormed`.
///
/// # Examples
///
/// ```
/// use algodesign::lp::simplex::{State, Step};
/// use algodesign::lp::{Fraction, Problem};
///
/// // maximize 7a + 6b subject to 2a + b ≤ 8, 3a + 4b ≤ 17
/// let f = |v: &[i64]| v.iter().map(|&k| Fraction::from(k)).collect::<Vec<_>>();
/// let p = Problem::new(&[f(&[2, 1]), f(&[3, 4])], f(&[8, 17]), f(&[7, 6])).unwrap();
/// let mut s = State::start(&p).unwrap();
/// assert_eq!(s.step(), Ok(Step::Pivot { entering: 0, leaving: 2 }));
/// assert_eq!(s.step(), Ok(Step::Pivot { entering: 1, leaving: 3 }));
/// assert_eq!(s.step(), Ok(Step::Optimal));
/// assert_eq!(s.row(0), f(&[0, 0, 2, 1, 33]));
/// assert_eq!((s.point(), s.prices()), (f(&[3, 2]), f(&[2, 1])));
/// assert_eq!(s.check_valid(), Ok(None));
/// ```
#[derive(Debug, Clone)]
pub struct State<'a> {
    /// The problem being solved.
    problem: &'a Problem,
    /// The basic variable of each constraint row, constraint row `i` being tableau row `i + 1`.
    basis: Vec<usize>,
    /// The tableau, row by row, `(m + 1) · (n + m + 1)` integers over `den`.
    tableau: Vec<i128>,
    /// The common denominator of the tableau, positive.
    den: i128,
    /// The factors the problem's rows were scaled by before the start, which reading an entry
    /// undoes.
    scale: Scale,
    /// How the integers came about, which decides how a pivot divides.
    form: Form,
    /// The objective value before the last pivot; at the start, the start's own value.
    prev: Fraction,
}

/// How a state's integers came about.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Form {
    /// The start and every state a pivot reaches from it: `den` is `|det B|` of the basis in the
    /// problem scaled to integers, so each pivot's division is exact.
    Exact,
    /// A state built from its parts, over the least common denominator of its entries: a pivot
    /// runs on fractions, and the new entries go over their least common denominator.
    #[cfg_attr(not(any(test, feature = "unchecked")), allow(dead_code))]
    Rescaled,
    /// A start whose integers do not fit 128 bits: its entries are the problem's starting
    /// tableau, read from the problem (the integers are zeros, never read), and a step refuses.
    Unscaled,
}

impl PartialEq for State<'_> {
    /// Equal problems, bases, previous values and tableaux, the tableaux compared entry by entry
    /// as fractions, whatever their integers' common denominator.
    fn eq(&self, other: &State<'_>) -> bool {
        self.problem == other.problem
            && self.basis == other.basis
            && self.prev == other.prev
            && self.tableau.len() == other.tableau.len()
            && (0..self.tableau.len()).all(|k| self.cell(k) == other.cell(k))
    }
}

impl Eq for State<'_> {}

impl<'a> State<'a> {
    /// The first state, at the origin: the objective row `z - cᵀx = 0`, constraint `i` as row
    /// `i + 1` with its slack's column holding 1, every slack basic. Or, if some right-hand side
    /// is negative, the constraints that have one, counted from 0, in order: the origin violates
    /// each of them.
    ///
    /// The tableau is kept as integers over one common denominator: each row of the problem
    /// scaled by the least common denominator of its entries, over the denominator 1. When those
    /// integers do not fit 128 bits, the state still shows the starting tableau, and
    /// its first [`State::step`] returns [`LpError::TooLarge`].
    ///
    /// Cost: one pass over the right-hand sides, then the tableau written once.
    ///
    /// Lean: `Simplex.start`, `Problem.start`, `Problem.negativeRows`, `Simplex.start_valid`,
    /// `Simplex.reportsInfeasibleOrigin`.
    ///
    /// # Errors
    ///
    /// The constraints with a negative right-hand side, if there is one.
    pub fn start(problem: &'a Problem) -> Result<State<'a>, Vec<usize>> {
        let (m, n) = (problem.m(), problem.n());
        let negative: Vec<usize> = (0..m).filter(|&i| problem.b()[i].num() < 0).collect();
        if !negative.is_empty() {
            return Err(negative);
        }
        let (tableau, scale, form) = match tableau::start(problem) {
            Ok((tableau, scale)) => (tableau, scale, Form::Exact),
            Err(_) => (
                vec![0; (m + 1) * (n + m + 1)],
                Scale::none(),
                Form::Unscaled,
            ),
        };
        Ok(State {
            problem,
            basis: (n..n + m).collect(),
            tableau,
            den: 1,
            scale,
            form,
            prev: Fraction::ZERO,
        })
    }

    /// One step of the method: [`Step::Optimal`] if no entry of the objective row is negative;
    /// otherwise the variable of lowest index with a negative entry enters, and
    /// [`Step::Unbounded`] if no entry of its column is positive; otherwise one pivot, in place.
    /// The pivot row is a row of least ratio, right-hand side to entering-column entry, over the
    /// rows whose entry is positive; on a tie, the one whose basic variable has the lowest index.
    /// The pivot divides that row by its entry in the entering column, subtracts it, times their
    /// entry in that column, from every other row, the objective row included, and puts the
    /// entering variable in the basis in place of the leaving one. On the integers, the pivot row
    /// stays, its entry in the entering column becomes the common denominator, and every other
    /// entry `t` becomes `(t · p − f · q) / d`, with `p` the pivot entry, `f` the entry of `t`'s
    /// row in the entering column, `q` the entry of `t`'s column in the pivot row and `d` the old
    /// denominator: a division that is always exact.
    ///
    /// Cost: one scan of the objective row, one ratio per constraint, then one tableau update:
    /// at most two products and one exact division (a shift and a multiplication) per tableau
    /// entry. An entry whose row has 0 in the entering column, or whose column has 0 in the pivot
    /// row, is only rescaled by `p / d`, and left alone when `p = d`. No allocation.
    ///
    /// Lean: `Simplex.step`, `Simplex.step_keeps`, `Simplex.oneUpdatePerPivot`.
    ///
    /// # Errors
    ///
    /// [`LpError::TooLarge`] if a new tableau entry or the new denominator does not fit an `i128`,
    /// or an entry scaled back to the problem's rows does not, or the start's integers did not. The state may then be part-way through the pivot, and is to
    /// be dropped.
    ///
    /// # Panics
    ///
    /// On a state of the wrong shape, which only the test constructor can build.
    pub fn step(&mut self) -> Result<Step, LpError> {
        if self.form == Form::Unscaled {
            return Err(LpError::TooLarge);
        }
        let (m, w) = (self.problem.m(), self.width());
        let stride = w + 1;
        let Some(entering) = self.tableau[..w].iter().position(|&v| v < 0) else {
            return Ok(Step::Optimal);
        };
        // The ratio test, over the rows whose entry in the entering column is positive. All
        // entries share one denominator, so a ratio of entries is the ratio of their integers.
        let mut pivot: Option<(usize, Ratio)> = None;
        for i in 0..m {
            let row = &self.tableau[(i + 1) * stride..(i + 2) * stride];
            if row[entering] > 0 {
                let ratio = Ratio::new(row[w], row[entering]);
                let better = match pivot {
                    None => true,
                    Some((best, least)) => {
                        ratio < least || (ratio == least && self.basis[i] < self.basis[best])
                    }
                };
                if better {
                    pivot = Some((i, ratio));
                }
            }
        }
        let Some((i, _)) = pivot else {
            return Ok(Step::Unbounded { entering });
        };
        self.prev = self.value();
        if self.form == Form::Exact {
            tableau::pivot(&mut self.tableau, &mut self.den, stride, i + 1, entering)?;
        } else {
            self.pivot_on_fractions(i + 1, entering)?;
        }
        let leaving = std::mem::replace(&mut self.basis[i], entering);
        self.scale
            .check(&self.tableau, self.den, stride, &self.basis)?;
        Ok(Step::Pivot { entering, leaving })
    }

    /// The problem being solved.
    #[must_use]
    pub fn problem(&self) -> &'a Problem {
        self.problem
    }

    /// The basic variable of each constraint row: `basis()[i]` for tableau row `i + 1`.
    #[must_use]
    pub fn basis(&self) -> &[usize] {
        &self.basis
    }

    /// Row `r` of the tableau: the objective row for `r = 0`, constraint `r - 1` otherwise; one
    /// entry per variable, then the right-hand side, each a reduced fraction.
    ///
    /// # Panics
    ///
    /// If `r > m`.
    #[must_use]
    pub fn row(&self, r: usize) -> Vec<Fraction> {
        let m = self.problem.m();
        assert!(r <= m, "row {r} out of range 0..={m}");
        let stride = self.width() + 1;
        (r * stride..(r + 1) * stride)
            .map(|k| self.cell(k))
            .collect()
    }

    /// The objective value before the last pivot; at the start, the start's own value, 0.
    #[must_use]
    pub fn prev(&self) -> Fraction {
        self.prev
    }

    /// The objective value at the current solution: the objective row's right-hand side.
    ///
    /// Lean: `State.value`.
    #[must_use]
    pub fn value(&self) -> Fraction {
        self.entry(0, self.width())
    }

    /// The current solution: each basic decision variable takes its row's right-hand side, every
    /// other decision variable is 0.
    ///
    /// Lean: `State.point`.
    #[must_use]
    pub fn point(&self) -> Vec<Fraction> {
        let (n, w) = (self.problem.n(), self.width());
        let mut x = vec![Fraction::ZERO; n];
        // From the last row up, so a variable named twice takes its first row, as the Lean's.
        for (i, &v) in self.basis.iter().enumerate().rev() {
            if v < n {
                x[v] = self.entry(i + 1, w);
            }
        }
        x
    }

    /// The dual prices: the objective row's entries under the slack columns.
    ///
    /// Lean: `State.prices`.
    #[must_use]
    pub fn prices(&self) -> Vec<Fraction> {
        let (m, n) = (self.problem.m(), self.problem.n());
        (0..m).map(|i| self.entry(0, n + i)).collect()
    }

    /// The ray when variable `entering` would enter and no row limits it: `entering` grows by
    /// one, and each basic decision variable changes by minus its row's entry in that column.
    /// One value per decision variable.
    ///
    /// Lean: `State.ray`, `Ops.RayUnbounded`.
    #[must_use]
    pub fn ray(&self, entering: usize) -> Vec<Fraction> {
        let n = self.problem.n();
        let mut d = vec![Fraction::ZERO; n];
        for (i, &v) in self.basis.iter().enumerate().rev() {
            if v < n {
                d[v] = neg(self.entry(i + 1, entering));
            }
        }
        if entering < n {
            d[entering] = Fraction::from(1);
        }
        d
    }

    /// The number of variables, decision and slack.
    fn width(&self) -> usize {
        self.problem.n() + self.problem.m()
    }

    /// Entry `(r, k)` of the tableau; 0 outside it, as the Lean `State.entry`.
    fn entry(&self, r: usize, k: usize) -> Fraction {
        let w = self.width();
        if r > self.problem.m() || k > w || r * (w + 1) + k >= self.tableau.len() {
            return Fraction::ZERO;
        }
        self.cell(r * (w + 1) + k)
    }

    /// The tableau's entry at position `k` of the flat row-by-row order, as a reduced fraction.
    ///
    /// # Panics
    ///
    /// If `k` is past the tableau's end.
    fn cell(&self, k: usize) -> Fraction {
        if self.form == Form::Unscaled {
            let stride = self.width() + 1;
            return start_entry(self.problem, k / stride, k % stride);
        }
        let stride = self.width() + 1;
        self.scale.read(
            self.tableau[k],
            self.den,
            &self.basis,
            k / stride,
            k % stride,
        )
    }

    /// The pivot on tableau row `r` and column `e` of a state built from its parts, whose
    /// integers need not divide exactly: on fractions, as the box states it (the pivot row divided
    /// by its entry, then subtracted from every other row times that row's entry in column `e`),
    /// then the entries over their least common denominator.
    ///
    /// # Errors
    ///
    /// [`LpError::TooLarge`] if a new entry does not fit a [`Fraction`], or the entries over
    /// their least common denominator do not fit an `i128`.
    fn pivot_on_fractions(&mut self, r: usize, e: usize) -> Result<(), LpError> {
        let stride = self.width() + 1;
        let mut cells: Vec<Fraction> = (0..self.tableau.len()).map(|k| self.cell(k)).collect();
        let entry = cells[r * stride + e];
        for v in &mut cells[r * stride..(r + 1) * stride] {
            *v = div(*v, entry)?;
        }
        let pivot_row = cells[r * stride..(r + 1) * stride].to_vec();
        for (index, row) in cells.chunks_exact_mut(stride).enumerate() {
            if index != r {
                let factor = row[e];
                for (v, &p) in row.iter_mut().zip(&pivot_row) {
                    *v = mul_sub(*v, factor, p)?;
                }
            }
        }
        (self.tableau, self.den) = tableau::common(&cells).ok_or(LpError::TooLarge)?;
        Ok(())
    }

    /// Box invariant 1: the current solution is a basic feasible solution, a vertex of the
    /// feasible region: the basis names different variables, each basic column is the unit
    /// column of its row (zero in the objective row), and no right-hand side of a constraint row
    /// is negative.
    ///
    /// Lean: `BasicFeasible`.
    #[must_use]
    pub fn is_basic_feasible(&self) -> bool {
        let (m, w) = (self.problem.m(), self.width());
        let mut named = vec![false; w];
        let distinct = self
            .basis
            .iter()
            .all(|&v| v < w && !std::mem::replace(&mut named[v], true));
        let one = Fraction::from(1);
        let unit = (0..m).all(|i| {
            let v = self.basis.get(i).copied().unwrap_or(0);
            (0..=m).all(|r| self.entry(r, v) == if r == i + 1 { one } else { Fraction::ZERO })
        });
        distinct && unit && (1..=m).all(|r| self.entry(r, w).num() >= 0)
    }

    /// Box invariant 2: each tableau is equivalent to the original problem, so its solution and
    /// prices are exact: every row is the starting tableau's constraint rows weighted by the row's
    /// entries under the slack columns, the objective row adding the starting objective row once.
    /// Computed from that definition, entry by entry.
    ///
    /// Lean: `EquivalentToProblem`.
    ///
    /// # Errors
    ///
    /// [`LpError::TooLarge`] if a weighted sum does not fit a [`Fraction`].
    pub fn is_equivalent_to_problem(&self) -> Result<bool, LpError> {
        let (m, n, w) = (self.problem.m(), self.problem.n(), self.width());
        for r in 0..=m {
            for k in 0..=w {
                let mut sum = if r == 0 {
                    start_entry(self.problem, 0, k)
                } else {
                    Fraction::ZERO
                };
                for i in 0..m {
                    let weight = self.entry(r, n + i);
                    sum = mul_add(sum, weight, start_entry(self.problem, i + 1, k))?;
                }
                if self.entry(r, k) != sum {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Box invariant 3: the objective value never decreases from one pivot to the next.
    ///
    /// Lean: `ValueNeverDecreases`.
    #[must_use]
    pub fn is_value_never_decreases(&self) -> bool {
        self.prev <= self.value()
    }

    /// Not in the box: the basis has one variable per constraint, and the tableau `m + 1` rows of
    /// `n + m + 1` numbers. The problem's own shape holds by [`Problem::new`].
    ///
    /// Lean: `WellFormed`.
    #[must_use]
    pub fn is_well_formed(&self) -> bool {
        let (m, w) = (self.problem.m(), self.width());
        self.basis.len() == m && self.tableau.len() == (m + 1) * (w + 1)
    }

    /// The Lean `Valid` and `WellFormed`: [`State::is_basic_feasible`],
    /// [`State::is_equivalent_to_problem`], [`State::is_value_never_decreases`] and
    /// [`State::is_well_formed`].
    ///
    /// # Errors
    ///
    /// As [`State::check_valid`].
    pub fn is_valid(&self) -> Result<bool, LpError> {
        Ok(self.check_valid()?.is_none())
    }

    /// The first piece the state breaks, by its label, or `None`: `"invariant 1
    /// (basic_feasible)"`, `"invariant 2 (equivalent_to_problem)"`, `"invariant 3
    /// (value_never_decreases)"` or `"not in the box (well_formed)"`. Where most structures answer
    /// `Result<(), &str>`, this one can also run out of numbers, so the label sits inside the
    /// arithmetic's `Result`, as the certificate's does.
    ///
    /// Cost: invariant 2 is `O(m² (n + m))` products; the others are linear in the tableau.
    ///
    /// # Errors
    ///
    /// [`LpError::TooLarge`] if a sum invariant 2 needs does not fit a [`Fraction`].
    pub fn check_valid(&self) -> Result<Option<&'static str>, LpError> {
        Ok(if !self.is_basic_feasible() {
            Some(LABELS[0])
        } else if !self.is_equivalent_to_problem()? {
            Some(LABELS[1])
        } else if !self.is_value_never_decreases() {
            Some(LABELS[2])
        } else if !self.is_well_formed() {
            Some(LABELS[3])
        } else {
            None
        })
    }

    /// A state from its parts, unchecked: the tableau row by row, flat. For tests that judge states
    /// no run reaches; [`State::step`] may panic on one of the wrong shape. Only in test builds and
    /// under the `unchecked` feature.
    ///
    /// The entries are kept over their least common denominator. Such integers need not divide
    /// exactly in a pivot, so [`State::step`] pivots this state, and every state after it, on
    /// fractions, then puts the entries over their least common denominator again.
    ///
    /// # Panics
    ///
    /// If the entries over their least common denominator do not fit an `i128`.
    #[cfg(any(test, feature = "unchecked"))]
    #[doc(hidden)]
    #[must_use]
    pub fn from_parts(
        problem: &'a Problem,
        basis: Vec<usize>,
        tableau: Vec<Fraction>,
        prev: Fraction,
    ) -> State<'a> {
        let (tableau, den) = tableau::common(&tableau)
            .expect("the entries over their least common denominator fit an i128");
        State {
            problem,
            basis,
            tableau,
            den,
            scale: Scale::none(),
            form: Form::Rescaled,
            prev,
        }
    }
}

/// Solves the problem by the simplex method from the origin, with Bland's rule at every pivot:
/// an optimal solution with its dual prices, a ray along which the objective value grows without
/// limit, or the constraints that make the origin infeasible. Bland's rule never repeats a basis,
/// so the run ends on every problem.
///
/// Cost: one tableau update of `(m + 1)(n + m + 1)` entries per pivot. Usually few pivots, but
/// constructed problems (Klee and Minty's cube) need exponentially many.
///
/// Lean: `Ops.solve`, `Simplex.certifiedOptimum`, `Simplex.rayUnbounded`,
/// `Simplex.reportsInfeasibleOrigin`, `Simplex.terminates`, `Simplex.contract`.
///
/// # Errors
///
/// [`LpError::TooLarge`] if an entry of the integer tableau or its common denominator outgrows
/// 128 bits: the problem is then one for a floating-point solver.
///
/// # Examples
///
/// ```
/// use algodesign::lp::{check, simplex, Certificate, Fraction, Outcome, Problem, Verdict};
///
/// let f = |v: &[i64]| v.iter().map(|&k| Fraction::from(k)).collect::<Vec<_>>();
/// let p = Problem::new(&[f(&[2, 1]), f(&[3, 4])], f(&[8, 17]), f(&[7, 6])).unwrap();
/// let Ok(Outcome::Optimal { x, y, value, .. }) = simplex(&p) else { panic!() };
/// assert_eq!((x.clone(), y.clone(), value), (f(&[3, 2]), f(&[2, 1]), Fraction::from(33)));
/// assert_eq!(check(&Certificate::new(&p, x, y).unwrap()), Ok(Verdict::Pass));
///
/// // A minimum of 2 for b, written -b ≤ -2: the origin violates constraint 2.
/// let q = Problem::new(&[f(&[2, 1]), f(&[3, 4]), f(&[0, -1])], f(&[8, 17, -2]), f(&[7, 6]));
/// assert_eq!(simplex(&q.unwrap()), Ok(Outcome::InfeasibleOrigin { rows: vec![2] }));
/// ```
pub fn simplex(problem: &Problem) -> Result<Outcome, LpError> {
    simplex_with_pivots(problem).map(|(outcome, _)| outcome)
}

/// [`simplex`], also returning how many pivots it made; 0 when the origin is infeasible.
///
/// Lean: `Ops.solve`, `Simplex.oneUpdatePerPivot`.
///
/// # Errors
///
/// As [`simplex`].
///
/// # Examples
///
/// ```
/// use algodesign::lp::{simplex_with_pivots, Fraction, Outcome, Problem};
///
/// // maximize a + b subject to a - b ≤ 1: b grows without limit, a following it.
/// let f = |v: &[i64]| v.iter().map(|&k| Fraction::from(k)).collect::<Vec<_>>();
/// let p = Problem::new(&[f(&[1, -1])], f(&[1]), f(&[1, 1])).unwrap();
/// let unbounded = Outcome::Unbounded { x: f(&[1, 0]), ray: f(&[1, 1]) };
/// assert_eq!(simplex_with_pivots(&p), Ok((unbounded, 1)));
/// ```
pub fn simplex_with_pivots(problem: &Problem) -> Result<(Outcome, usize), LpError> {
    let mut state = match State::start(problem) {
        Ok(state) => state,
        Err(rows) => return Ok((Outcome::InfeasibleOrigin { rows }, 0)),
    };
    let mut pivots = 0;
    loop {
        match state.step()? {
            Step::Optimal => {
                let outcome = Outcome::Optimal {
                    x: state.point(),
                    y: state.prices(),
                    value: state.value(),
                    basis: state.basis,
                };
                return Ok((outcome, pivots));
            }
            Step::Unbounded { entering } => {
                let outcome = Outcome::Unbounded {
                    x: state.point(),
                    ray: state.ray(entering),
                };
                return Ok((outcome, pivots));
            }
            Step::Pivot { .. } => pivots += 1,
        }
    }
}

/// Entry `(r, k)` of the starting tableau (Lean `Problem.start`): the objective row `z - cᵀx = 0`
/// first, then constraint `i` as row `i + 1`, its slack's column `n + i` holding 1, the right-hand
/// side in column `n + m`; 0 outside.
fn start_entry(p: &Problem, r: usize, k: usize) -> Fraction {
    let (m, n) = (p.m(), p.n());
    if r == 0 {
        return if k < n { neg(p.c()[k]) } else { Fraction::ZERO };
    }
    let i = r - 1;
    if i >= m {
        Fraction::ZERO
    } else if k < n {
        p.row(i)[k]
    } else if k == n + i {
        Fraction::from(1)
    } else if k == n + m {
        p.b()[i]
    } else {
        Fraction::ZERO
    }
}

/// `-v`. A numerator is never `i128::MIN`, so every fraction negates.
fn neg(v: Fraction) -> Fraction {
    Fraction::ZERO
        .checked_sub(v)
        .expect("a numerator is never i128::MIN, so it negates")
}

/// `v + a · b`, or [`LpError::TooLarge`].
fn mul_add(v: Fraction, a: Fraction, b: Fraction) -> Result<Fraction, LpError> {
    v.checked_mul_add(a, b).ok_or(LpError::TooLarge)
}

/// `v - a · b`, or [`LpError::TooLarge`].
fn mul_sub(v: Fraction, a: Fraction, b: Fraction) -> Result<Fraction, LpError> {
    v.checked_mul_sub(a, b).ok_or(LpError::TooLarge)
}

/// `a / b` for `b ≠ 0`, or [`LpError::TooLarge`].
fn div(a: Fraction, b: Fraction) -> Result<Fraction, LpError> {
    a.checked_div(b).ok_or(LpError::TooLarge)
}

#[cfg(test)]
#[path = "unit_tests/simplex.rs"]
mod tests;
