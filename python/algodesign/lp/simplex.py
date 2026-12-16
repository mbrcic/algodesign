# SPDX-License-Identifier: Apache-2.0
"""The simplex method on the tableau, with Bland's rule at every pivot.

A problem in standard form (maximize `cᵀx` subject to `A x ≤ b` and `x ≥ 0`) gets one slack
variable per constraint, numbered after the decision variables: with `n` decision variables and
`m` constraints the variables are `0, …, n + m - 1`. The tableau has the objective row
`z - cᵀx = 0` on top and one row per constraint under it, one column per variable and the
right-hand side last; each constraint row names its basic variable. The method starts at the
origin, every slack basic, and pivots one step at a time:

- the entering variable is the one of lowest index with a negative entry in the objective row;
- a row limits it when its entry in the entering column is positive, by the ratio of its
  right-hand side to that entry; the leaving variable is the basic variable of a row with the
  least ratio, a tie going to the lowest variable index, not to the first row;
- the pivot is row operations: divide the pivot row by the pivot entry, then from every other row,
  the objective row included, subtract the new pivot row times that row's entry in the entering
  column.

It stops when no entry of the objective row is negative, the solution optimal and its dual prices
the objective row's entries under the slack columns; or when no row limits the entering variable,
the problem unbounded along a ray. A negative right-hand side makes the origin infeasible, and the
method reports those rows instead of running a first phase. Each pivot moves to a basis at least
as good, and Bland's rule never returns to an earlier basis, so the method stops on every problem
(Matoušek and Gärtner, *Understanding and Using Linear Programming*, Theorem 5.8.1, p. 73;
Vanderbei, *Linear Programming*, 5th ed., Theorem 3.3, p. 34, and (5.4) for the prices). A rule
that breaks ties by row position instead can cycle for ever in exact arithmetic.

Every number is a `fractions.Fraction`, exact. Cost: one tableau update of `(m + 1)(n + m + 1)`
entries per pivot. Usually few pivots, but constructed problems (Klee and Minty's cube) need
exponentially many.

`State` is a state of the method, as the Lean's `State`: the problem, the tableau as a list of rows,
the basis, and the objective value before the last pivot. `State.start` and `State.step` run the
method one pivot at a time, and `simplex_with_pivots` runs them to the end. The four `is_` methods
are the pieces of the Lean `Valid` and `WellFormed`, each computed from its definition and
answering on any state, broken or not; `check_valid` names the first that fails.

The Rust differs here: its pivot works on the tableau in place, the pivot row read beside each other
row, and skips the updates that change nothing (a row whose entry in the entering column is 0, an
entry of the pivot row that is 0), where the Python builds every new row from the old ones. Its
fraction is a pair of 128-bit integers, so a number that outgrows it ends the run with an error,
"too large for exact arithmetic: use a solver", where the Python's `Fraction` grows as far as it
needs to and always answers.

The Lean statements behind this module, in `lean/AlgoDesign/LP/Simplex/` (specification:
`Simplex/Spec.lean`): the start is valid, `start_valid`; every pivot keeps it valid, `step_keeps`;
an optimal answer's prices pass the certificate check, `certifiedOptimum`; an unbounded answer's
ray stays feasible and the objective value grows along it, `rayUnbounded`; a negative right-hand
side is reported with its rows, `reportsInfeasibleOrigin`; a pivot writes each tableau entry once,
`oneUpdatePerPivot`; Bland's rule terminates, `terminates`; together, the box's contract,
`contract`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from .duality import Problem


@dataclass(frozen=True)
class Step:
    """What one step of the method found (Lean `Simplex.Step`): no entering variable, so the
    solution is optimal; an entering variable and no leaving one, so no row limits it and the
    problem is unbounded; or both, one pivot."""

    entering: int | None
    leaving: int | None


@dataclass(frozen=True)
class Optimal:
    """An optimal solution `x` and its dual prices `y`, which pass the duality certificate's
    check; the objective value and the final basis beside them."""

    x: list[Fraction]
    y: list[Fraction]
    value: Fraction
    basis: list[int]


@dataclass(frozen=True)
class Unbounded:
    """A feasible solution `x` and a ray from it: every point `x + t · ray` with `t ≥ 0` is
    feasible, and the objective value grows by `cᵀray > 0` per unit of `t`."""

    x: list[Fraction]
    ray: list[Fraction]


@dataclass(frozen=True)
class InfeasibleOrigin:
    """The origin is infeasible: these constraints, counted from 0, have a negative right-hand
    side. Feasible solutions may still exist."""

    rows: list[int]


# The method's answer (Lean `Simplex.Outcome`).
Outcome = Optimal | Unbounded | InfeasibleOrigin


def start_entry(p: Problem, r: int, k: int) -> Fraction:
    """Entry `(r, k)` of the starting tableau (Lean `Problem.start`): the objective row
    `z - cᵀx = 0` first, then constraint `i` as row `i + 1`, its slack's column `n + i` holding
    1, the right-hand side in column `n + m`."""
    m, n = len(p.A), len(p.c)
    if r == 0:
        return -p.c[k] if k < n else Fraction(0)
    if k < n:
        return p.A[r - 1][k]
    if k == n + r - 1:
        return Fraction(1)
    if k == n + m:
        return p.b[r - 1]
    return Fraction(0)


@dataclass
class State:
    """A state of the method: the problem, the tableau, its basis, and the objective value before
    the last pivot (Lean `Simplex.State`).

    The tableau has `m + 1` rows of `n + m + 1` numbers: the objective row first, then constraint
    `i` as row `i + 1`; column `j < n` is decision variable `j`, column `n + i` the slack of
    constraint `i`, the last column the right-hand side. `basis[i]` is the basic variable of row
    `i + 1`. A tableau entry past the lists reads 0, as the Lean's does, so the checks answer on a
    state of any shape; `step` is for the states `start` and `step` make.
    """

    problem: Problem
    basis: list[int]
    tableau: list[list[Fraction]]
    prev: Fraction

    @staticmethod
    def start(problem: Problem) -> State | list[int]:
        """The first state, at the origin: the starting tableau, every slack basic, and the value
        before any pivot 0. Or, if some right-hand side is negative, the constraints that have
        one, counted from 0, in order: the origin violates each of them. Cost: the tableau written
        once."""
        m, n = len(problem.A), len(problem.c)
        negative = [i for i in range(m) if problem.b[i] < 0]
        if negative:
            return negative
        tableau = [[start_entry(problem, r, k) for k in range(n + m + 1)] for r in range(m + 1)]
        return State(problem, [n + i for i in range(m)], tableau, Fraction(0))

    def width(self) -> int:
        """The number of variables, decision and slack."""
        return len(self.problem.c) + len(self.problem.A)

    def entry(self, r: int, k: int) -> Fraction:
        """Entry `(r, k)` of the tableau, 0 past its rows or columns (Lean `State.entry`)."""
        if 0 <= r < len(self.tableau) and 0 <= k < len(self.tableau[r]):
            return self.tableau[r][k]
        return Fraction(0)

    def value(self) -> Fraction:
        """The objective value at the current solution: the objective row's right-hand side."""
        return self.entry(0, self.width())

    def point(self) -> list[Fraction]:
        """The current solution: each basic decision variable takes its row's right-hand side,
        every other decision variable is 0 (Lean `State.point`)."""
        return [self.entry(self.basis.index(j) + 1, self.width()) if j in self.basis
                else Fraction(0) for j in range(len(self.problem.c))]

    def prices(self) -> list[Fraction]:
        """The dual prices: the objective row's entries under the slack columns (Lean
        `State.prices`)."""
        n = len(self.problem.c)
        return [self.entry(0, n + i) for i in range(len(self.problem.A))]

    def ray(self, e: int) -> list[Fraction]:
        """The ray when variable `e` would enter and no row limits it: `e` grows by one, and each
        basic decision variable changes by minus its row's entry in column `e` (Lean
        `State.ray`)."""
        return [Fraction(1) if j == e
                else -self.entry(self.basis.index(j) + 1, e) if j in self.basis
                else Fraction(0) for j in range(len(self.problem.c))]

    def entering(self) -> int | None:
        """Bland's entering rule: the variable of lowest index with a negative entry in the
        objective row, or `None` if there is none (Lean `State.entering`)."""
        return next((k for k in range(self.width())
                     if self.entry(0, k) < 0), None)

    def ratio(self, e: int, i: int) -> Fraction:
        """Constraint `i`'s ratio for entering variable `e`: its right-hand side divided by its
        entry in column `e` (Lean `State.ratio`)."""
        return self.entry(i + 1, self.width()) / self.entry(i + 1, e)

    def leaving_row(self, e: int) -> int | None:
        """The minimum-ratio test: among the constraints whose entry in column `e` is positive,
        the one of least ratio, a tie going to the one whose basic variable has the lowest index;
        `None` if no constraint limits `e` (Lean `State.leaving`)."""
        rows = range(len(self.problem.A))
        limits = [i for i in rows if self.entry(i + 1, e) > 0]
        if not limits:
            return None
        return min(limits,
                   key=lambda i: (self.ratio(e, i), self.basis[i]))

    def pivot(self, i: int, e: int) -> None:
        """Variable `e` enters in place of constraint `i`'s basic variable, by two row operations:
        row `i + 1` divided by its entry in column `e`, and every other row less its entry in
        column `e` times that new row. The value before the pivot is kept (Lean
        `State.pivot`)."""
        self.prev = self.value()
        old = self.tableau[i + 1]
        new = [v / old[e] for v in old]
        self.tableau = [new if r == i + 1 else
                        [v - row[e] * p for v, p in zip(row, new)]
                        for r, row in enumerate(self.tableau)]
        self.basis[i] = e

    def step(self) -> Step:
        """One step of the method: optimal if no variable enters; unbounded if no constraint
        limits the entering variable; otherwise one pivot, the leaving variable the basic variable
        of the constraint the minimum-ratio test picks. Cost: one scan of the objective row, one
        ratio per constraint, then `(m + 1)(n + m + 1)` new tableau entries (Lean
        `Simplex.step`)."""
        e = self.entering()
        if e is None:
            return Step(None, None)
        i = self.leaving_row(e)
        if i is None:
            return Step(e, None)
        leaving = self.basis[i]
        self.pivot(i, e)
        return Step(e, leaving)

    def is_basic_feasible(self) -> bool:
        """Box invariant 1: the current solution is a basic feasible solution, a vertex of the
        feasible region: the basis names different variables, each basic column is the unit
        column of its row (zero in the objective row), and no right-hand side of a constraint row
        is negative (Lean `BasicFeasible`)."""
        m, w = len(self.problem.A), self.width()
        different = (len(set(self.basis)) == len(self.basis)
                     and all(0 <= v < w for v in self.basis))
        basic = [self.basis[i] if i < len(self.basis) else 0 for i in range(m)]
        unit = all(self.entry(r, basic[i]) == (1 if r == i + 1 else 0)
                   for i in range(m) for r in range(m + 1))
        return different and unit and all(self.entry(r, w) >= 0 for r in range(1, m + 1))

    def is_equivalent_to_problem(self) -> bool:
        """Box invariant 2: each tableau is equivalent to the original problem, so its solution
        and prices are exact: every row is the starting tableau's constraint rows weighted by the
        row's entries under the slack columns, the objective row adding the starting objective row
        once (Lean `EquivalentToProblem`). Cost: `m` products per tableau entry."""
        p = self.problem
        m, n = len(p.A), len(p.c)
        return all(
            self.entry(r, k) == (start_entry(p, 0, k) if r == 0 else 0)
            + sum((self.entry(r, n + i) * start_entry(p, i + 1, k) for i in range(m)), Fraction(0))
            for r in range(m + 1) for k in range(self.width() + 1))

    def is_value_never_decreases(self) -> bool:
        """Box invariant 3: the objective value never decreases from one pivot to the next (Lean
        `ValueNeverDecreases`)."""
        return self.prev <= self.value()

    def is_well_formed(self) -> bool:
        """Not in the box: the basis has one variable per constraint, and the tableau `m + 1` rows
        of `n + m + 1` numbers (Lean `WellFormed`; the problem's own shape holds by `Problem`)."""
        m, w = len(self.problem.A), self.width()
        return (len(self.basis) == m and len(self.tableau) == m + 1
                and all(len(row) == w + 1 for row in self.tableau))

    def check_valid(self) -> str | None:
        """The first piece of the Lean `Valid` and `WellFormed` the state breaks, or `None`."""
        if not self.is_basic_feasible():
            return "invariant 1 (basic_feasible)"
        if not self.is_equivalent_to_problem():
            return "invariant 2 (equivalent_to_problem)"
        if not self.is_value_never_decreases():
            return "invariant 3 (value_never_decreases)"
        if not self.is_well_formed():
            return "not in the box (well_formed)"
        return None

    def is_valid(self) -> bool:
        """The Lean `Valid` and `WellFormed`: their four pieces."""
        return self.check_valid() is None


def simplex_with_pivots(problem: Problem) -> tuple[Outcome, int]:
    """The simplex method from the origin, with Bland's rule at every pivot, and how many pivots
    it made (0 when the origin is infeasible): an optimal solution with its dual prices, a ray
    along which the objective value grows without limit, or the constraints that make the origin
    infeasible. Bland's rule never repeats a basis, so the loop ends on every problem."""
    state = State.start(problem)
    if isinstance(state, list):
        return InfeasibleOrigin(state), 0
    pivots = 0
    while True:
        step = state.step()
        if step.entering is None:
            return Optimal(state.point(), state.prices(), state.value(), list(state.basis)), pivots
        if step.leaving is None:
            return Unbounded(state.point(), state.ray(step.entering)), pivots
        pivots += 1


def simplex(problem: Problem) -> Outcome:
    """The simplex method's answer, as `simplex_with_pivots`, whose count it leaves out."""
    return simplex_with_pivots(problem)[0]
