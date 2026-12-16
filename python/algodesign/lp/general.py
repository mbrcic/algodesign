# SPDX-License-Identifier: Apache-2.0
"""The generalized simplex method: any problem in standard form, solved on one tableau, the pivot
rule picked from the tableau's signs.

A problem in standard form (maximize `cᵀx` subject to `A x ≤ b` and `x ≥ 0`, the right-hand sides
of any sign) gets one slack variable per constraint, so the slacks always make a first basis. The
tableau is the simplex method's (`algodesign.lp.simplex.State`), the objective row first, but its
solution may break constraints (a negative right-hand side) and its prices may break the dual
constraints (a negative entry in the objective row). Before each pivot the loop reads those signs
and picks one of four steps; once case 4 has started its criss-cross pivots, they go on until no
right-hand side is negative, whatever the objective row's signs:

1. no right-hand side and no objective-row entry negative: the solution is optimal, stop;
2. only some objective-row entry negative: one primal pivot by Bland's rule, the simplex
   method's own step (`State.step`);
3. only some right-hand side negative: one dual pivot: the lowest-index basic variable with a
   negative value leaves; in its row, among the negative entries, the column with the least ratio
   of objective-row entry to the entry's absolute value enters, a tie going to the lowest index;
4. both: criss-cross pivots on the feasibility problem alone, as if the objective were 0, until
   no right-hand side is negative; the objective row is carried along and never consulted. The
   lowest-index basic variable with a negative value leaves, and the lowest-index variable with
   a negative entry in its row enters. No ratio test. Then primal pivots take over.

"Index" is always the variable's number, decision variables `0, …, n - 1` before the slacks, never
a row's position. Every pivot is the same Gauss–Jordan elimination (`State.pivot`); only the check
and the choice of the pivot differ.

The run ends on every problem. A primal pivot keeps every right-hand side non-negative and a dual
pivot keeps every objective-row entry non-negative, so a run that starts in case 2 or 3 stays
there until it stops; Bland's rule never repeats a basis, and the dual rule is Bland's rule on the
dual. A run that starts in case 4 makes criss-cross pivots until no right-hand side is negative,
and primal pivots after them. Its criss-cross pivots are the least-index
criss-cross method run on the problem with the objective 0 (Fukuda and Terlaky, "Criss-cross
methods: a fresh view on pivot algorithms", *Mathematical Programming* 79 (1997), pp. 377–378),
which ends (Theorem 8, pp. 382–383): at a feasible tableau, or at a row that proves the problem
infeasible.

Each end carries a certificate anyone can check without solving: an optimum's prices (the
objective row under the slack columns) pass `check`; an unbounded answer's feasible solution and
ray, from a column with a negative objective-row entry and no positive entry, pass `check_ray`; an
infeasible answer's weights, a row with a negative right-hand side and no negative entry read under
the slack columns, pass `check_farkas`.

Every number is a `fractions.Fraction`, exact. Cost: one tableau update of `(m + 1)(n + m + 1)`
entries per pivot, and one scan of the right-hand sides and the objective row before it.

The Rust differs here: it keeps its own flat tableau, pivoting in place and skipping the entries a
pivot does not change, where the Python reuses the simplex method's `State`; its trace records an
enum `Rule` where the Python records the rule's name; and its fraction is a pair of 128-bit
integers, so a number whose reduced form outgrows it ends the run with an error.

The method itself has no Lean statements; its certificates do: `checkRay_unbounded` and
`checkFarkas_infeasible` in `lean/AlgoDesign/LP/Duality/RayFarkas.lean`, and the duality
certificate's `noneBetter`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction

from .duality import Problem
from .simplex import Optimal, State, Unbounded, start_entry


@dataclass(frozen=True)
class Infeasible:
    """No solution is feasible: Farkas weights `y`, one per constraint, no weight negative, with
    `Aᵀ y ≥ 0` and `bᵀy < 0`; they pass `check_farkas`."""

    y: list[Fraction]


# The answer of the generalized simplex method, each with its certificate.
Outcome = Optimal | Unbounded | Infeasible

# The rule names a trace records, one per pivot.
RULES = ("primal", "dual", "criss-cross")


@dataclass
class Trace:
    """Which rule made each pivot of a run, in order: `"primal"` (Bland's rule), `"dual"` or
    `"criss-cross"`."""

    rules: list[str] = field(default_factory=list)

    def count(self, rule: str) -> int:
        """The number of pivots `rule` made."""
        return self.rules.count(rule)

    def pivots(self) -> int:
        """The number of pivots."""
        return len(self.rules)


def _start(problem: Problem) -> State:
    """The first state, every slack basic, whatever the signs of the right-hand sides."""
    m, n = len(problem.A), len(problem.c)
    tableau = [[start_entry(problem, r, k) for k in range(n + m + 1)] for r in range(m + 1)]
    return State(problem, [n + i for i in range(m)], tableau, Fraction(0))


def _rhs(s: State, i: int) -> Fraction:
    """The right-hand side of constraint row `i`, tableau row `i + 1`."""
    return s.entry(i + 1, s.width())


def _lowest_negative_row(s: State) -> int | None:
    """The constraint row whose basic variable is the lowest-index one with a negative value."""
    rows = [i for i in range(len(s.basis)) if _rhs(s, i) < 0]
    return min(rows, key=lambda i: s.basis[i], default=None)


def _lowest_negative_in_row(s: State, i: int) -> int | None:
    """The lowest-index variable with a negative entry in constraint row `i`."""
    return next((k for k in range(s.width()) if s.entry(i + 1, k) < 0), None)


def _dual_entering(s: State, i: int) -> int | None:
    """The dual ratio test in constraint row `i`: among the negative entries, the column of least
    ratio, objective-row entry to the entry's absolute value, a tie going to the lowest index."""
    columns = [k for k in range(s.width()) if s.entry(i + 1, k) < 0]
    return min(columns, key=lambda k: (s.entry(0, k) / -s.entry(i + 1, k), k), default=None)


def _weights(s: State, i: int) -> list[Fraction]:
    """Constraint row `i`'s entries under the slack columns: the weights of the starting rows that
    add up to it."""
    n = len(s.problem.c)
    return [s.entry(i + 1, n + r) for r in range(len(s.basis))]


@dataclass
class Run:
    """A run of the method: the state, whether it has started criss-cross pivots, and the rules so
    far."""

    state: State
    crossing: bool = False
    trace: Trace = field(default_factory=Trace)

    def step(self) -> Outcome | None:
        """One step: the answer if the tableau gives one, or one pivot, recorded in the trace: a
        criss-cross pivot while some right-hand side is negative and criss-cross pivots have
        started or the objective row has a negative entry, otherwise the pivot the signs pick."""
        s = self.state
        i = _lowest_negative_row(s)
        e = s.entering()
        if i is not None and (self.crossing or e is not None):
            # Criss-cross on the feasibility problem, until no right-hand side is negative.
            self.crossing = True
            k = _lowest_negative_in_row(s, i)
            if k is None:
                return Infeasible(_weights(s, i))
            self.pivot(i, k, "criss-cross")
            return None
        if i is None:
            if e is None:
                return Optimal(s.point(), s.prices(), s.value(), list(s.basis))
            step = s.step()
            if step.leaving is None:
                return Unbounded(s.point(), s.ray(e))
            self.trace.rules.append("primal")
            return None
        k = _dual_entering(s, i)
        if k is None:
            return Infeasible(_weights(s, i))
        self.pivot(i, k, "dual")
        return None

    def pivot(self, i: int, k: int, rule: str) -> None:
        """Variable `k` enters in place of constraint row `i`'s basic variable, by `rule`."""
        self.state.pivot(i, k)
        self.trace.rules.append(rule)


def solve_with_trace(problem: Problem) -> tuple[Outcome, Trace]:
    """The generalized simplex method's answer and which rule made each pivot: an optimal
    solution with its dual prices, a feasible solution with a ray along which the objective value
    grows without limit, or Farkas weights that prove no solution feasible. The run ends on every
    problem."""
    run = Run(_start(problem))
    while (outcome := run.step()) is None:
        pass
    return outcome, run.trace


def solve(problem: Problem) -> Outcome:
    """The generalized simplex method's answer, as `solve_with_trace`, whose trace it leaves
    out."""
    return solve_with_trace(problem)[0]
