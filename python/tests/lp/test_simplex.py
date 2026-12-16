# SPDX-License-Identifier: Apache-2.0
"""The simplex method: the chapter's four traces tableau by tableau, the other outcomes, the rule at
every pivot on the two problems where other rules cycle, each piece of the state failing alone,
and on random small problems every state valid and every answer checked against the vertex oracle.
Every run goes through `start` and `step`, at most as many pivots as there are bases, so a run that
cycles fails instead of hanging. The same tests as the Rust's, one for one, and beside them a
problem given in `int`s, which the Rust's types do not allow."""

from __future__ import annotations

from dataclasses import dataclass, replace
from fractions import Fraction
from math import comb

from hypothesis import given, settings
from hypothesis import strategies as st

from algodesign.lp import (
    Certificate,
    InfeasibleOrigin,
    Optimal,
    Problem,
    Unbounded,
    Verdict,
    check,
    naive,
    simplex_with_pivots,
)
from algodesign.lp.simplex import Outcome, State, Step, simplex


def f(values: list[int]) -> list[Fraction]:
    """Integers as fractions."""
    return [Fraction(v) for v in values]


def t(values: list[str]) -> list[Fraction]:
    """Fractions from their text, `"1/2"`."""
    return [Fraction(v) for v in values]


def problem(rows: list[list[int]], b: list[int], c: list[int]) -> Problem:
    """The problem with integer rows, right-hand sides and objective."""
    return Problem([f(r) for r in rows], f(b), f(c))


def bases(p: Problem) -> int:
    """The number of bases, `C(n + m, m)`: Bland's rule never visits one twice, so no run pivots
    more often than this."""
    return comb(len(p.c) + len(p.A), len(p.A))


def started(p: Problem) -> State:
    """The first state of a problem whose origin is feasible."""
    s = State.start(p)
    assert isinstance(s, State), s
    return s


@dataclass
class Run:
    """A run of the method through `start` and `step`: every state from the start on (copies),
    the steps, and the outcome."""

    states: list[State]
    steps: list[Step]
    outcome: Outcome


def copy(s: State) -> State:
    return replace(s, basis=list(s.basis), tableau=[list(row) for row in s.tableau])


def run(p: Problem) -> Run:
    """Runs the method one step at a time, checking every state, and fails the test if it pivots
    more often than there are bases: a run that cycles fails instead of hanging."""
    s = State.start(p)
    if isinstance(s, list):
        return Run([], [], InfeasibleOrigin(s))
    states, steps = [copy(s)], []
    assert s.check_valid() is None, "the start"
    while True:
        step = s.step()
        steps.append(step)
        if step.entering is None:
            return Run(states, steps, Optimal(s.point(), s.prices(), s.value(), list(s.basis)))
        if step.leaving is None:
            return Run(states, steps, Unbounded(s.point(), s.ray(step.entering)))
        assert s.check_valid() is None, f"after pivot {len(steps)}"
        states.append(copy(s))
        assert len(steps) <= bases(p), "more pivots than bases: the run cycles"


def pivots(r: Run) -> list[tuple[int | None, int | None]]:
    """The (entering, leaving) pair of every pivot of a run."""
    return [(s.entering, s.leaving) for s in r.steps if s.leaving is not None]


def rows(v: list[list[str]]) -> list[list[Fraction]]:
    """A tableau from rows of fraction texts."""
    return [t(r) for r in v]


# ---------------------------------------------------------------------------------------------
# The traced cases.
# ---------------------------------------------------------------------------------------------


def roastery() -> Problem:
    """The roastery: maximize 7a + 6b subject to 2a + b ≤ 8, 3a + 4b ≤ 17."""
    return problem([[2, 1], [3, 4]], [8, 17], [7, 6])


def test_the_roastery_pivots_twice_to_three_two() -> None:
    # The chapter's main trace, every tableau.
    p = roastery()
    r = run(p)
    assert pivots(r) == [(0, 2), (1, 3)]
    assert [s.tableau for s in r.states] == [
        rows([["-7", "-6", "0", "0", "0"],
              ["2", "1", "1", "0", "8"],
              ["3", "4", "0", "1", "17"]]),
        rows([["0", "-5/2", "7/2", "0", "28"],
              ["1", "1/2", "1/2", "0", "4"],
              ["0", "5/2", "-3/2", "1", "5"]]),
        rows([["0", "0", "2", "1", "33"],
              ["1", "0", "4/5", "-1/5", "3"],
              ["0", "1", "-3/5", "2/5", "2"]]),
    ]
    assert [s.basis for s in r.states] == [[2, 3], [0, 3], [0, 1]]
    assert [s.point() for s in r.states] == [f([0, 0]), f([4, 0]), f([3, 2])]
    assert r.outcome == Optimal(f([3, 2]), f([2, 1]), Fraction(33), [0, 1])


def test_the_roasters_hours_tie_leaves_s2_and_keeps_s3_basic_at_zero() -> None:
    # The chapter's tie case: a + b ≤ 5 added, all three constraints tight at (3, 2).
    p = problem([[2, 1], [3, 4], [1, 1]], [8, 17, 5], [7, 6])
    r = run(p)
    assert pivots(r) == [(0, 2), (1, 3)]
    assert r.states[1].tableau[3] == t(["0", "1/2", "-1/2", "0", "1", "1"])
    assert r.states[2].tableau == rows([
        ["0", "0", "2", "1", "0", "33"],
        ["1", "0", "4/5", "-1/5", "0", "3"],
        ["0", "1", "-3/5", "2/5", "0", "2"],
        ["0", "0", "-1/5", "-1/5", "1", "0"],
    ])
    assert r.states[2].basis == [0, 1, 4]
    assert isinstance(r.outcome, Optimal)
    assert (r.outcome.x, r.outcome.y) == (f([3, 2]), f([2, 1, 0]))


def test_the_pilot_trace_ties_s2_with_x1_and_x1_leaves() -> None:
    # pilot-s4-simplex: maximize x1 + 6x2 subject to 2x1 ≤ 9, x1 + 2x2 ≤ 6, x1 + x2 ≤ 3.
    p = problem([[2, 0], [1, 2], [1, 1]], [9, 6, 3], [1, 6])
    r = run(p)
    # Pivot 1: x1 enters, ratios s1 9/2, s2 6, s3 3; s3 leaves.
    # Pivot 2: x2 enters, ratios s1 -, s2 3, x1 3; the tie goes to x1, not to s2's row.
    assert pivots(r) == [(0, 4), (1, 0)]
    assert r.states[0].tableau == rows([
        ["-1", "-6", "0", "0", "0", "0"],
        ["2", "0", "1", "0", "0", "9"],
        ["1", "2", "0", "1", "0", "6"],
        ["1", "1", "0", "0", "1", "3"],
    ])
    assert r.states[1].tableau == rows([
        ["0", "-5", "0", "0", "1", "3"],
        ["0", "-2", "1", "0", "-2", "3"],
        ["0", "1", "0", "1", "-1", "3"],
        ["1", "1", "0", "0", "1", "3"],
    ])
    assert r.states[2].tableau == rows([
        ["5", "0", "0", "0", "6", "18"],
        ["2", "0", "1", "0", "0", "9"],
        ["-1", "0", "0", "1", "-2", "0"],
        ["1", "1", "0", "0", "1", "3"],
    ])
    # basic: s1 = 3, s2 = 3, x1 = 3; x = (3, 0); z = 3 + 5x2 - 1s3
    assert r.states[1].basis == [2, 3, 0]
    assert r.states[1].point() == f([3, 0])
    assert r.states[1].value() == 3
    # basic: s1 = 9, s2 = 0, x2 = 3; x = (0, 3); z = 18 - 5x1 - 6s3
    assert r.states[2].basis == [2, 3, 1]
    assert r.states[2].point() == f([0, 3])
    assert r.outcome == Optimal(f([0, 3]), f([0, 0, 6]), Fraction(18), [2, 3, 1])


def test_the_fresh_trace_ties_s1_with_x1_and_x1_leaves() -> None:
    # fresh-s4-simplex: maximize 6x1 + 5x2 subject to 2x1 + 2x2 ≤ 6, 3x1 ≤ 14, 3x1 + x2 ≤ 3.
    p = problem([[2, 2], [3, 0], [3, 1]], [6, 14, 3], [6, 5])
    r = run(p)
    # Pivot 1: x1 enters, ratios s1 3, s2 14/3, s3 1; s3 leaves.
    # Pivot 2: x2 enters, ratios s1 3, s2 -, x1 3; the tie goes to x1, not to the first row's s1.
    assert pivots(r) == [(0, 4), (1, 0)]
    assert r.states[0].tableau == rows([
        ["-6", "-5", "0", "0", "0", "0"],
        ["2", "2", "1", "0", "0", "6"],
        ["3", "0", "0", "1", "0", "14"],
        ["3", "1", "0", "0", "1", "3"],
    ])
    assert r.states[1].tableau == rows([
        ["0", "-3", "0", "0", "2", "6"],
        ["0", "4/3", "1", "0", "-2/3", "4"],
        ["0", "-1", "0", "1", "-1", "11"],
        ["1", "1/3", "0", "0", "1/3", "1"],
    ])
    assert r.states[2].tableau == rows([
        ["9", "0", "0", "0", "5", "15"],
        ["-4", "0", "1", "0", "-2", "0"],
        ["3", "0", "0", "1", "0", "14"],
        ["3", "1", "0", "0", "1", "3"],
    ])
    # basic: s1 = 4, s2 = 11, x1 = 1; x = (1, 0); z = 6 + 3x2 - 2s3
    assert r.states[1].basis == [2, 3, 0]
    assert r.states[1].point() == f([1, 0])
    # basic: s1 = 0, s2 = 14, x2 = 3; x = (0, 3); z = 15 - 9x1 - 5s3
    assert r.states[2].basis == [2, 3, 1]
    assert r.states[2].prev == 6
    assert r.outcome == Optimal(f([0, 3]), f([0, 0, 5]), Fraction(15), [2, 3, 1])


def test_the_traced_optima_pass_the_certificate_check() -> None:
    # Lean: `Ops.CertifiedOptimum`
    for p in [
        roastery(),
        problem([[2, 1], [3, 4], [1, 1]], [8, 17, 5], [7, 6]),
        problem([[2, 0], [1, 2], [1, 1]], [9, 6, 3], [1, 6]),
        problem([[2, 2], [3, 0], [3, 1]], [6, 14, 3], [6, 5]),
    ]:
        # The stepped run first, so a run that cycles fails before `simplex` could loop.
        outcome = run(p).outcome
        assert simplex(p) == outcome
        assert isinstance(outcome, Optimal)
        assert check(Certificate(p, outcome.x, outcome.y)) == Verdict(None)


# ---------------------------------------------------------------------------------------------
# The other outcomes.
# ---------------------------------------------------------------------------------------------


def test_a_column_with_no_positive_entry_gives_a_ray() -> None:
    # Lean: `Ops.RayUnbounded`. maximize x1 + x2 subject to x1 - x2 ≤ 1.
    p = problem([[1, -1]], [1], [1, 1])
    r = run(p)
    assert r.steps == [Step(0, 2), Step(1, None)]
    unbounded = Unbounded(f([1, 0]), f([1, 1]))
    assert r.outcome == unbounded
    assert naive.ray_unbounded(p, f([1, 0]), f([1, 1]))
    assert simplex_with_pivots(p) == (unbounded, 1)


def test_the_chapters_unbounded_blend_grows_along_its_ray() -> None:
    # maximize 7a + 6b subject to 2a - b ≤ 8, 3a - 2b ≤ 17.
    p = problem([[2, -1], [3, -2]], [8, 17], [7, 6])
    outcome = run(p).outcome
    assert isinstance(outcome, Unbounded)
    assert naive.ray_unbounded(p, outcome.x, outcome.ray)


def test_a_negative_right_hand_side_names_its_rows() -> None:
    # Lean: `Ops.ReportsInfeasibleOrigin`. x1 + x2 ≤ 2, x1 ≤ -1: row 1.
    p = problem([[1, 1], [1, 0]], [2, -1], [1, 1])
    assert State.start(p) == [1]
    assert simplex_with_pivots(p) == (InfeasibleOrigin([1]), 0)
    # The chapter's minimum order, -b ≤ -2: feasible solutions exist, the origin is not one.
    q = problem([[2, 1], [3, 4], [0, -1]], [8, 17, -2], [7, 6])
    assert simplex(q) == InfeasibleOrigin([2])
    r = problem([[1], [1], [1]], [-1, 0, -3], [1])
    assert State.start(r) == [0, 2]


def test_no_constraint_means_unbounded_or_the_origin() -> None:
    p = problem([], [], [1, 0])
    assert simplex_with_pivots(p) == (Unbounded(f([0, 0]), f([1, 0])), 0)
    q = problem([], [], [-1, 0])
    assert simplex(q) == Optimal(f([0, 0]), [], Fraction(0), [])


def test_numbers_beyond_128_bits_stay_exact() -> None:
    # The Rust's fraction runs out here and its run reports the number too large; the Python's
    # `Fraction` does not: x / 2^100 ≤ 2^100, so x = 2^200.
    big = 2**100
    p = Problem([[Fraction(1, big)]], [Fraction(big)], f([1]))
    assert simplex(p) == Optimal([Fraction(big * big)], [Fraction(big)], Fraction(big * big),
                                 [0])


def test_a_problem_in_ints_is_solved_in_fractions() -> None:
    # maximize x subject to 3x ≤ 1: x = 1/3, exact, and its price 1/3 passes the check.
    p = Problem(c=[1], A=[[3]], b=[1])  # type: ignore[list-item]
    outcome = simplex(p)
    assert outcome == Optimal([Fraction(1, 3)], [Fraction(1, 3)], Fraction(1, 3), [0])
    assert isinstance(outcome, Optimal)
    assert all(type(v) is Fraction for v in [*outcome.x, *outcome.y, outcome.value])
    assert check(Certificate(p, outcome.x, outcome.y)) == Verdict(None)


# ---------------------------------------------------------------------------------------------
# The rule, at every pivot.
# ---------------------------------------------------------------------------------------------


def test_a_tie_goes_to_the_lowest_variable_not_the_first_row() -> None:
    # The fresh trace's second pivot ties s1 (variable 2, row 1) with x1 (variable 0, row 3). A
    # rule that takes the first row would remove s1 and end at another basis.
    p = problem([[2, 2], [3, 0], [3, 1]], [6, 14, 3], [6, 5])
    s = started(p)
    s.step()
    assert s.step() == Step(1, 0)
    assert s.tableau[1] == f([-4, 0, 1, 0, -2, 0])


def row_tie_cycler() -> Problem:
    """An LP on which a tie by row position cycles in exact arithmetic: maximize 2x₃ − x₄ + x₅
    over four constraints, three of them with right-hand side 0."""
    return problem(
        [[-2, 4, 3, 0, -3],
         [-4, 0, -1, 1, -2],
         [-1, 2, 4, 1, -2],
         [3, 4, 0, -3, 3]],
        [0, 0, 0, 2],
        [0, 0, 2, -1, 1],
    )


def test_ties_by_variable_stop_where_ties_by_row_cycle() -> None:
    # Pivot 3 removes x1 (variable 0) where a tie by row position removes the slack of row 1 and
    # goes round six degenerate pivots for ever. Bland's rule finds the LP unbounded after 5.
    p = row_tie_cycler()
    r = run(p)
    assert pivots(r) == [(2, 5), (0, 7), (4, 0), (1, 8), (5, 1)]
    assert r.steps[-1] == Step(3, None)
    assert r.outcome == Unbounded(t(["0", "0", "1/3", "0", "2/3"]), t(["0", "0", "1/4", "1", "1"]))
    assert naive.ray_unbounded(p, r.outcome.x, r.outcome.ray)


def largest_coefficient_cycler() -> Problem:
    """Vanderbei's example (*Linear Programming*, 5th ed., pp. 29–30): with the largest
    coefficient entering it cycles through six degenerate pivots. maximize x1 − 2x2 − 2x4 subject
    to x1/2 − 7x2/2 − 2x3 + 4x4 ≤ 0, x1/2 − x2 − x3/2 + x4/2 ≤ 0, x1 ≤ 1."""
    return Problem([t(["1/2", "-7/2", "-2", "4"]), t(["1/2", "-1", "-1/2", "1/2"]),
                    f([1, 0, 0, 0])], f([0, 0, 1]), f([1, -2, 0, -2]))


def test_the_lowest_index_enters_where_the_largest_coefficient_cycles() -> None:
    # The first five pivots are the cycle's; at the sixth the largest coefficient would let the
    # second slack in and return to the start, where Bland's rule lets x1 in.
    p = largest_coefficient_cycler()
    r = run(p)
    assert pivots(r) == [(0, 4), (1, 5), (2, 0), (3, 1), (4, 2), (0, 3), (2, 6)]
    assert r.outcome == Optimal(f([1, 0, 1, 0]), f([0, 0, 1]), Fraction(1), [4, 0, 2])


def test_a_degenerate_pivot_keeps_the_value() -> None:
    # Lean: `ValueNeverDecreases`. In the cycler every pivot but the last is degenerate.
    r = run(largest_coefficient_cycler())
    for s in r.states[1:-1]:
        assert (s.prev, s.value()) == (Fraction(0), Fraction(0))
    assert (r.states[-1].prev, r.states[-1].value()) == (Fraction(0), Fraction(1))


# ---------------------------------------------------------------------------------------------
# The pieces, each failing alone.
# ---------------------------------------------------------------------------------------------


def pieces(s: State) -> list[bool]:
    return [s.is_basic_feasible(), s.is_equivalent_to_problem(), s.is_value_never_decreases(),
            s.is_well_formed()]


def test_a_raised_previous_value_breaks_only_invariant_3() -> None:
    # Lean: `ValueNeverDecreases`
    broken = replace(started(roastery()), prev=Fraction(1))
    assert pieces(broken) == [True, True, False, True]
    assert broken.check_valid() == "invariant 3 (value_never_decreases)"
    assert not broken.is_valid()


def test_a_changed_right_hand_side_breaks_only_invariant_2() -> None:
    # Lean: `EquivalentToProblem`. After pivot 1 the a row reads 4; 5 is no weighting of the
    # starting rows.
    s = started(roastery())
    s.step()
    broken = copy(s)
    broken.tableau[1][4] = Fraction(5)
    assert pieces(broken) == [True, False, True, True]
    assert broken.check_valid() == "invariant 2 (equivalent_to_problem)"


def test_a_pivot_off_the_least_ratio_breaks_only_invariant_1() -> None:
    # Lean: `BasicFeasible`. a enters on s2's row (ratio 17/3) instead of s1's (ratio 4): the
    # tableau is still a weighting of the start, but s1's right-hand side turns negative.
    p = roastery()
    tableau = [t(["0", "10/3", "0", "7/3", "119/3"]), t(["0", "-5/3", "1", "-2/3", "-10/3"]),
               t(["1", "4/3", "0", "1/3", "17/3"])]
    broken = State(p, [2, 0], tableau, Fraction(0))
    assert pieces(broken) == [False, True, True, True]
    assert broken.check_valid() == "invariant 1 (basic_feasible)"


def test_a_basis_that_repeats_or_misses_breaks_invariant_1() -> None:
    # Lean: `BasicFeasible`
    s = started(roastery())
    for basis in ([2, 2], [2, 4], [0, 3]):
        broken = replace(copy(s), basis=basis)
        assert broken.check_valid() == "invariant 1 (basic_feasible)"


def test_a_basis_naming_the_right_hand_side_breaks_invariant_1() -> None:
    # Lean: `BasicFeasible`. Maximize 0 subject to x ≤ 1: the right-hand side's column, number 2,
    # reads (0; 1), a unit column, but it is no variable.
    s = started(Problem([f([1])], f([1]), f([0])))
    broken = replace(copy(s), basis=[2])
    assert not broken.is_basic_feasible()
    assert broken.check_valid() == "invariant 1 (basic_feasible)"


def test_a_basis_too_long_or_a_tableau_too_long_breaks_only_well_formed() -> None:
    # Lean: `WellFormed`
    s = started(roastery())
    long_basis = replace(copy(s), basis=[2, 3, 0])
    long_tableau = copy(s)
    long_tableau.tableau[-1].append(Fraction(7))
    for broken in (long_basis, long_tableau):
        assert pieces(broken) == [True, True, True, False]
        assert broken.check_valid() == "not in the box (well_formed)"


def test_a_tableau_too_short_is_judged_without_failing() -> None:
    s = started(roastery())
    short = State(s.problem, [], [s.tableau[0]], Fraction(0))
    assert short.check_valid() == "invariant 1 (basic_feasible)"
    assert short.point() == f([0, 0])
    assert short.prices() == f([0, 0])


# ---------------------------------------------------------------------------------------------
# Random small problems.
# ---------------------------------------------------------------------------------------------


def half(lo: int, hi: int) -> st.SearchStrategy[Fraction]:
    return st.builds(Fraction, st.integers(lo, hi), st.just(2))


@st.composite
def lps(draw: st.DrawFn, lowest: int) -> Problem:
    """A random problem of 1 to 4 constraints and 1 to 4 variables, entries halves of small
    integers, right-hand sides from `lowest` up."""
    m, n = draw(st.integers(1, 4)), draw(st.integers(1, 4))
    rows = [draw(st.lists(half(-6, 6), min_size=n, max_size=n)) for _ in range(m)]
    b = draw(st.lists(half(lowest, 8), min_size=m, max_size=m))
    return Problem(rows, b, draw(st.lists(half(-6, 6), min_size=n, max_size=n)))


@settings(deadline=None)
@given(lps(0))
def test_every_state_is_valid_and_every_answer_holds(p: Problem) -> None:
    # Lean: `Ops.CertifiedOptimum`, `Ops.RayUnbounded`, `Ops.startValid`, `Ops.stepKeeps`
    r = run(p)
    count = len(pivots(r))
    assert count <= bases(p)
    assert simplex_with_pivots(p) == (r.outcome, count)
    dual_has_a_vertex = bool(naive.vertices(naive.dual(p)))
    match r.outcome:
        case Optimal(x, y, value, basis):
            assert basis == r.states[-1].basis
            assert naive.value(p, x) == value
            assert naive.best_value(p) == value
            assert check(Certificate(p, x, y)) == Verdict(None)
            assert dual_has_a_vertex
        case Unbounded(x, ray):
            assert naive.ray_unbounded(p, x, ray)
            assert not dual_has_a_vertex
        case InfeasibleOrigin():
            raise AssertionError("the origin is feasible")


@given(lps(-4))
def test_a_negative_right_hand_side_is_reported_exactly(p: Problem) -> None:
    # Lean: `Ops.ReportsInfeasibleOrigin`
    negative = [i for i in range(len(p.A)) if p.b[i] < 0]
    s = State.start(p)
    if isinstance(s, list):
        assert s
        assert s == negative
    else:
        assert not negative
        assert s.check_valid() is None
