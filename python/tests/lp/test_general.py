# SPDX-License-Identifier: Apache-2.0
"""The generalized simplex method: the chapter's orders and the roastery's dual, every way out, the
choices by variable index on a permuted basis, the cyclers and their duals, and on random small
problems every answer certified and checked against the vertex oracle, with every tableau
equivalent to the problem. A seeded sweep draws the same problems as the Rust's and must reach the
same counts of exits and pivots per rule. The same tests as the Rust's, one for one, and beside
them numbers beyond 128 bits, which the Rust refuses."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from math import comb

from hypothesis import given, settings
from hypothesis import strategies as st

from algodesign._rng import SplitMix64
from algodesign.lp import (
    Certificate,
    Infeasible,
    Optimal,
    Problem,
    Unbounded,
    Verdict,
    check,
    check_farkas,
    check_ray,
    naive,
)
from algodesign.lp.general import (
    RULES,
    Outcome,
    Run,
    Trace,
    _dual_entering,
    _lowest_negative_in_row,
    _lowest_negative_row,
    _start,
    solve,
    solve_with_trace,
)
from algodesign.lp.simplex import State, simplex


def f(values: list[int]) -> list[Fraction]:
    """Integers as fractions."""
    return [Fraction(v) for v in values]


def t(values: list[str]) -> list[Fraction]:
    """Fractions from their text, `"1/2"`."""
    return [Fraction(v) for v in values]


def problem(rows: list[list[int]], b: list[int], c: list[int]) -> Problem:
    """The problem with integer rows, right-hand sides and objective."""
    return Problem([f(r) for r in rows], f(b), f(c))


def roastery() -> Problem:
    """The chapter's roastery: maximize 7a + 6b subject to 2a + b ≤ 8, 3a + 4b ≤ 17."""
    return problem([[2, 1], [3, 4]], [8, 17], [7, 6])


def roastery_and(row: list[int], rhs: Fraction) -> Problem:
    """The roastery with one more constraint, `row · x ≤ rhs`."""
    return Problem([f([2, 1]), f([3, 4]), f(row)], [Fraction(8), Fraction(17), rhs], f([7, 6]))


def bases(p: Problem) -> int:
    """The number of bases, `C(n + m, m)`."""
    return comb(len(p.c) + len(p.A), len(p.A))


def sound(s: State) -> bool:
    """Whether the tableau is equivalent to the problem, and each basic column the unit column of
    its row (the simplex method's own checks, which hold on any tableau a pivot reaches)."""
    m = len(s.problem.A)
    unit = all(s.entry(r, v) == (1 if r == i + 1 else 0)
               for i, v in enumerate(s.basis) for r in range(m + 1))
    return s.is_equivalent_to_problem() and unit


def run(p: Problem) -> tuple[Outcome, Trace, str]:
    """A run one step at a time, every tableau checked: equivalent to the problem, and once every
    right-hand side (or, after the criss-cross pivots, every objective-row entry) is non-negative,
    so it stays. More pivots than twice the bases fails the test instead of hanging. Also how the
    run ended."""
    r = Run(_start(p))
    cap = 2 * bases(p)
    primal = dual = False
    while True:
        assert sound(r.state), r.trace.rules
        now_primal = _lowest_negative_row(r.state) is None
        now_dual = r.state.entering() is None and not r.crossing
        assert now_primal or not primal, "a primal feasible tableau lost it"
        assert now_dual or not dual, "a dual feasible tableau lost it"
        primal, dual = now_primal, now_dual
        crossing = now_primal is False and (r.crossing or r.state.entering() is not None)
        outcome = r.step()
        if outcome is not None:
            match outcome:
                case Optimal():
                    exit_ = "optimal"
                case Unbounded():
                    exit_ = "unbounded primal"
                case Infeasible():
                    exit_ = "infeasible criss-cross" if crossing else "infeasible dual"
            return outcome, r.trace, exit_
        assert r.trace.pivots() <= cap, "more pivots than twice the bases"


def certified(p: Problem, outcome: Outcome) -> None:
    """Every certificate checked, and the kind of answer the oracle's: no vertex means infeasible,
    a vertex but no dual vertex means unbounded."""
    feasible = bool(naive.vertices(p))
    dual_feasible = bool(naive.vertices(naive.dual(p)))
    match outcome:
        case Optimal(x, y, value, _):
            assert feasible and dual_feasible
            assert naive.value(p, x) == value
            assert naive.best_value(p) == value
            assert check(Certificate(p, x, y)) == Verdict(None)
        case Unbounded(x, ray):
            assert feasible and not dual_feasible
            assert check_ray(p, x, ray)
            assert naive.ray_unbounded(p, x, ray)
        case Infeasible(y):
            assert not feasible
            assert check_farkas(p, y)
            assert naive.farkas(p, y)


# ---------------------------------------------------------------------------------------------
# The chapter's problems.
# ---------------------------------------------------------------------------------------------


def test_the_roastery_is_the_box_simplexs_run() -> None:
    p = roastery()
    outcome, trace, _ = run(p)
    assert trace.rules == ["primal", "primal"]
    assert outcome == simplex(p)
    certified(p, outcome)


def test_the_wholesalers_order_ends_at_three_and_a_half_one() -> None:
    # At the origin the order a ≥ 3.5 is broken and the objective row has negative entries, so
    # the run starts with criss-cross: the order's slack leaves and a enters, and one primal pivot
    # reaches the optimum of the chapter's dual pivot.
    p = roastery_and([-1, 0], Fraction(-7, 2))
    outcome, trace, exit_ = run(p)
    assert trace.rules == ["criss-cross", "primal"]
    assert exit_ == "optimal"
    assert outcome == Optimal(t(["7/2", "1"]), f([6, 0, 5]), Fraction(61, 2), [1, 3, 0])
    certified(p, outcome)


def test_the_monday_order_takes_one_criss_cross_pivot_then_two_primal() -> None:
    # a ≥ 2: the order's slack s3 leaves and a enters, at (2, 0), the objective row carried along
    # as z - 6 x2 - 7 s3 = 14; two primal pivots then reach (3, 2) with z = 33.
    p = roastery_and([-1, 0], Fraction(-2))
    r = Run(_start(p))
    assert r.step() is None
    assert r.trace.rules == ["criss-cross"]
    assert (r.state.point(), r.state.basis) == (f([2, 0]), [2, 3, 0])
    assert [r.state.entry(0, k) for k in range(6)] == f([0, -6, 0, 0, -7, 14])
    outcome, trace, exit_ = run(p)
    assert trace.rules == ["criss-cross", "primal", "primal"]
    assert exit_ == "optimal"
    assert isinstance(outcome, Optimal)
    assert (outcome.x, outcome.value) == (f([3, 2]), Fraction(33))
    certified(p, outcome)


def test_an_order_of_five_ends_at_the_chapters_row() -> None:
    # a ≥ 5: one criss-cross pivot lets a in for the order's slack, and the first bean's row reads
    # x2 + s1 + 2 s3 = -2, with no negative entry: the weights (1, 0, 2).
    p = roastery_and([-1, 0], Fraction(-5))
    outcome, trace, exit_ = run(p)
    assert trace.rules == ["criss-cross"]
    assert exit_ == "infeasible criss-cross"
    assert outcome == Infeasible(f([1, 0, 2]))
    certified(p, outcome)


def test_six_batches_in_all_are_proved_infeasible() -> None:
    # a + b ≥ 6: the beans allow at most 5. Two criss-cross pivots find the weights (1, 1, 5).
    p = roastery_and([-1, -1], Fraction(-6))
    outcome, trace, _ = run(p)
    assert outcome == Infeasible(f([1, 1, 5]))
    assert trace.rules == ["criss-cross", "criss-cross"]
    certified(p, outcome)


def test_the_criss_cross_pivots_go_on_until_every_right_hand_side_is_non_negative() -> None:
    # maximize a - 4b subject to 2a - 2b ≤ -4 and -2a + b ≤ 0. After the first criss-cross pivot
    # the objective row has no negative entry while a right-hand side is still negative; the
    # criss-cross pivots do not consult the objective row, so the next pivot is criss-cross too,
    # not a dual pivot.
    p = problem([[2, -2], [-2, 1]], [-4, 0], [1, -4])
    r = Run(_start(p))
    assert r.step() is None
    assert r.state.entering() is None and _lowest_negative_row(r.state) is not None
    outcome, trace, exit_ = run(p)
    assert trace.rules == ["criss-cross", "criss-cross"]
    assert exit_ == "optimal"
    assert outcome == Optimal(f([2, 4]), t(["7/2", "3"]), Fraction(-14), [1, 0])
    certified(p, outcome)


def test_the_roasterys_dual_is_solved_by_dual_pivots() -> None:
    # The dual of the roastery in standard form: maximize -8y1 - 17y2 subject to -2y1 - 3y2 ≤ -7,
    # -y1 - 4y2 ≤ -6. The objective row starts non-negative, so every pivot is a dual pivot.
    p = naive.dual(roastery())
    outcome, trace, _ = run(p)
    assert trace.rules == ["dual", "dual"]
    assert isinstance(outcome, Optimal)
    assert (outcome.x, outcome.y, outcome.value) == (f([2, 1]), f([3, 2]), Fraction(-33))
    certified(p, outcome)


def test_a_column_with_no_positive_entry_in_a_primal_pivot_gives_a_ray() -> None:
    # maximize a + b subject to a - b ≤ 1, as the box simplex finds it.
    p = problem([[1, -1]], [1], [1, 1])
    outcome, trace, exit_ = run(p)
    assert (trace.rules, exit_) == (["primal"], "unbounded primal")
    assert outcome == Unbounded(f([1, 0]), f([1, 1]))
    certified(p, outcome)


def test_a_criss_cross_pivot_then_a_ray() -> None:
    # maximize a subject to -a ≤ -1: the criss-cross pivot lets a in at a = 1, and a's slack's
    # column then has no positive entry: a ray.
    p = problem([[-1]], [-1], [1])
    outcome, trace, exit_ = run(p)
    assert trace.rules == ["criss-cross"]
    assert exit_ == "unbounded primal"
    assert outcome == Unbounded(f([1]), f([1]))
    certified(p, outcome)


def test_a_criss_cross_row_can_prove_infeasibility() -> None:
    # maximize a subject to b ≥ 1 and b ≤ 0: b enters, and the second row reads s1 + s2 = -1 with
    # no negative entry.
    p = problem([[0, -1], [0, 1]], [-1, 0], [1, 0])
    outcome, trace, exit_ = run(p)
    assert trace.rules == ["criss-cross"]
    assert exit_ == "infeasible criss-cross"
    assert outcome == Infeasible(f([1, 1]))
    certified(p, outcome)


def test_no_variables_or_no_constraints() -> None:
    # No variables: a negative right-hand side is its own proof, the weight 1 on its row.
    p = problem([[], []], [3, -1], [])
    assert solve(p) == Infeasible(f([0, 1]))
    certified(p, solve(p))
    p = problem([[], []], [3, 0], [])
    certified(p, solve(p))
    # No constraints: unbounded along the first variable with a positive coefficient, or optimal
    # at the origin.
    p = problem([], [], [-1, 2])
    assert solve(p) == Unbounded(f([0, 0]), f([0, 1]))
    p = problem([], [], [-1, 0])
    certified(p, solve(p))


def test_numbers_beyond_128_bits_stay_exact() -> None:
    # The Rust's quotient too large: -a/K ≤ -K with K about 2^126. The Python's Fraction answers.
    k = (2**127 - 1) // 2
    p = Problem([[Fraction(-1, k)]], [Fraction(-k)], f([-1]))
    outcome = solve(p)
    assert outcome == Optimal([Fraction(k * k)], [Fraction(k)], Fraction(-k * k), [0])
    certified(p, outcome)


def test_a_problem_in_ints_is_solved_in_fractions() -> None:
    p = Problem([[2, 1], [3, 4], [-1, 0]], [8, 17, -5], [7, 6])  # type: ignore[list-item]
    outcome = solve(p)
    assert isinstance(outcome, Infeasible)
    assert all(type(v) is Fraction for v in outcome.y)


# ---------------------------------------------------------------------------------------------
# The rules choose by variable index, never by row.
# ---------------------------------------------------------------------------------------------


def tableau(basis: list[int], rows: list[list[int]]) -> State:
    """A tableau of one objective row and three constraint rows over two decision variables and
    three slacks, with the basis given: the rows need not be equivalent to a problem here."""
    p = Problem([[0, 0]] * 3, [0] * 3, [0, 0])  # type: ignore[list-item]
    return State(p, basis, [f(r) for r in rows], Fraction(0))


def test_the_lowest_basic_variable_leaves_not_the_first_row() -> None:
    # Rows 1 and 3 have negative values; row 3's basic variable, x1 (variable 0), is lower than
    # row 1's, s1 (variable 2).
    s = tableau([2, 3, 0], [[0, 1, 0, 0, 1, 0], [0, -1, 1, 0, 1, -2], [0, 1, 0, 1, 0, 4],
                            [1, -1, 0, 0, 1, -1]])
    assert _lowest_negative_row(s) == 2
    assert s.leaving_row(1) == 1


def test_a_tie_in_the_dual_ratio_goes_to_the_lowest_index() -> None:
    # Row 1: x2 and s3 tie at ratio 1; x2 (variable 1) enters.
    s = tableau([2, 3, 0], [[0, 2, 0, 0, 1, 0], [0, -2, 1, 0, -1, -2], [0, 1, 0, 1, 0, 4],
                            [1, 1, 0, 0, 1, 1]])
    assert _dual_entering(s, 0) == 1
    assert _lowest_negative_in_row(s, 0) == 1


def test_a_tie_in_the_primal_ratio_goes_to_the_lowest_basic_variable() -> None:
    # Column x2: rows 1 (s1, ratio 2) and 3 (x1, ratio 2) tie; x1's row leaves.
    s = tableau([2, 3, 0], [[0, -1, 0, 0, 1, 0], [0, 1, 1, 0, 0, 2], [0, -1, 0, 1, 0, 4],
                            [1, 2, 0, 0, 1, 4]])
    assert s.leaving_row(1) == 2


# ---------------------------------------------------------------------------------------------
# Degenerate problems.
# ---------------------------------------------------------------------------------------------


def row_tie_cycler() -> Problem:
    """The LP on which ties by row position cycle (the box simplex's tests)."""
    return problem([[-2, 4, 3, 0, -3], [-4, 0, -1, 1, -2], [-1, 2, 4, 1, -2], [3, 4, 0, -3, 3]],
                   [0, 0, 0, 2], [0, 0, 2, -1, 1])


def largest_coefficient_cycler() -> Problem:
    """Vanderbei's example on which the largest coefficient cycles (*Linear Programming*, 5th ed.,
    pp. 29–30)."""
    rows = [t(["1/2", "-7/2", "-2", "4"]), t(["1/2", "-1", "-1/2", "1/2"]), f([1, 0, 0, 0])]
    return Problem(rows, f([0, 0, 1]), f([1, -2, 0, -2]))


def test_the_cyclers_and_their_duals_finish() -> None:
    # The cyclers start primal feasible; their duals start dual feasible and degenerate.
    for p in [row_tie_cycler(), largest_coefficient_cycler()]:
        for q in [naive.dual(p), p]:
            outcome, _, _ = run(q)
            certified(q, outcome)


# ---------------------------------------------------------------------------------------------
# Random problems.
# ---------------------------------------------------------------------------------------------


def half(lo: int, hi: int) -> st.SearchStrategy[Fraction]:
    return st.builds(Fraction, st.integers(lo, hi), st.just(2))


@st.composite
def lps(draw: st.DrawFn) -> Problem:
    """A random problem of 0 to 4 constraints and 0 to 4 variables, every entry a half of a small
    integer of either sign."""
    m, n = draw(st.integers(0, 4)), draw(st.integers(0, 4))
    rows = [draw(st.lists(half(-6, 6), min_size=n, max_size=n)) for _ in range(m)]
    b = draw(st.lists(half(-8, 8), min_size=m, max_size=m))
    return Problem(rows, b, draw(st.lists(half(-6, 6), min_size=n, max_size=n)))


@settings(deadline=None)
@given(lps())
def test_every_answer_is_certified_and_the_oracles(p: Problem) -> None:
    outcome, trace, _ = run(p)
    certified(p, outcome)
    assert solve_with_trace(p) == (outcome, trace)


def sweep_problem(k: int) -> Problem:
    """The sweep's problem number `k`: 0 to 4 constraints and variables, coefficients in -3..=3,
    right-hand sides and objective coefficients in -4..=4, from SplitMix64 seeded with `k`. The
    Rust's sweep draws the same problems."""
    r = SplitMix64(k)

    def draw(lo: int, hi: int) -> Fraction:
        return Fraction(lo + r.next_u64() % (hi - lo + 1))

    m, n = int(draw(0, 4)), int(draw(0, 4))
    rows = [[draw(-3, 3) for _ in range(n)] for _ in range(m)]
    b = [draw(-4, 4) for _ in range(m)]
    c = [draw(-4, 4) for _ in range(n)]
    return Problem(rows, b, c)


SWEEP = 4000

# The ways out, in the order of the Rust's `Exit`.
EXITS = ("optimal", "unbounded primal", "infeasible dual", "infeasible criss-cross")


def test_the_sweep_reaches_every_exit_and_counts_every_rule() -> None:
    # Every way out is reached, and the counts are the Rust's to the last pivot: the same
    # problems, the same answers, the same rules. The digest folds each problem's way out and
    # the rule of each of its pivots, in order, into 64-bit FNV-1a, so the Rust's equal digest
    # means the same path on every problem, not only the same totals.
    exits: Counter[str] = Counter()
    rules: Counter[str] = Counter()
    digest = 0xCBF29CE484222325

    def fold(c: int) -> None:
        nonlocal digest
        digest = ((digest ^ c) * 0x100000001B3) & (2**64 - 1)

    for k in range(SWEEP):
        p = sweep_problem(k)
        outcome, trace, exit_ = run(p)
        certified(p, outcome)
        fold(255)
        fold(EXITS.index(exit_))
        for rule in trace.rules:
            fold(RULES.index(rule))
        exits[exit_] += 1
        rules.update(trace.rules)
    assert exits == {
        "optimal": 1270, "unbounded primal": 1299, "infeasible dual": 825,
        "infeasible criss-cross": 606,
    }
    assert [rules[r] for r in RULES] == [765, 428, 1430]
    assert digest == 2_104_384_431_055_916_900
