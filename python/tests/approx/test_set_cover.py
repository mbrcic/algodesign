# SPDX-License-Identifier: Apache-2.0
"""Greedy set cover: the fresh instance step by step, with its tie; the star; an element in no set;
negative costs; each piece of the state failing alone; a chosen set outside the instance; and on
random small instances every state valid, every cover within H(d) of the brute-force optimum, and
every set's prices within H(|S|) of its cost. The same tests as the Rust's, one for one, except:
the Rust also checks a cost per element too large for its fraction and its lazy queue against the
plain loop, which have no Python twin, and its state cannot hold a chosen set outside the
instance."""

from __future__ import annotations

from fractions import Fraction

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from algodesign.approx import Instance, greedy_set_cover, greedy_set_cover_with_comparisons, naive
from algodesign.approx.set_cover import State, Step


def fractions(values: list[int]) -> list[Fraction]:
    return [Fraction(v) for v in values]


def fresh() -> Instance:
    """Seven elements, five sets; the third step ties at 5 per element between sets 0 and 4."""
    return Instance(7, [{3, 6}, {0, 1, 5}, {0, 4, 5}, {1, 2}, {4, 5, 6}],
                    fractions([10, 11, 4, 8, 5]))


def star() -> Instance:
    """The vertex cover of a star as a set cover: the centre (set 0) on every edge, leaf `e + 1` on
    edge `e`."""
    return Instance(6, [set(range(6))] + [{e} for e in range(6)],
                    fractions([61, 60, 30, 20, 15, 12, 10]))


def run(instance: Instance) -> tuple[list[Step], State]:
    """The method one step at a time, every state valid; the steps and the last state."""
    state = State.start(instance)
    steps: list[Step] = []
    while True:
        assert state.check_valid() is None, steps
        step = state.step()
        steps.append(step)
        if step.taken is None:
            return steps, state
        assert len(steps) <= len(instance.sets), "more steps than sets"


def test_fresh_instance_takes_sets_2_3_0_with_the_tie_to_the_lowest_index() -> None:
    steps, state = run(fresh())
    assert steps == [Step(2, 5), Step(3, 4), Step(0, 3), Step(None, 0)]
    third = Fraction(4, 3)
    expected = [third, Fraction(4), Fraction(4), Fraction(5), third, third, Fraction(5)]
    assert [state.prices[e] for e in range(7)] == expected
    cover, compared = greedy_set_cover_with_comparisons(fresh())
    assert (cover.chosen, cover.prices, cover.cost, compared) == ([2, 3, 0], expected, Fraction(22), 12)
    assert naive.optimal_cover(fresh()) == (Fraction(22), [0, 2, 3])


def test_star_takes_the_six_leaves_cheapest_first_within_the_bound() -> None:
    cover = greedy_set_cover(star())
    assert (cover.chosen, cover.cost) == ([6, 5, 4, 3, 2, 1], Fraction(147))
    assert naive.optimal_cover(star()) == (Fraction(61), [0])
    assert naive.harmonic(6) * 61 == Fraction(2989, 20) >= cover.cost


def test_an_element_in_no_set_is_reported_lowest_first() -> None:
    lonely = Instance(5, [{0, 1}, {3}], fractions([1, 1]))
    with pytest.raises(ValueError, match="element 2 lies in no set"):
        State.start(lonely)
    with pytest.raises(ValueError, match="element 2 lies in no set"):
        greedy_set_cover(lonely)


def test_with_negative_costs_the_method_runs_and_the_bound_fails() -> None:
    cover = greedy_set_cover(Instance(2, [{0, 1}, {0, 1}], fractions([-2, -3])))
    assert (cover.chosen, cover.cost) == ([1], Fraction(-3))
    assert cover.cost > naive.harmonic(2) * -5


def test_skewed_prices_break_invariant_1_alone() -> None:
    instance = Instance(2, [{0, 1}, {0}], [Fraction(2), Fraction(6, 5)])
    state = State(instance, [0], {0: Fraction(2), 1: Fraction(0)})
    assert not state.is_prices_sum_to_cost() and state.is_most_cost_effective()
    assert state.check_valid() == "invariant 1 (prices_sum_to_cost)"


def test_each_piece_has_a_state_that_breaks_it_alone() -> None:
    third = Fraction(4, 3)
    honest = {0: third, 4: third, 5: third}
    assert State(fresh(), [2], dict(honest)).check_valid() is None
    missing = State(fresh(), [2], {4: third, 5: third})
    assert missing.check_valid() == "invariant 1 (prices_sum_to_cost)"
    assert missing.is_most_cost_effective()
    first = State(fresh(), [0], {3: Fraction(5), 6: Fraction(5)})
    assert first.check_valid() == "invariant 2 (most_cost_effective)"
    assert first.is_prices_sum_to_cost()
    split = State(fresh(), [2], {0: Fraction(2), 4: Fraction(2, 3), 5: third})
    assert split.check_valid() == "invariant 1 (prices_sum_to_cost)"
    assert split.is_most_cost_effective()


def test_a_chosen_set_outside_the_instance_fails_both_pieces_with_no_error() -> None:
    instance = Instance(2, [{0, 1}, {0}], fractions([2, 1]))
    for chosen in ([5], [-1], [0, 2]):
        state = State(instance, chosen, {0: Fraction(1), 1: Fraction(1)})
        assert not state.is_prices_sum_to_cost() and not state.is_most_cost_effective()
        assert state.check_valid() == "invariant 1 (prices_sum_to_cost)"

def test_instances_refuse_a_missing_cost_and_an_element_out_of_range() -> None:
    with pytest.raises(ValueError, match="1 costs for 2 sets"):
        Instance(2, [{0}, {1}], fractions([1]))
    with pytest.raises(ValueError, match="set 1 names element 2"):
        Instance(2, [{0}, {2}], fractions([1, 1]))
    # The number of elements is a natural number, as in the Lean and the Rust.
    with pytest.raises(ValueError, match="the number of elements is below 0"):
        Instance(-1, [], [])


def test_no_elements_needs_no_set() -> None:
    steps, _ = run(Instance(0, [set(), set()], fractions([1, 2])))
    assert steps == [Step(None, 0)]
    assert greedy_set_cover(Instance(0, [set(), set()], fractions([1, 2]))).chosen == []


@st.composite
def instances(draw: st.DrawFn, holes: bool = False) -> Instance:
    """Up to 6 elements and 7 sets, costs halves from 0 to 10, each element placed in one set at
    least unless `holes` is set."""
    n = draw(st.integers(0, 6))
    m = draw(st.integers(1, 7))
    sets = [set(draw(st.lists(st.integers(0, n - 1), max_size=n))) if n else set()
            for _ in range(m)]
    if not holes:
        for e in range(n):
            sets[draw(st.integers(0, m - 1))].add(e)
    costs = [Fraction(draw(st.integers(0, 20)), 2) for _ in range(m)]
    return Instance(n, sets, costs)


@settings(max_examples=150, deadline=None)
@given(instances())
def test_every_run_is_valid_and_within_the_bound(instance: Instance) -> None:
    steps, state = run(instance)
    m = len(instance.sets)
    for k, step in enumerate(steps[:-1]):
        assert step.compared == m - k
    cover = greedy_set_cover(instance)
    assert cover.chosen == state.chosen
    assert sum(cover.prices, Fraction(0)) == cover.cost
    h = naive.harmonic(max((len(s) for s in instance.sets), default=0))
    best = naive.optimal_cover(instance)
    assert best is not None
    assert cover.cost <= h * best[0]
    for j, s in enumerate(instance.sets):
        assert sum((cover.prices[e] for e in s), Fraction(0)) <= h * instance.costs[j]


@settings(max_examples=150, deadline=None)
@given(instances(holes=True))
def test_the_start_refuses_exactly_the_lowest_element_in_no_set(instance: Instance) -> None:
    lonely = [e for e in range(instance.n) if not any(e in s for s in instance.sets)]
    if lonely:
        with pytest.raises(ValueError, match=f"element {lonely[0]} lies in no set"):
            State.start(instance)
    else:
        assert State.start(instance).chosen == []
