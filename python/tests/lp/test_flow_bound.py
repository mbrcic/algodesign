# SPDX-License-Identifier: Apache-2.0
"""The min-cost flow lower bound: the fresh network's flow meets the bound 29, zero potentials
bound it by 0 only, the vehicles' potentials give the bound 10, a negative cost still bounds, the
lengths are checked; on random tiny networks the cheapest flow's potentials give its cost, any
potentials bound it, with equality exactly under complementary slackness, and with negative costs
any potentials bound the cheapest cost found by trying every flow. The same tests as the Rust's,
one for one, and beside them the numbers that are not `int`s, which the Rust's types settle."""

from __future__ import annotations

import pytest
from hypothesis import given
from hypothesis import strategies as st

from algodesign.flows import Network
from algodesign.flows.min_cost_flow import min_cost_flow
from algodesign.flows.naive import cheapest_cost
from algodesign.lp.flow_bound import FlowBound, flow_bound


def priced(n: int, arrows: list[tuple[int, int, int, int]], s: int,
           t: int) -> tuple[Network, list[int]]:
    """A network and its costs from arrows `(tail, head, capacity, cost)`."""
    network = Network(n, [(a, b) for a, b, _, _ in arrows], [c for _, _, c, _ in arrows], s, t)
    return network, [k for _, _, _, k in arrows]


# s = 0, a = 1, b = 2, t = 3; capacities 3, 3, 3, 3, 4 and costs 4, 4, 2, 4, 3.
FRESH = priced(4, [(0, 1, 3, 4), (0, 2, 3, 4), (1, 2, 3, 2), (1, 3, 3, 4), (2, 3, 4, 3)], 0, 3)

# The Flow chapter's vehicles: the source 0; the flats Juan 1, Tomás 2, Anita 3, Daniel 4; the van
# 5, the car 6; the sink 7.
VEHICLES = priced(8, [
    (0, 1, 1, 0), (0, 2, 1, 0), (0, 3, 1, 0), (0, 4, 1, 0),
    (1, 5, 1, 1), (1, 6, 1, 100), (2, 5, 1, 1), (2, 6, 1, 100),
    (3, 5, 1, 3), (3, 6, 1, 2), (4, 5, 1, 10), (4, 6, 1, 5),
    (5, 7, 3, 0), (6, 7, 1, 0),
], 0, 7)


def test_the_fresh_flow_meets_the_bound_29() -> None:
    network, cost = FRESH
    flow = [1, 3, 0, 1, 3]
    assert flow_bound(network, cost, [0, 4, 5, 8], 4, flow) == FlowBound(29, True)
    assert sum(c * x for c, x in zip(cost, flow)) == 29


def test_zero_potentials_bound_the_fresh_flow_by_0_only() -> None:
    network, cost = FRESH
    assert flow_bound(network, cost, [0] * 4, 4, [1, 3, 0, 1, 3]) == FlowBound(0, False)


def test_the_vehicles_potentials_give_the_bound_10() -> None:
    network, cost = VEHICLES
    answer = min_cost_flow(network, cost, 4)
    assert answer.potentials == [0, 5, 5, 3, 0, 6, 5, 6]
    b = flow_bound(network, cost, answer.potentials, 4, answer.flow)
    assert (b.bound, answer.cost) == (10, 10)
    assert b.complementary_slackness


def test_a_negative_cost_still_bounds() -> None:
    # s -> t directly at cost -2, or s -> a -> t at cost 1 + 1; reduced costs -4, 0, 0.
    network, cost = priced(3, [(0, 2, 1, -2), (0, 1, 1, 1), (1, 2, 1, 1)], 0, 2)
    assert flow_bound(network, cost, [0, 1, 2], 2, [1, 1, 1]) == FlowBound(0, True)


def test_lengths_are_checked() -> None:
    network, cost = FRESH
    flow = [1, 3, 0, 1, 3]
    with pytest.raises(ValueError, match="4 costs: one per arrow needed"):
        flow_bound(network, cost[:4], [0, 4, 5, 8], 4, flow)
    with pytest.raises(ValueError, match="3 potentials: one per vertex needed"):
        flow_bound(network, cost, [0, 4, 5], 4, flow)
    with pytest.raises(ValueError, match="2 amounts: one per arrow needed"):
        flow_bound(network, cost, [0, 4, 5, 8], 4, flow[:2])


def test_numbers_that_are_not_ints_are_refused() -> None:
    network, cost = FRESH
    potentials, flow = [0, 4, 5, 8], [1, 3, 0, 1, 3]
    with pytest.raises(TypeError, match=r"^amount is a float, not an int$"):
        flow_bound(network, cost, potentials, 4.0, flow)  # type: ignore[arg-type]
    with pytest.raises(TypeError, match=r"^cost\[0\] is a float, not an int$"):
        flow_bound(network, [4.5, 4, 2, 4, 3], potentials, 4, flow)  # type: ignore[list-item]
    with pytest.raises(TypeError, match=r"^potentials\[3\] is a float, not an int$"):
        flow_bound(network, cost, [0, 4, 5, float("inf")], 4, flow)  # type: ignore[list-item]
    with pytest.raises(TypeError, match=r"^flow\[1\] is a bool, not an int$"):
        flow_bound(network, cost, potentials, 4, [1, True, 0, 1, 3])


@st.composite
def tiny(draw: st.DrawFn, low: int) -> tuple[Network, list[int], int, list[int]]:
    """A tiny priced network: few arrows of capacity up to 2, so trying every flow stays quick;
    costs from `low` to 5, an amount and potentials."""
    n = draw(st.integers(2, 5))
    vertex = st.integers(0, n - 1)
    arrows = draw(st.lists(st.tuples(vertex, vertex, st.integers(0, 2), st.integers(low, 5)),
                           max_size=6))
    s = draw(vertex)
    network, cost = priced(n, arrows, s, (s + draw(st.integers(1, n - 1))) % n)
    potentials = draw(st.lists(st.integers(-8, 8), min_size=n, max_size=n))
    return network, cost, draw(st.integers(0, 5)), potentials


@given(tiny(0))
def test_the_cheapest_flows_potentials_give_its_cost(
        case: tuple[Network, list[int], int, list[int]]) -> None:
    network, cost, amount, _ = case
    answer = min_cost_flow(network, cost, amount)
    b = flow_bound(network, cost, answer.potentials, answer.value, answer.flow)
    assert b == FlowBound(answer.cost, True)


@given(tiny(0))
def test_any_potentials_bound_the_cheapest_cost(
        case: tuple[Network, list[int], int, list[int]]) -> None:
    network, cost, amount, potentials = case
    answer = min_cost_flow(network, cost, amount)
    b = flow_bound(network, cost, potentials, answer.value, answer.flow)
    assert b.bound <= answer.cost
    assert (b.bound == answer.cost) == b.complementary_slackness


@given(tiny(-5))
def test_with_negative_costs_any_potentials_bound_every_flow(
        case: tuple[Network, list[int], int, list[int]]) -> None:
    network, cost, amount, potentials = case
    best = cheapest_cost(network, cost, amount)
    if best is not None:
        b = flow_bound(network, cost, potentials, amount, [0] * len(network.arrows))
        assert b.bound <= best
