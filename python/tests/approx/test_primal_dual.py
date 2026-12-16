# SPDX-License-Identifier: Apache-2.0
"""Primal-dual vertex cover: the fresh instance, where one raise makes both ends tight; one edge
whose endpoints weigh 5; the star; a loop; an edge outside the vertices; no edges; a negative
weight; and on random small graphs a cover with feasible prices, every cover vertex tight, within
twice the prices' sum and twice the brute-force optimum. Primal-dual set cover: the plaza, where
the four cheapest solo zones enter before the plaza zone; the small square; the 8-street permit map;
an element in no set; a negative cost; and on random small instances a cover with feasible prices,
every chosen set tight, within `f` times the prices' sum and `f` times the brute-force optimum.
The same tests as the Rust's, one for one."""

from __future__ import annotations

from fractions import Fraction

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from algodesign.approx import (
    Instance,
    WeightedGraph,
    naive,
    primal_dual_set_cover,
    primal_dual_vertex_cover,
)


def fractions(values: list[int]) -> list[Fraction]:
    return [Fraction(v) for v in values]


def fresh() -> WeightedGraph:
    """Weights A 5, B 7, C 6, D 4, E 3, F 6; edges AE, AB, CE, AF, CF, EF, AD."""
    return WeightedGraph(fractions([5, 7, 6, 4, 3, 6]),
                         [(0, 4), (0, 1), (2, 4), (0, 5), (2, 5), (4, 5), (0, 3)])


def paid(graph: WeightedGraph, prices: list[Fraction]) -> list[Fraction]:
    """What each vertex's edges pay under the prices."""
    out = [Fraction(0)] * len(graph.weights)
    for (u, v), p in zip(graph.edges, prices, strict=True):
        out[u] += p
        if v != u:
            out[v] += p
    return out


def test_fresh_instance_covers_e_a_c_f_with_both_ends_of_cf_entering() -> None:
    answer = primal_dual_vertex_cover(fresh())
    assert answer.cover == [4, 0, 2, 5]
    assert answer.prices == fractions([3, 2, 0, 0, 6, 0, 0])
    assert answer.weight == 20


def test_one_raise_makes_both_ends_tight_and_the_bound_is_met_with_equality() -> None:
    graph = WeightedGraph(fractions([5, 5]), [(0, 1)])
    answer = primal_dual_vertex_cover(graph)
    assert (answer.cover, answer.weight) == ([0, 1], Fraction(10))
    assert naive.optimal_vertex_cover(graph)[0] == 5


def test_the_star_in_ascending_leaf_weight_costs_118_with_prices_61() -> None:
    graph = WeightedGraph(fractions([61, 60, 30, 20, 15, 12, 10]),
                          [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1)])
    answer = primal_dual_vertex_cover(graph)
    assert answer.cover == [6, 5, 4, 3, 0]
    assert answer.weight == 118
    assert answer.prices == fractions([10, 12, 15, 20, 4, 0])


def test_a_loop_raises_its_price_once_until_its_vertex_is_tight() -> None:
    answer = primal_dual_vertex_cover(WeightedGraph(fractions([3, 1]), [(0, 0), (0, 1)]))
    assert (answer.cover, answer.prices) == ([0], fractions([3, 0]))


def test_an_edge_outside_the_vertices_is_refused() -> None:
    with pytest.raises(ValueError, match="edge 1 names vertex 2"):
        WeightedGraph(fractions([1, 1]), [(0, 1), (1, 2)])


def test_no_edges_give_an_empty_cover() -> None:
    answer = primal_dual_vertex_cover(WeightedGraph(fractions([1, 2]), []))
    assert (answer.cover, answer.prices, answer.weight) == ([], [], Fraction(0))


def test_a_negative_weight_still_runs_and_its_price_is_negative() -> None:
    answer = primal_dual_vertex_cover(WeightedGraph(fractions([-2, 3]), [(0, 1)]))
    assert (answer.cover, answer.prices) == ([0], fractions([-2]))


@st.composite
def graphs(draw: st.DrawFn) -> WeightedGraph:
    n = draw(st.integers(1, 7))
    weights = [Fraction(k, 2) for k in draw(st.lists(st.integers(0, 20), min_size=n, max_size=n))]
    edges = draw(st.lists(st.tuples(st.integers(0, n - 1), st.integers(0, n - 1)), max_size=12))
    return WeightedGraph(weights, edges)


@settings(max_examples=200, deadline=None)
@given(graphs())
def test_the_cover_is_a_cover_within_twice_the_optimum_with_feasible_prices(
        graph: WeightedGraph) -> None:
    answer = primal_dual_vertex_cover(graph)
    assert all(u in answer.cover or v in answer.cover for u, v in graph.edges)
    assert len(answer.prices) == len(graph.edges)
    assert all(p >= 0 for p in answer.prices)
    spent = paid(graph, answer.prices)
    assert all(spent[v] <= graph.weights[v] for v in range(len(graph.weights)))
    assert all(spent[v] == graph.weights[v] for v in answer.cover)
    assert len(set(answer.cover)) == len(answer.cover)
    total = sum(answer.prices, Fraction(0))
    assert answer.weight <= 2 * total
    opt, _ = naive.optimal_vertex_cover(graph)
    assert total <= opt and answer.weight <= 2 * opt


def plaza() -> Instance:
    """Streets 10, 12, 15, 20, 30, 60 as elements 0 to 5; set 0 the plaza zone, all six, at 61;
    sets 1 to 6 the solo zones, one street each, at the street's number."""
    return Instance(6, [set(range(6))] + [{k} for k in range(6)],
                    fractions([61, 10, 12, 15, 20, 30, 60]))


def permits() -> Instance:
    """The 8-street permit map: streets 1 to 8 as elements 0 to 7; zones P1 to P5."""
    streets = [[1, 6, 8], [1, 3, 5], [2, 4, 5], [1, 6, 7, 8], [2, 7]]
    return Instance(8, [{s - 1 for s in zone} for zone in streets], fractions([3, 3, 10, 12, 4]))


def frequency(instance: Instance) -> int:
    return max((sum(e in s for s in instance.sets) for e in range(instance.n)), default=1)


def set_paid(instance: Instance, prices: list[Fraction]) -> list[Fraction]:
    """What each set's elements pay under the prices."""
    return [sum((prices[u] for u in s), Fraction(0)) for s in instance.sets]


def test_the_plaza_buys_four_solo_zones_then_the_plaza_for_118_with_prices_61() -> None:
    answer = primal_dual_set_cover(plaza())
    assert answer.chosen == [1, 2, 3, 4, 0]
    assert answer.prices == fractions([10, 12, 15, 20, 4, 0])
    assert (answer.cost, sum(answer.prices)) == (Fraction(118), Fraction(61))


def test_the_square_prices_its_first_street_and_buys_two_zones() -> None:
    square = Instance(3, [{0, 1}, {1, 2}, {0, 2}], fractions([1, 1, 1]))
    answer = primal_dual_set_cover(square)
    assert (answer.chosen, answer.prices, answer.cost) == ([0, 2], fractions([1, 0, 0]),
                                                           Fraction(2))


def test_the_permit_map_buys_p1_p2_p5_p3_within_f_times_the_optimum() -> None:
    instance = permits()
    answer = primal_dual_set_cover(instance)
    assert answer.chosen == [0, 1, 4, 2]
    assert answer.prices == fractions([3, 4, 0, 6, 0, 0, 0, 0])
    assert answer.cost == 20
    opt = naive.optimal_cover(instance)
    assert opt is not None and answer.cost <= frequency(instance) * opt[0]


def test_an_element_in_no_set_is_named_for_set_cover() -> None:
    with pytest.raises(ValueError, match="element 1 lies in no set"):
        primal_dual_set_cover(Instance(3, [{0}, {2}], fractions([1, 1])))


def test_a_negative_cost_still_runs_and_its_price_is_negative() -> None:
    answer = primal_dual_set_cover(Instance(1, [{0}, {0}], fractions([2, -1])))
    assert (answer.chosen, answer.prices, answer.cost) == ([1], fractions([-1]), Fraction(-1))


@st.composite
def instances(draw: st.DrawFn) -> Instance:
    """Up to 6 elements and 6 sets, costs 0 to 10 in halves; every element in some set."""
    n = draw(st.integers(0, 6))
    m = draw(st.integers(1, 6))
    sets = [set(draw(st.lists(st.integers(0, n - 1), max_size=n))) if n else set()
            for _ in range(m)]
    for e in range(n):
        if not any(e in s for s in sets):
            sets[draw(st.integers(0, m - 1))].add(e)
    costs = [Fraction(draw(st.integers(0, 20)), 2) for _ in range(m)]
    return Instance(n, sets, costs)


@settings(max_examples=200, deadline=None)
@given(instances())
def test_the_set_cover_is_a_cover_within_f_times_the_optimum_with_feasible_prices(
        instance: Instance) -> None:
    answer = primal_dual_set_cover(instance)
    assert set().union(*(instance.sets[i] for i in answer.chosen)) == set(range(instance.n))
    assert len(answer.prices) == instance.n
    assert all(p >= 0 for p in answer.prices)
    spent = set_paid(instance, answer.prices)
    assert all(spent[i] <= instance.costs[i] for i in range(len(instance.sets)))
    assert all(spent[i] == instance.costs[i] for i in answer.chosen)
    assert len(set(answer.chosen)) == len(answer.chosen)
    assert answer.cost == sum((instance.costs[i] for i in answer.chosen), Fraction(0))
    total = sum(answer.prices, Fraction(0))
    assert answer.cost <= frequency(instance) * total
    opt = naive.optimal_cover(instance)
    assert opt is not None and total <= opt[0] and answer.cost <= frequency(instance) * opt[0]
