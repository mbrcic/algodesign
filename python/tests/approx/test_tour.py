# SPDX-License-Identifier: Apache-2.0
"""Tours of a metric: the fresh double tree, Christofides with its splice, and 2-opt with its two
steps; one and two points; tables that are no distance table, among them one with an entry that is
no integer; what is no tour; 42 and 200 points matched; a walk on odd degrees, on a loop, and on
the tree without its matching refused; and on random metric tables the walk an Euler tour, both
tree tours within their ratios of the brute-force optimum, the matching optimal, and 2-opt's answer
a local optimum no worse than its start. The matching's own tests are in `test_matching.py`. The
same tests as the Rust's, one for one (the Rust's entries are `i64`, so it needs no test for an
entry that is no integer, and it refuses odd degrees and loops in a debug build)."""

from __future__ import annotations

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from algodesign._rng import SplitMix64
from algodesign.approx import DistanceTable, christofides, double_tree, naive, two_opt
from algodesign.approx.matching import min_weight_matching
from algodesign.approx.tour import euler_tour, spanning_tree

FIVE = DistanceTable([[0, 28, 40, 23, 27], [28, 0, 36, 26, 38], [40, 36, 0, 20, 22],
                      [23, 26, 20, 0, 25], [27, 38, 22, 25, 0]])
SIX = DistanceTable([[0, 32, 37, 33, 29, 30], [32, 0, 23, 21, 20, 22], [37, 23, 0, 39, 24, 28],
                     [33, 21, 39, 0, 38, 36], [29, 20, 24, 38, 0, 27], [30, 22, 28, 36, 27, 0]])
TWO_OPT = DistanceTable([[0, 25, 33, 23, 28, 20], [25, 0, 35, 38, 39, 36],
                         [33, 35, 0, 32, 22, 40], [23, 38, 32, 0, 29, 26],
                         [28, 39, 22, 29, 0, 24], [20, 36, 40, 26, 24, 0]])


def test_fresh_double_tree_takes_edge_1_at_d_before_edge_4() -> None:
    t = double_tree(FIVE)
    assert t.tree == [(2, 3), (2, 4), (0, 3), (1, 3)]
    assert t.walk == [0, 3, 2, 4, 2, 3, 1, 3, 0]
    assert t.walk_edges == [3, 1, 2, 6, 5, 4, 8, 7]
    assert (t.tour, t.cost) == ([0, 3, 2, 4, 1, 0], 131)


def test_fresh_christofides_backs_up_to_b_and_splices_a_detour() -> None:
    t = christofides(SIX)
    assert t.tree == [(1, 4), (1, 3), (1, 5), (1, 2), (0, 4)]
    assert t.matching == [(0, 3), (2, 5)]
    assert t.walk == [0, 4, 1, 5, 2, 1, 3, 0]
    assert t.walk_edges == [5, 1, 3, 7, 4, 2, 6]
    assert (t.tour, t.cost) == ([0, 4, 1, 5, 2, 3, 0], 171)


def test_fresh_two_opt_takes_the_larger_gain_and_needs_a_second_step() -> None:
    t = two_opt(TWO_OPT, [0, 1, 2, 3, 4, 5, 0])
    assert t.moves == [(2, 4, 8), (3, 5, 2)]
    assert (t.tour, t.cost) == ([0, 1, 2, 4, 5, 3, 0], 155)


def test_one_and_two_points() -> None:
    one = DistanceTable([[0]])
    assert (double_tree(one).tour, double_tree(one).cost) == ([0, 0], 0)
    assert christofides(one).tour == [0, 0]
    two = DistanceTable([[0, 7], [7, 0]])
    assert double_tree(two).walk == [0, 1, 0]
    c = christofides(two)
    assert (c.matching, c.tour, c.cost) == ([(0, 1)], [0, 1, 0], 14)
    assert two_opt(two, [0, 1, 0]).moves == []


@pytest.mark.parametrize("rows", [[], [[0, 1], [2, 0]], [[1]], [[0, -1], [-1, 0]], [[0, 1], [1]],
                                  [[0, 1, 1], [1, 0, 1], []], [[0, 1, 2], [1, 0, 3], [2]]])
def test_a_table_that_is_no_distance_table_is_refused(rows: list[list[int]]) -> None:
    with pytest.raises(ValueError):
        DistanceTable(rows)


def test_a_short_later_row_is_named_before_any_entry_is_read() -> None:
    with pytest.raises(ValueError, match="row 2 has 0 entries for 3 points"):
        DistanceTable([[0, 1, 1], [1, 0, 1], []])


def test_an_entry_that_is_no_integer_is_named() -> None:
    # Christofides on such a table once failed deep in the matching, with no message.
    with pytest.raises(ValueError, match="row 0, column 1 is not an integer"):
        DistanceTable([[0, 1.5, 2], [1.5, 0, 1], [2, 1, 0]])  # type: ignore[list-item]
    with pytest.raises(ValueError, match="row 1, column 0 is not an integer"):
        DistanceTable([[0, 3], [3.0, 0]])  # type: ignore[list-item]


@pytest.mark.parametrize("tour", [[0, 1, 2, 3, 4], [0, 1, 1, 3, 4, 0], [0, 1, 2, 3, 9, 0]])
def test_two_opt_refuses_what_is_no_tour(tour: list[int]) -> None:
    with pytest.raises(ValueError):
        two_opt(FIVE, tour)


def test_many_odd_points_are_matched() -> None:
    # The tree is the star from point 0: its 41 leaves and the centre have odd degree. Every two
    # leaves are 2 apart, so every perfect matching on the 42 points costs 1 + 20 · 2.
    n = 42
    d = DistanceTable([[0 if i == j else 1 if 0 in (i, j) else 2 for j in range(n)]
                       for i in range(n)])
    t = christofides(d)
    assert len(t.matching) == 21
    assert t.matching[:3] == [(0, 41), (1, 40), (2, 39)]  # the Rust's pairs on these ties
    assert sum(d.rows[a][b] for a, b in t.matching) == 41
    # 200 points on a line: the least matching pairs neighbours, the first with the second.
    rng = SplitMix64(9)
    x = sorted(rng.next_u64() % 1_000_000 for _ in range(200))
    line = DistanceTable([[abs(a - b) for b in x] for a in x])
    total, pairs = min_weight_matching(line, list(range(200)))
    assert total == sum(x[i + 1] - x[i] for i in range(0, 200, 2))
    assert len(pairs) == 100


@st.composite
def metrics(draw: st.DrawFn) -> DistanceTable:
    """Points on a line with integer coordinates, or random entries in [20, 40]."""
    n = draw(st.integers(1, 8))
    if draw(st.booleans()):
        x = draw(st.lists(st.integers(0, 40), min_size=n, max_size=n))
        return DistanceTable([[abs(x[i] - x[j]) for j in range(n)] for i in range(n)])
    raw = draw(st.lists(st.integers(20, 40), min_size=n * n, max_size=n * n))
    return DistanceTable([[0 if i == j else raw[min(i, j) * n + max(i, j)] for j in range(n)]
                          for i in range(n)])


@st.composite
def even_multigraphs(draw: st.DrawFn) -> tuple[int, list[tuple[int, int]]]:
    """Closed walks from point 0, so every point has even degree."""
    n = draw(st.integers(1, 7))
    edges = []
    for walk in draw(st.lists(st.lists(st.integers(0, n - 1), min_size=1, max_size=6),
                              min_size=1, max_size=3)):
        prev = 0
        for v in [*walk, 0]:
            if v != prev:
                edges.append((min(prev, v), max(prev, v)))
            prev = v
    return n, edges


@settings(max_examples=200, deadline=None)
@given(even_multigraphs())
def test_the_walk_is_an_euler_tour(graph: tuple[int, list[tuple[int, int]]]) -> None:
    n, edges = graph
    points, numbers = euler_tour(n, edges, 0)
    assert sorted(numbers) == list(range(1, len(edges) + 1))
    assert points[0] == points[-1] == 0
    for k, a, b in zip(numbers, points, points[1:]):
        assert (a, b) in (edges[k - 1], edges[k - 1][::-1])


def test_euler_tour_refuses_odd_degrees_and_loops() -> None:
    # Points 1 and 2 have degree 1: the points [0, 1, 2] that would come back are no walk.
    with pytest.raises(ValueError, match="vertex 1 has odd degree or a loop"):
        euler_tour(4, [(2, 0), (1, 0)], 0)
    with pytest.raises(ValueError, match="vertex 1 has odd degree or a loop"):
        euler_tour(2, [(0, 1), (0, 1), (1, 1)], 0)
    # Christofides with its matching left out walks the tree alone, whose leaf 0 has degree 1.
    tree = spanning_tree(SIX)
    with pytest.raises(ValueError, match="vertex 0 has odd degree or a loop"):
        euler_tour(SIX.n, tree, 0)


def test_euler_tour_refuses_points_outside_the_graph() -> None:
    # Points 1 and 2 lie outside a graph of one point: no walk, as the Rust refuses them.
    with pytest.raises(ValueError, match=r"edge \(0, 1\) has an end outside the 1 points"):
        euler_tour(1, [(0, 1), (0, 2)], 0)
    with pytest.raises(ValueError, match="the start 1 is not one of the 1 points"):
        euler_tour(1, [], 1)


@settings(max_examples=200, deadline=None)
@given(metrics())
def test_the_tree_tours_are_within_their_ratios(d: DistanceTable) -> None:
    assert d.is_metric()
    opt, _ = naive.optimal_tour(d)
    assert sum(d.rows[a][b] for a, b in spanning_tree(d)) <= opt
    dt, ch = double_tree(d), christofides(d)
    for t in (dt, ch):
        assert sorted(t.tour[:d.n]) == list(range(d.n))
        assert t.tour[0] == t.tour[-1] == 0
        assert t.cost <= d.cost(t.walk)
        assert t.cost == d.cost(t.tour)
    assert dt.cost <= 2 * opt
    assert 2 * ch.cost <= 3 * opt
    odd = [v for v in range(d.n) if sum(v in e for e in ch.tree) % 2 == 1]
    matched = sum(d.rows[a][b] for a, b in ch.matching)
    assert matched == naive.optimal_matching(d, odd)
    assert 2 * matched <= opt


@settings(max_examples=200, deadline=None)
@given(metrics())
def test_two_opt_ends_at_a_local_optimum_no_worse_than_its_start(d: DistanceTable) -> None:
    start = double_tree(d).tour
    t = two_opt(d, start)
    assert t.cost <= d.cost(start)
    n = d.n
    for i in range(n - 1):
        for j in range(i + 2, n):
            if (i, j) != (0, n - 1):
                moved = t.tour[:i + 1] + t.tour[i + 1:j + 1][::-1] + t.tour[j + 1:n]
                assert d.cost([*moved, moved[0]]) >= t.cost
    assert d.cost(start) - sum(g for _, _, g in t.moves) == t.cost
