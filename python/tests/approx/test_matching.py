# SPDX-License-Identifier: Apache-2.0
"""The minimum-weight perfect matching: an odd number of points refused; an inner blossom unpacked
between two augmentations; on random tables of up to 14 points, many of them tied and not metric,
the matching a perfect matching of least total; and on random complete graphs of 20 to 200 points
the total NetworkX's `min_weight_matching` finds. The same tests as the Rust's, one for one (the
Rust also checks the matching's duals against the dual certificate, and NetworkX is the Python's
alone)."""

from __future__ import annotations

import math

import networkx as nx  # type: ignore[import-untyped]  # the oracle ships no type hints
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from algodesign._rng import SplitMix64
from algodesign.approx import DistanceTable, naive
from algodesign.approx.matching import _Blossoms, min_weight_matching


def test_an_odd_number_of_points_is_refused() -> None:
    with pytest.raises(ValueError, match="an even number of points"):
        min_weight_matching(DistanceTable([[0, 1, 1], [1, 0, 1], [1, 1, 0]]), [0, 1, 2])


def drawn(seed: int, n: int, bound: int) -> list[list[int]]:
    """`n` points, the entries above the diagonal drawn row by row below `bound`."""
    rng = SplitMix64(seed)
    rows = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            rows[i][j] = rows[j][i] = rng.next_u64() % bound
    return rows


def test_an_inner_blossom_is_unpacked_between_two_augmentations() -> None:
    # The first of seeds 0 to 399 on six points with entries below 10 on which a blossom labeled
    # inner reaches a dual of 0 and is unpacked (the Rust's test runs the same table).
    rows = drawn(271, 6, 10)
    assert rows == [[0, 5, 1, 0, 9, 2], [5, 0, 2, 4, 5, 4], [1, 2, 0, 0, 3, 6],
                    [0, 4, 0, 0, 3, 6], [9, 5, 3, 3, 0, 5], [2, 4, 6, 6, 5, 0]]
    run = _Blossoms(rows)
    run.run()
    assert run.unpacks == 1
    assert run.mate == [5, 4, 3, 2, 1, 0]
    assert min_weight_matching(DistanceTable(rows), list(range(6))) == (
        7, [(0, 5), (1, 4), (2, 3)])
    assert naive.matching_by_subsets(DistanceTable(rows), list(range(6)))[0] == 7
    unpacked = 0
    for seed in range(400):
        other = _Blossoms(drawn(seed, 6, 10))
        other.run()
        unpacked += other.unpacks > 0
    assert unpacked == 1


def oracle_table(family: str, n: int) -> DistanceTable:
    """A seeded complete graph on `n` points: entries uniform in [0, 10⁶], points in a 1000 by
    1000 square at their Euclidean distances rounded to integers, or entries in [0, 3]."""
    rng = SplitMix64(n)
    if family == "plane":
        xy = [(rng.next_u64() % 1000, rng.next_u64() % 1000) for _ in range(n)]
        return DistanceTable([[round(math.dist(p, q)) for q in xy] for p in xy])
    return DistanceTable(drawn(n, n, 1_000_001 if family == "uniform" else 4))


@pytest.mark.parametrize("family", ["uniform", "plane", "ties"])
@pytest.mark.parametrize("n", [20, 64, 130, 200])
def test_the_total_is_networkx_min_weight_matching(family: str, n: int) -> None:
    d = oracle_table(family, n)
    points = list(range(n))
    total, pairs = min_weight_matching(d, points)
    assert sorted(v for pair in pairs for v in pair) == points
    assert all(a < b for a, b in pairs) and pairs == sorted(pairs)
    assert total == sum(d.rows[a][b] for a, b in pairs)
    graph = nx.Graph()
    graph.add_weighted_edges_from((i, j, d.rows[i][j]) for i in points for j in points if i < j)
    oracle = nx.min_weight_matching(graph)
    assert len(oracle) == n // 2 and sorted(v for edge in oracle for v in edge) == points
    assert total == sum(d.rows[a][b] for a, b in oracle)


@st.composite
def matching_tables(draw: st.DrawFn) -> DistanceTable:
    """Up to 14 points: on a line, in the plane (Manhattan distances), with entries in [20, 40]
    (all metric), or with entries from 0 to a small bound (not always metric, and full of
    ties)."""
    n = 2 * draw(st.integers(1, 7))
    shape = draw(st.integers(0, 3))
    if shape < 2:
        x = draw(st.lists(st.integers(0, 40), min_size=n, max_size=n))
        y = draw(st.lists(st.integers(0, 40 * (shape == 1)), min_size=n, max_size=n))
        return DistanceTable([[abs(x[i] - x[j]) + abs(y[i] - y[j]) for j in range(n)]
                              for i in range(n)])
    low, high = (20, 40) if shape == 2 else (0, draw(st.integers(1, 3)))
    raw = draw(st.lists(st.integers(low, high), min_size=n * n, max_size=n * n))
    return DistanceTable([[0 if i == j else raw[min(i, j) * n + max(i, j)] for j in range(n)]
                          for i in range(n)])


@settings(max_examples=300, deadline=None)
@given(matching_tables())
def test_the_matching_is_a_least_perfect_matching(d: DistanceTable) -> None:
    points = list(range(d.n))
    total, pairs = min_weight_matching(d, points)
    assert sorted(v for pair in pairs for v in pair) == points
    assert all(a < b for a, b in pairs) and pairs == sorted(pairs)
    assert total == sum(d.rows[a][b] for a, b in pairs)
    assert total == naive.matching_by_subsets(d, points)[0]
