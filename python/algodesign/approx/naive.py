# SPDX-License-Identifier: Apache-2.0
"""Slow references for the tests, each correct by inspection: the harmonic number H(d), the least
cost of a cover by trying every subset of the sets, the least weight of a vertex cover by trying
every subset of the vertices, the least cost of a tour by trying every order of the points, and
the least total of a perfect matching by trying every matching, the matching the lowest point's
first least partner gives (by dynamic programming over subsets), and the best packing by trying
every subset of the items.

No Lean statements stand behind this module: it is the tests' oracle, and the Lean states the
optimum as `OptimalCover` in `lean/AlgoDesign/Approx/SetCover/Spec.lean`.
"""

from __future__ import annotations

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations

from .primal_dual import WeightedGraph
from .set_cover import Instance
from .tour import DistanceTable


def harmonic(d: int) -> Fraction:
    """H(d) = 1 + 1/2 + … + 1/d, and 0 for d = 0."""
    return sum((Fraction(1, k) for k in range(1, d + 1)), Fraction(0))


def optimal_cover(instance: Instance) -> tuple[Fraction, list[int]] | None:
    """The least cost of a cover and the first cover reaching it, trying the subsets smallest
    first; `None` when no subset covers every element."""
    best: tuple[Fraction, list[int]] | None = None
    everything = set(range(instance.n))
    for r in range(len(instance.sets) + 1):
        for subset in combinations(range(len(instance.sets)), r):
            if set().union(*(instance.sets[j] for j in subset)) >= everything:
                cost = sum((instance.costs[j] for j in subset), Fraction(0))
                if best is None or cost < best[0]:
                    best = (cost, list(subset))
    return best


def optimal_vertex_cover(graph: WeightedGraph) -> tuple[Fraction, list[int]]:
    """The least weight of a vertex cover and the first cover reaching it, trying the subsets of the
    vertices smallest first."""
    n = len(graph.weights)
    best: tuple[Fraction, list[int]] | None = None
    for r in range(n + 1):
        for subset in combinations(range(n), r):
            if all(u in subset or v in subset for u, v in graph.edges):
                weight = sum((graph.weights[x] for x in subset), Fraction(0))
                if best is None or weight < best[0]:
                    best = (weight, list(subset))
    assert best is not None  # every vertex together is a cover
    return best


def optimal_tour(d: DistanceTable) -> tuple[int, list[int]]:
    """The least cost of a tour from point 0 and the first tour reaching it, trying the orders of
    the other points in lexicographic order."""
    tours = ([0, *order, 0] for order in permutations(range(1, d.n)))
    return min((d.cost(t), t) for t in tours)


def optimal_matching(d: DistanceTable, points: list[int]) -> int:
    """The least total of a perfect matching on `points`: the first point paired with each other in
    turn."""
    if not points:
        return 0
    a, rest = points[0], points[1:]
    return min(d.rows[a][b] + optimal_matching(d, rest[:k] + rest[k + 1:])
               for k, b in enumerate(rest))


def matching_by_subsets(d: DistanceTable, points: list[int]) -> tuple[int, list[tuple[int, int]]]:
    """A minimum-weight perfect matching on `points` (sorted, an even number) and its total: the
    lowest unmatched point paired with each other in turn, the first least total kept; its pairs by
    their smaller point. The Lean's reference matching `minMatching` makes the same choices."""

    @cache
    def best(rest: tuple[int, ...]) -> tuple[int, tuple[tuple[int, int], ...]]:
        if not rest:
            return 0, ()
        a, others = rest[0], rest[1:]
        found: tuple[int, tuple[tuple[int, int], ...]] | None = None
        for k, b in enumerate(others):
            total, pairs = best(others[:k] + others[k + 1:])
            total += d.rows[a][b]
            if found is None or total < found[0]:
                found = (total, ((a, b), *pairs))
        assert found is not None  # an even number of points pairs the first one
        return found

    total, pairs = best(tuple(points))
    return total, sorted(pairs)


def optimal_packing(values: list[Fraction], weights: list[Fraction],
                    capacity: Fraction) -> Fraction:
    """The largest value of a packing whose weight fits `capacity`, trying every subset."""
    n = len(values)
    return max(sum((values[i] for i in s), Fraction(0))
               for r in range(n + 1) for s in combinations(range(n), r)
               if sum((weights[i] for i in s), Fraction(0)) <= capacity)
