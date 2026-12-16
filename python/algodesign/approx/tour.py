# SPDX-License-Identifier: Apache-2.0
"""Tours of a metric: the double tree (within twice the optimum), Christofides' algorithm (within
3/2 of it), and 2-opt (a local optimum, never longer than the tour it starts from).

An instance is a table of integer distances between the points `0, …, n - 1`: symmetric, zero on
the diagonal and non-negative (`DistanceTable`). The methods' ratios need the triangle inequality
too, which `DistanceTable.is_metric` checks and the methods assume. A tour starts and ends at the
depot, point 0, and visits every other point once.

Both tree methods start from the Paths chapter's minimum spanning tree (`spanning_tree`): Kruskal
on the complete graph whose links `(i, j)`, `i < j`, are numbered in label order, the tree edges in
the order Kruskal adds them. Each then walks a multigraph on the points, every point of it of even
degree, and shortcuts the walk to a tour.

`euler_tour` walks each edge of such a multigraph once from the depot, by Hierholzer's algorithm:
walk along unused edges until stuck, taking the lowest-numbered unused edge at the current point;
then back up to the last point on the walk that still has an unused edge, walk again from there, and
splice the new closed walk in at that point. `shortcut` keeps each point's first visit and closes
the tour at the depot.

The multigraph walked:

- the **double tree** takes every tree edge twice, the second copies numbered after all first
  copies;
- **Christofides' algorithm** adds a minimum-weight perfect matching on the tree's odd-degree
  vertices (`min_weight_matching`, from `algodesign.approx.matching`), numbered after the tree edges
  by their smaller endpoint.

Why the ratios hold: an optimal tour without its last edge is a spanning tree, so the tree costs at
most an optimal tour. The double tree's walk uses every tree edge twice, and the shortcut, by the
triangle inequality, lengthens nothing: at most twice the optimum (Williamson and Shmoys, *The
Design of Approximation Algorithms*, §2.4; Vazirani, *Approximation Algorithms*, §3.2; the walk's
conventions as Jungnickel, *Graphs, Networks and Algorithms*, p. 42). Christofides' walk costs the
tree plus the matching, and the optimal tour shortcut to the odd-degree vertices splits into two
perfect matchings, so the matching costs at most half the optimum: at most 3/2 of it (Williamson and
Shmoys, Theorem 2.13, p. 46).

`two_opt` repeats the best improving 2-opt step (remove two tour edges and reconnect the two paths
the other way) until none improves, ties to the lowest pair of positions `(i, j)` (Moore and
Mertens, *The Nature of Computation*, p. 415). Its tour is a local optimum and never longer than the
tour it starts from (Lean `twoOpt_le`), so it keeps that tour's factor.

The Rust differs here: its walk keeps one stack of points and a pointer per point to its next unused
edge, which gives the same walk in time proportional to the edges, where this splices each new walk
into a list, and it checks the degrees and loops only in a debug build.

The Lean statements behind this module, in `lean/AlgoDesign/Approx/Tour/`: the walk uses each edge
at most once, `hierholzer_trail`; it ends where it started, `hierholzer_closed`; it visits every
point the edges join to the start, `hierholzer_covers`; the shortcut lengthens nothing,
`shortcut_cost_le`; the double tree costs at most twice every tour, `doubleTree_le_twice`.
Argued, not proved: Christofides' 3/2, `ChristofidesWithinThreeHalves`, from its matching costing
at most half every tour, `ChristofidesMatchingBound`. Tested, not proved: 2-opt's tour is a local
optimum, `TwoOptLocal`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from itertools import pairwise

from algodesign.approx.matching import min_weight_matching
from algodesign.graphs import Graph
from algodesign.paths import LinkNetwork
from algodesign.paths.kruskal import kruskal


@dataclass
class DistanceTable:
    """A table of integer distances between the points `0, …, n - 1` (Lean `DistanceTable`). A
    `ValueError` names the first row that does not have `n` entries, and then the first entry, row
    by row, that is not an integer, or where the table is not symmetric, not zero on the diagonal,
    or negative."""

    rows: list[list[int]]

    def __post_init__(self) -> None:
        n = len(self.rows)
        if n == 0:
            raise ValueError("a distance table with no points")
        for i, row in enumerate(self.rows):
            if len(row) != n:
                raise ValueError(f"row {i} has {len(row)} entries for {n} points")
        for i, row in enumerate(self.rows):
            for j, x in enumerate(row):
                if not isinstance(x, int):
                    raise ValueError(f"the entry at row {i}, column {j} is not an integer")
                if x < 0 or x != self.rows[j][i] or (i == j and x != 0):
                    raise ValueError(f"the distance table breaks at row {i}, column {j}")

    @property
    def n(self) -> int:
        return len(self.rows)

    def is_metric(self) -> bool:
        """The triangle inequality, which the ratios need: no distance exceeds the distance
        through a third point."""
        d, n = self.rows, self.n
        return all(d[i][j] <= d[i][k] + d[k][j]
                   for i in range(n) for j in range(n) for k in range(n))

    def cost(self, walk: list[int]) -> int:
        """The distances between consecutive points of a walk or tour (Lean `walkCost`)."""
        return sum(self.rows[a][b] for a, b in pairwise(walk))


@dataclass(frozen=True)
class Tour:
    """A tour found by a tree method, with what it was made from: the tree, the matching (empty
    for the double tree), the numbered edges walked (edge `k + 1` is `edges[k]`), the walk, the
    number of each edge walked, the tour and its cost."""

    tree: list[tuple[int, int]]
    matching: list[tuple[int, int]]
    edges: list[tuple[int, int]]
    walk: list[int]
    walk_edges: list[int]
    tour: list[int]
    cost: int


def spanning_tree(d: DistanceTable) -> list[tuple[int, int]]:
    """The minimum spanning tree of the complete graph on the table's points, by the Paths
    chapter's Kruskal: links `(i, j)`, `i < j`, in label order; the tree edges in the order Kruskal
    adds them (Lean `tree`)."""
    links = [(i, j) for i in range(d.n) for j in range(i + 1, d.n)]
    network = LinkNetwork(Graph(d.n, links), [d.rows[i][j] for i, j in links])
    return [links[k] for k in kruskal(network)]


def euler_tour(n: int, edges: list[tuple[int, int]], start: int) -> tuple[list[int], list[int]]:
    """Hierholzer's algorithm from `start` on the multigraph whose edge `k + 1` is `edges[k]`: its
    points and the number of each edge walked (Lean `hierholzer`). It needs every point's degree
    even and no edge a loop, as the Lean theorems assume (`EvenDegrees`, `NoLoops`): then the
    points walk every edge reachable from `start` once and end there. Otherwise a `ValueError`
    names the first vertex that has odd degree or a loop. A start or an edge end outside the `n`
    points raises a `ValueError` too, as the Rust panics there. The tree methods call it only on
    such a multigraph."""
    if not 0 <= start < n:
        raise ValueError(f"the start {start} is not one of the {n} points")
    for a, b in edges:
        if not (0 <= a < n and 0 <= b < n):
            raise ValueError(f"edge ({a}, {b}) has an end outside the {n} points")
    for v in range(n):
        if (v, v) in edges or sum(v in edge for edge in edges) % 2 == 1:
            raise ValueError(f"vertex {v} has odd degree or a loop")
    used = [False] * len(edges)

    def free_edge(v: int) -> int | None:
        """The lowest-numbered unused edge at `v`, or `None`."""
        for k, (a, b) in enumerate(edges):
            if not used[k] and v in (a, b):
                return k
        return None

    def walk(v: int) -> tuple[list[int], list[int]]:
        """Walk from `v` along unused edges until stuck."""
        points, numbers = [v], []
        while (k := free_edge(v)) is not None:
            used[k] = True
            a, b = edges[k]
            v = b if a == v else a
            points.append(v)
            numbers.append(k + 1)
        return points, numbers

    points, numbers = walk(start)
    while True:
        on_walk = [p for p in range(len(points)) if free_edge(points[p]) is not None]
        if not on_walk:
            return points, numbers
        p = on_walk[-1]  # the last point on the walk with an unused edge
        more, more_numbers = walk(points[p])
        points = points[:p] + more + points[p + 1:]
        numbers = numbers[:p] + more_numbers + numbers[p:]


def shortcut(walk: list[int]) -> list[int]:
    """Each point's first visit on the walk, then the walk's first point again (Lean
    `shortcut`)."""
    tour: list[int] = []
    for v in walk:
        if v not in tour:
            tour.append(v)
    return tour + walk[:1]


def _tour_of(d: DistanceTable, tree: list[tuple[int, int]], matching: list[tuple[int, int]],
             edges: list[tuple[int, int]]) -> Tour:
    walk, walk_edges = euler_tour(d.n, edges, 0)
    tour = shortcut(walk)
    return Tour(tree, matching, edges, walk, walk_edges, tour, d.cost(tour))


def double_tree(d: DistanceTable) -> Tour:
    """The double tree: the tree's edges twice, Hierholzer's walk from the depot, the shortcut
    (Lean `doubleTree`)."""
    tree = spanning_tree(d)
    return _tour_of(d, tree, [], tree + tree)


def christofides(d: DistanceTable) -> Tour:
    """Christofides' algorithm: the tree, a minimum-weight perfect matching on its odd-degree
    vertices, Hierholzer's walk from the depot, the shortcut (Lean `christofides`)."""
    tree = spanning_tree(d)
    degree = [sum(v in edge for edge in tree) for v in range(d.n)]
    odd = [v for v in range(d.n) if degree[v] % 2 == 1]
    _, matching = min_weight_matching(d, odd)
    return _tour_of(d, tree, matching, tree + matching)


@dataclass(frozen=True)
class TwoOpt:
    """2-opt's answer: the tour, each move made as `(i, j, gain)`, and the tour's cost."""

    tour: list[int]
    moves: list[tuple[int, int, int]] = field(default_factory=list)
    cost: int = 0


def two_opt(d: DistanceTable, tour: list[int]) -> TwoOpt:
    """2-opt from the closed tour `tour` (Lean `twoOpt`): repeat the best improving 2-opt step, a
    tie going to the lowest positions `(i, j)`, until none improves. A `ValueError` refuses what is
    no closed tour of the table's points."""
    n = d.n
    if len(tour) != n + 1 or tour[0] != tour[-1] or sorted(tour[:n]) != list(range(n)):
        raise ValueError("not a closed tour of the table's points")
    t = tour[:n]
    moves: list[tuple[int, int, int]] = []
    while True:
        best = None
        for i in range(n - 1):
            for j in range(i + 2, n):
                if (i, j) == (0, n - 1):
                    continue
                a, b, c, e = t[i], t[i + 1], t[j], t[(j + 1) % n]
                gain = d.rows[a][b] + d.rows[c][e] - d.rows[a][c] - d.rows[b][e]
                if gain > 0 and (best is None or gain > best[2]):
                    best = (i, j, gain)
        if best is None:
            return TwoOpt(t + t[:1], moves, d.cost(t + t[:1]))
        i, j, _ = best
        t[i + 1:j + 1] = reversed(t[i + 1:j + 1])
        moves.append(best)
