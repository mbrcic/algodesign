# SPDX-License-Identifier: Apache-2.0
"""A minimum-weight perfect matching on some points of a distance table, by Edmonds' weighted
matching algorithm: the matching that Christofides' algorithm (`algodesign.approx.tour`) adds on the
tree's odd-degree vertices.

The matching is Edmonds' weighted matching algorithm as Korte and Vygen, *Combinatorial
Optimization* (6th ed.), §11.3, p. 288, state it. It is primal-dual. It keeps a dual value on every
point and on every blossom (an odd set of points held together by a cycle of tight edges, treated
as one point), no edge costs less than the duals of the sets it leaves, and the matching uses
tight edges only. Every unmatched point is the root of an alternating tree. Each step changes the
duals by the most they allow, up on the outer sets and down on the inner ones, and then makes one
move: a tree grows by a tight edge, a tight edge inside one tree closes a cycle into a blossom, a
tight edge between two trees enlarges the matching, or an inner blossom whose dual has fallen to 0
is unpacked into its parts. Once every point is matched, the duals prove that no perfect matching
costs less. With the least slack from the outer points kept per point and per blossom, a step
costs `O(k)` and the whole run `O(k³)` (Theorem 11.11, p. 295). The costs are taken four times, so
every dual stays an integer. The tie rule: when several moves are possible at once, an unpack goes
first, then a grow, then an edge between outer points; among unpacks the blossom with the lowest
base, among grows the lowest point outside the trees and then the lowest outer point, among edges
between outer points the lowest pair.

In Lean, in `lean/AlgoDesign/Approx/Tour/Christofides.lean`: a minimum-weight perfect matching is
what `IsMinMatching` asks, and the Lean's own matching `minMatching` is one,
`minMatching_isMinMatching`. That Edmonds' matching here meets `IsMinMatching` is tested, not
proved.

The Rust differs here: its matching makes the same moves with the same choices, keeps the duals in
64-bit integers when the table's entries are small enough (in 128-bit ones otherwise), and lists
and flips blossoms with an explicit stack where this recurses.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from algodesign.approx.tour import DistanceTable


_FREE, _OUTER, _INNER = 0, 1, 2

# A key `(value, vertex)`, or `None` before any.
Best = tuple[int, int] | None
# The least-slack edge between outer vertices in two blossoms: `(slack + 2Δ, lower, higher)`.
Pair = tuple[int, int, int] | None


def _lower[T: tuple[int, ...]](a: T | None, b: T | None) -> T | None:
    """The smaller of two keys, `None` counting as no key."""
    return b if a is None or (b is not None and b < a) else a


class _Blossoms:
    """Edmonds' weighted matching algorithm on the complete graph whose edge `{u, v}` costs
    `cost[u][v]`, as Korte and Vygen §11.3 state it: every unmatched vertex roots a tree, every
    step changes the duals by the largest `ε` they allow, then grows a tree, shrinks a blossom,
    augments the matching or unpacks an inner blossom whose dual reached zero.

    Vertices are `0, …, k - 1`; a blossom of more than one vertex is a number from `k` to
    `2k - 1`, and holds its sub-blossoms as a cycle, the one with the base first: `links[b][i]`
    is the edge from `children[b][i]` to the next. The costs are four times the distances, so
    that every dual and every `ε` is an integer. `zeta[v]` is the dual of `v` plus the duals of
    the blossoms holding it, so an edge between two top blossoms has slack
    `cost - zeta[u] - zeta[v]`; `delta` is the sum of all `ε` so far.

    The least slack from the outer vertices is kept so that each step costs `O(k)`: `best2[v]`
    for a vertex that is not outer, `row[A][v]` from an outer top blossom `A` to an outer vertex
    `v` outside it, and `best3[A]` the least of `A`'s row. Each holds `cost - (zeta - delta)` of
    its outer end, which stays fixed while that end is outer, since both grow by every `ε`.
    `unpacks` counts the inner blossoms unpacked."""

    def __init__(self, cost: list[list[int]]) -> None:
        k = len(cost)
        self.k = k
        self.cost = [[4 * x for x in row] for row in cost]
        self.parent = [-1] * (2 * k)
        self.children: list[list[int]] = [[] for _ in range(2 * k)]
        self.links: list[list[tuple[int, int]]] = [[] for _ in range(2 * k)]
        self.base = list(range(k)) + [-1] * k
        self.z = [min((self.cost[v][u] for u in range(k) if u != v), default=0) // 2
                  for v in range(k)] + [0] * k
        self.zeta = self.z[:k]
        self.delta = 0
        self.top = list(range(k))
        self.label = [_OUTER] * k + [_FREE] * k
        self.root = list(range(k)) + [-1] * k
        self.attach = [(-1, -1)] * (2 * k)
        self.mate = [-1] * k
        self.unused = list(range(2 * k - 1, k - 1, -1))
        self.best2: list[Best] = [None] * k
        self.row: dict[int, list[Best]] = {}
        self.best3: dict[int, Pair] = {}
        self.unpacks = 0

    def leaves(self, b: int) -> list[int]:
        """The vertices of blossom `b`."""
        if b < self.k:
            return [b]
        return [v for c in self.children[b] for v in self.leaves(c)]

    def tops(self) -> list[int]:
        """The blossoms that no other blossom holds."""
        return [b for b in range(2 * self.k) if self.parent[b] == -1 and self.base[b] != -1]

    def fixed(self, v: int) -> int:
        """`zeta[v] - delta`, which does not change while `v` is outer."""
        return self.zeta[v] - self.delta

    def run(self) -> None:
        if self.k == 0:
            return
        self.recompute()
        while -1 in self.mate:
            self.step()

    def recompute(self) -> None:
        """The least slacks from every outer vertex, from scratch."""
        k, top, label = self.k, self.top, self.label
        self.best2 = [None] * k
        self.row = {b: [None] * k for b in self.tops() if label[b] == _OUTER}
        self.best3 = dict.fromkeys(self.row)
        for u in range(k):
            a = top[u]
            if label[a] == _OUTER:
                for w in range(k):
                    if top[w] != a:
                        self.see(u, w)

    def see(self, u: int, w: int) -> None:
        """Record the edge from the outer vertex `u` to `w`, outside `u`'s blossom."""
        a, t = self.top[u], self.top[w]
        key = self.cost[u][w] - self.fixed(u)
        if self.label[t] != _OUTER:
            self.best2[w] = _lower(self.best2[w], (key, u))
            return
        self.row[a][w] = _lower(self.row[a][w], (key, u))
        pair = (key - self.fixed(w), min(u, w), max(u, w))
        self.best3[a] = _lower(self.best3[a], pair)

    def make_outer(self, b: int, row: list[Best], best3: Pair, new: list[int]) -> None:
        """Label the top blossom `b` outer, its row and least pair so far `row` and `best3`; its
        vertices `new` have just become outer."""
        self.label[b], self.row[b], self.best3[b] = _OUTER, row, best3
        for v in new:
            for u in range(self.k):
                if self.top[u] != b:
                    self.see(v, u)
                    if self.label[self.top[u]] == _OUTER:
                        self.see(u, v)

    def step(self) -> None:
        """One dual change and the step it makes possible (Korte and Vygen's steps 3 and 4).
        Several candidates may reach the same `ε`: an unpack goes first, then a grow, then an edge
        between outer vertices; among unpacks the lowest base, among grows the lowest vertex
        outside the forest and then the lowest outer one, among outer edges the lowest pair."""
        k, top, label = self.k, self.top, self.label
        tops = self.tops()
        unpack = min(((self.z[b], self.base[b], b) for b in tops
                      if b >= k and label[b] == _INNER), default=None)
        grow = None
        for w in range(k):
            best = self.best2[w]
            if label[top[w]] == _FREE and best is not None:
                grow = _lower(grow, (best[0] - self.delta - self.zeta[w], w, best[1]))
        edge = min((p for p in self.best3.values() if p is not None), default=None)
        options = [x[0] for x in (unpack, grow) if x is not None]
        if edge is not None:
            slack = edge[0] - 2 * self.delta
            assert slack % 2 == 0
            options.append(slack // 2)
        eps = min(options)
        if eps > 0:
            for b in tops:
                if label[b] != _FREE:
                    self.z[b] += eps if label[b] == _OUTER else -eps
            for v in range(k):
                if label[top[v]] != _FREE:
                    self.zeta[v] += eps if label[top[v]] == _OUTER else -eps
            self.delta += eps
        if unpack is not None and unpack[0] == eps:
            self.unpack(unpack[2])
        elif grow is not None and grow[0] == eps:
            self.grow(grow[1], grow[2])
        else:
            assert edge is not None
            _, u, w = edge
            if self.root[top[u]] != self.root[top[w]]:
                self.augment(u, w)
            else:
                self.shrink(u, w)

    def grow(self, w: int, u: int) -> None:
        """The free blossom of `w` becomes inner below the outer vertex `u`, and the blossom
        matched to it becomes outer."""
        y = self.top[w]
        m = self.top[self.mate[self.base[y]]]
        self.label[y], self.attach[y], self.root[y] = _INNER, (w, u), self.root[self.top[u]]
        self.root[m] = self.root[y]
        self.make_outer(m, [None] * self.k, None, self.leaves(m))

    def up(self, b: int) -> tuple[int, int]:
        """The tree edge from the top blossom `b` to its parent in the tree: `(in b, in the
        parent)`."""
        if self.label[b] == _INNER:
            return self.attach[b]
        return self.base[b], self.mate[self.base[b]]

    def to_root(self, b: int) -> list[int]:
        """The top blossoms from `b` up to the root of its tree."""
        path = [b]
        while self.label[path[-1]] == _INNER or self.mate[self.base[path[-1]]] != -1:
            path.append(self.top[self.up(path[-1])[1]])
        return path

    def shrink(self, u: int, w: int) -> None:
        """The edge `{u, w}` closes a cycle in one tree: its blossoms become one outer blossom,
        based where the two paths to the root meet."""
        xs = self.to_root(self.top[u])
        ys = [self.top[w]]
        while ys[-1] not in xs:
            ys.append(self.top[self.up(ys[-1])[1]])
        meet = ys[-1]
        xs = xs[:xs.index(meet) + 1]
        kids = [meet, *xs[-2::-1], *ys[:-1]]
        links = [self.up(x)[::-1] for x in xs[-2::-1]] + [(u, w)] + [self.up(y) for y in ys[:-1]]
        b = self.unused.pop()
        new = [v for c in kids if self.label[c] == _INNER for v in self.leaves(c)]
        row: list[Best] = [None] * self.k
        for c in kids:
            self.parent[c] = b
            if self.label[c] == _OUTER:
                row = [_lower(x, y) for x, y in zip(row, self.row.pop(c))]
                del self.best3[c]
        self.children[b], self.links[b], self.base[b] = kids, links, self.base[meet]
        self.root[b], self.z[b] = self.root[meet], 0
        for v in self.leaves(b):
            self.top[v] = b
        best3: Pair = None
        for v, entry in enumerate(row):
            if entry is not None and self.top[v] != b and self.label[self.top[v]] == _OUTER:
                key, x = entry
                best3 = _lower(best3, (key - self.fixed(v), min(x, v), max(x, v)))
        self.make_outer(b, row, best3, new)

    def unpack(self, b: int) -> None:
        """The inner blossom `b`, its dual zero, gives way to its sub-blossoms: those on the even
        path from the one entered to the base alternate inner and outer, the rest leave the
        forest (Korte and Vygen's step 8)."""
        y, x = self.attach[b]
        kids, links, n = self.children[b], self.links[b], len(self.children[b])
        c = y
        while self.parent[c] != b:
            c = self.parent[c]
        j = kids.index(c)
        if j % 2 == 0:
            path = list(range(j, -1, -1))
            steps = [links[i - 1][::-1] for i in path[:-1]]
        else:
            path = list(range(j, n + 1))
            steps = [links[i] for i in path[:-1]]
        for c in kids:
            self.parent[c], self.label[c] = -1, _FREE
            for v in self.leaves(c):
                self.top[v] = c
        self.children[b], self.links[b], self.base[b], self.label[b] = [], [], -1, _FREE
        self.unused.append(b)
        self.label[kids[j]], self.attach[kids[j]], self.root[kids[j]] = _INNER, (y, x), self.root[b]
        for i in range(1, len(path)):
            c = kids[path[i] % n]
            self.root[c] = self.root[b]
            if i % 2 == 1:
                self.make_outer(c, [None] * self.k, None, self.leaves(c))
            else:
                self.label[c], self.attach[c] = _INNER, steps[i - 1][::-1]
        self.unpacks += 1

    def augment(self, u: int, w: int) -> None:
        """The edge `{u, w}` joins two trees: the matching grows along the path between their
        roots, and both trees leave the forest."""
        roots = (self.root[self.top[u]], self.root[self.top[w]])
        self.augment_to_root(u, w)
        self.augment_to_root(w, u)
        for b in self.tops():
            if self.label[b] != _FREE and self.root[b] in roots:
                self.label[b], self.root[b] = _FREE, -1
        if -1 in self.mate:
            self.recompute()

    def augment_to_root(self, s: int, w: int) -> None:
        """Match `s` to `w` and flip the path from `s` to the root of its tree."""
        while True:
            bs = self.top[s]
            t = self.mate[self.base[bs]]
            self.flip(bs, s)
            self.mate[s] = w
            if t == -1:
                return
            bt = self.top[t]
            y, x = self.attach[bt]
            self.flip(bt, y)
            self.mate[y] = x
            s, w = x, y

    def flip(self, b: int, v: int) -> None:
        """Make `v` the base of blossom `b`: the even path around the cycle from the sub-blossom
        holding `v` to the base swaps its matched and unmatched edges, and so does every
        sub-blossom on it (Korte and Vygen's BLOSSOMPATH, Proposition 11.6)."""
        if b < self.k:
            return
        kids, links, n = self.children[b], self.links[b], len(self.children[b])
        c = v
        while self.parent[c] != b:
            c = self.parent[c]
        i = kids.index(c)
        for m in range(i - 2, -1, -2) if i % 2 == 0 else range(i + 1, n, 2):
            p, q = links[m]
            self.flip(kids[m], p)
            self.flip(kids[(m + 1) % n], q)
            self.mate[p], self.mate[q] = q, p
        self.flip(kids[i], v)
        self.children[b], self.links[b] = kids[i:] + kids[:i], links[i:] + links[:i]
        self.base[b] = v


def min_weight_matching(d: DistanceTable, odd: list[int]) -> tuple[int, list[tuple[int, int]]]:
    """A minimum-weight perfect matching on the points `odd` (sorted, an even number of them), by
    Edmonds' weighted matching algorithm: its total and its pairs, each `(a, b)` with `a < b`, by
    their smaller point. Ties go to the lowest number wherever there is a choice. `O(k³)` for `k`
    points (Lean `IsMinMatching`, tested, not proved, for this algorithm)."""
    if len(odd) % 2 == 1:
        raise ValueError("a perfect matching needs an even number of points")
    run = _Blossoms([[d.rows[a][b] for b in odd] for a in odd])
    run.run()
    pairs = sorted((min(odd[v], odd[m]), max(odd[v], odd[m]))
                   for v, m in enumerate(run.mate) if v < m)
    return sum(d.rows[a][b] for a, b in pairs), pairs
