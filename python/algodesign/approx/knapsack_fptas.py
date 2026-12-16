# SPDX-License-Identifier: Apache-2.0
"""The knapsack FPTAS: a packing within `(1 − ε)` of the optimum, in time polynomial in the number
of items and `1/ε`.

Each item has a value and a weight; a packing is a set of items whose weights fit the capacity.
The method:

- drops every item heavier than the capacity, which no packing can hold;
- sets `K = ε · v_max / n`, `v_max` the largest value and `n` the number of items left;
- rounds each value down to `⌊v / K⌋`;
- fills a table, item by item, of the least weight that reaches each rounded value exactly (no
  entry while a value is unreachable), a tie keeping the packing found first;
- answers with the packing of the largest rounded value whose weight fits.

Example, the chapter's freezer: tubs 1 to 5 are items 0 to 4, values in cents, weights in grams,
a 10 kg freezer and `ε = 1/10`; the packing is tubs 1, 2 and 3, worth 16,210 cents.

    from fractions import Fraction
    from algodesign.approx.knapsack_fptas import knapsack_fptas

    cents = [Fraction(v) for v in (3360, 6440, 6410, 2610, 7270)]
    grams = [Fraction(w) for w in (3500, 4500, 2000, 3000, 5000)]
    packing = knapsack_fptas(cents, grams, Fraction(10000), Fraction(1, 10))
    packing.items  # [0, 1, 2]
    packing.value  # 16210

Why `(1 − ε)`: the table is exact for the rounded values, so the answer's rounded value is at least
an optimal packing's, and its value at least `K` times that. Rounding loses less than `K` per item,
at most `n · K = ε · v_max` in all, and `v_max` is at most the optimum, since the most valuable item
fits alone. So the answer is worth at least `OPT − ε · OPT` (Vazirani, *Approximation Algorithms*,
§8.2, p. 70; Williamson and Shmoys, *The Design of Approximation Algorithms*, §3.1, p. 68). The
table has at most `n · ⌊n/ε⌋ + 1` entries. When every value left is 0, or no item is left, `K` is 0
and the answer is the empty packing.

Every number is a `fractions.Fraction`, exact. A `ValueError` refuses a weight missing or extra, a
negative value, weight or capacity, and an `ε` that is not positive.

The Rust differs here: it keeps the least weights in one row and, per item, which entries the item
improved, and reads the packing back from the last item, where this keeps each entry's items; and
it refuses a table of more than 2^24 entries.

The Lean statements behind this module, in `lean/AlgoDesign/Approx/KnapsackFPTAS.lean`: the
packing fits, `fptas_fits`; its value is at least (1 − ε) times every packing's, `fptas_value_ge`.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Packing:
    """The answer: the items packed in increasing order, their value and weight, and the scale
    `K`."""

    items: list[int]
    value: Fraction
    weight: Fraction
    scale: Fraction


# A table entry: the least weight reaching a rounded value, and its items.
Entry = tuple[Fraction, list[int]]


def knapsack_fptas(values: list[Fraction], weights: list[Fraction], capacity: Fraction,
                   eps: Fraction) -> Packing:
    """The knapsack FPTAS (Lean `fptas`)."""
    if len(values) != len(weights):
        raise ValueError(f"{len(weights)} weights for {len(values)} values")
    if min([*values, *weights, capacity]) < 0:
        raise ValueError("a negative value, weight or capacity")
    if eps <= 0:
        raise ValueError("epsilon is not positive")
    kept = [i for i, w in enumerate(weights) if w <= capacity]
    v_max = max((values[i] for i in kept), default=Fraction(0))
    scale = eps * v_max / len(kept) if v_max > 0 else Fraction(0)
    rounded = {i: math.floor(values[i] / scale) if scale else 0
               for i in kept}
    total = sum(rounded.values())
    # table[r]: the least weight reaching rounded value r, and its items; None while unreachable
    table: list[Entry | None] = [None] * (total + 1)
    table[0] = (Fraction(0), [])
    for i in kept:
        # downward, so each entry reads entries this item has not changed yet: each item
        # enters a packing at most once
        for r in range(total, rounded[i] - 1, -1):
            prev = table[r - rounded[i]]
            if prev is not None:
                weight = prev[0] + weights[i]
                current = table[r]
                if current is None or weight < current[0]:
                    table[r] = (weight, [*prev[1], i])
    fits = [r for r, e in enumerate(table)
            if e is not None and e[0] <= capacity]
    entry = table[max(fits)]
    assert entry is not None  # it fits, so it was reached
    weight, items = entry
    value = sum((values[i] for i in items), Fraction(0))
    return Packing(items, value, weight, scale)
