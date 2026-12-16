/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Paths.Kruskal
public import Mathlib.Tactic.Linarith

/-!
# Tours of a metric: the table, tours and the tree

Sources: the chapter on approximation, "Combinatorial lower bounds"; Williamson and Shmoys, *The
Design of Approximation Algorithms* (2011), §2.4.

A distance table (`DistanceTable`) lists the integer distances between the points `0, …, n - 1`,
row by row; `Metric` asks them to be symmetric, zero on the diagonal, non-negative and to keep the
triangle inequality. A walk's cost (`walkCost`) is the distances between consecutive points. A
tour (`IsTour`) starts and ends at the depot, point 0, and visits every point once in between.

The tree both tour methods start from is the Paths chapter's cheapest spanning tree, Kruskal's
(`Paths.Kruskal.kruskal`), on the complete graph whose links `(i, j)`, `i < j`, are numbered in
label order (`network`); `tree` lists its edges in the order Kruskal adds them.
-/

@[expose] public section

namespace AlgoDesign.Approx.Tour

open AlgoDesign.Paths AlgoDesign.Graphs

/-- **A distance table**: the distances between the points `0, …, n - 1`, row by row. -/
structure DistanceTable where
  /-- The rows. -/
  rows : List (List ℤ)

namespace DistanceTable

variable (D : DistanceTable)

/-- The number of points. -/
def n : ℕ := D.rows.length

/-- The distance between `i` and `j`, 0 outside the table. -/
def d (i j : ℕ) : ℤ := (D.rows.getD i []).getD j 0

/-- **A metric**: on the points, the distances are non-negative, symmetric, zero on the diagonal,
and no distance exceeds the distance through a third point. -/
def Metric : Prop :=
  (∀ i j, i < D.n → j < D.n → 0 ≤ D.d i j ∧ D.d i j = D.d j i) ∧ (∀ i < D.n, D.d i i = 0) ∧
    ∀ i j k, i < D.n → j < D.n → k < D.n → D.d i j ≤ D.d i k + D.d k j

end DistanceTable

/-- **A walk's cost**: the distances between its consecutive points. -/
def walkCost (D : DistanceTable) : List ℕ → ℤ
  | a :: b :: rest => D.d a b + walkCost D (b :: rest)
  | _ => 0

/-- **A tour**: from the depot, point 0, through every point once, back to the depot. -/
def IsTour (D : DistanceTable) (t : List ℕ) : Prop :=
  t.head? = some 0 ∧ t.getLast? = some 0 ∧ t.dropLast.Perm (List.range D.n)

instance (D : DistanceTable) (t : List ℕ) : Decidable (IsTour D t) := by
  unfold IsTour; infer_instance

/-- The links of the complete graph on `n` points: `(i, j)` for `i < j`, in label order. -/
def completeLinks (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map (i, ·)

/-- **The complete graph's link network**: link `(i, j)` costs the distance between `i` and `j`. -/
def network (D : DistanceTable) : LinkNetwork :=
  ⟨⟨D.n, completeLinks D.n⟩, (completeLinks D.n).map fun e => D.d e.1 e.2⟩

/-- **The cheapest spanning tree**, Kruskal's on the complete graph: its edges, each `(i, j)` with
`i < j`, in the order Kruskal adds them. -/
def tree (D : DistanceTable) : List (ℕ × ℕ) :=
  (Kruskal.kruskal (network D)).map (network D).ends

/-- The total distance of a list of edges. -/
def edgesCost (D : DistanceTable) (E : List (ℕ × ℕ)) : ℤ := (E.map fun e => D.d e.1 e.2).sum

end AlgoDesign.Approx.Tour
