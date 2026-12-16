/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.Tour.Euler
public import AlgoDesign.Approx.Tour.Shortcut

/-!
# Christofides' method

Sources: the chapter on approximation, "Christofides' algorithm" and the appendix
"Christofides' 3/2"; Williamson and Shmoys, *The Design of Approximation Algorithms* (2011),
Theorem 2.13, p. 46.

The method adds to the cheapest spanning tree a minimum-weight perfect matching on the tree's
odd-degree points (`oddPoints`, `minMatching`: the lowest unmatched point paired with each other
in turn, the first least total kept), numbers the matching edges after the tree edges by their
smaller point (`christofidesEdges`), walks Hierholzer's walk from the depot and shortcuts it
(`christofides`).

What a matching owes is `IsMinMatching`: a perfect matching on the odd-degree points
(`IsPerfectMatching`) whose total is least among them. `minMatching` meets it on symmetric
distances (`minMatching_isMinMatching`). On a tie another minimum matching meets it too, so
`christofidesEdgesWith`, `christofidesWalkWith` and `christofidesWith` run the same steps from a
given matching; `christofides` is `christofidesWith` on `minMatching`.

Its bound is argued, not proved here: the walk costs the tree plus the matching; the tree costs at
most an optimal tour; an optimal tour shortcut to the odd-degree points is a cycle through an even
number of them that splits into two perfect matchings, so the minimum matching costs at most half
the optimal tour (`ChristofidesMatchingBound` [argued]), and the tour at most 3/2 of the optimal
tour (`ChristofidesWithinThreeHalves` [argued]).
-/

@[expose] public section

namespace AlgoDesign.Approx.Tour

/-- How many of the edges `T` touch `v`. -/
def degree (T : List (ℕ × ℕ)) (v : ℕ) : ℕ := (T.filter fun e => e.1 = v ∨ e.2 = v).length

/-- The tree's odd-degree points, in increasing order. -/
def oddPoints (D : DistanceTable) : List ℕ :=
  (List.range D.n).filter fun v => degree (tree D) v % 2 = 1

/-- The better of two candidate matchings: the first, unless the second has a smaller total. -/
def better (a b : ℤ × List (ℕ × ℕ)) : ℤ × List (ℕ × ℕ) := if b.1 < a.1 then b else a

/-- **A minimum-weight perfect matching** on the points `l`: the first point paired with each
other in turn, the first least total kept; its total and its pairs. A lone point is left out. -/
def minMatching (D : DistanceTable) : List ℕ → ℤ × List (ℕ × ℕ)
  | [] => (0, [])
  | [_] => (0, [])
  | a :: b :: rest =>
    let others := b :: rest
    let tries := (List.range others.length).attach.map fun ⟨k, hk⟩ =>
      have : k < others.length := List.mem_range.mp hk
      let r := minMatching D (others.eraseIdx k)
      (D.d a (others.getD k 0) + r.1, (a, others.getD k 0) :: r.2)
    match tries with
    | [] => (0, [])
    | first :: more => more.foldl better first
termination_by l => l.length
decreasing_by
  rw [List.length_eraseIdx_of_lt this]
  simp only [others, List.length_cons]
  omega

/-- **A perfect matching on `l`**: its pairs' points, pair by pair, are the points of `l`. -/
def IsPerfectMatching (l : List ℕ) (M : List (ℕ × ℕ)) : Prop :=
  (M.flatMap fun e => [e.1, e.2]).Perm l

instance (l : List ℕ) (M : List (ℕ × ℕ)) : Decidable (IsPerfectMatching l M) := by
  unfold IsPerfectMatching; infer_instance

/-- **What a matching owes**: a perfect matching on `l` whose total is at most the total of every
perfect matching on `l`. -/
def IsMinMatching (D : DistanceTable) (l : List ℕ) (M : List (ℕ × ℕ)) : Prop :=
  IsPerfectMatching l M ∧ ∀ M', IsPerfectMatching l M' → edgesCost D M ≤ edgesCost D M'

/-- Folding `better` over candidates keeps one of them, with the least first part. -/
lemma foldl_better (more : List (ℤ × List (ℕ × ℕ))) : ∀ first,
    more.foldl better first ∈ first :: more ∧
      ∀ x ∈ first :: more, (more.foldl better first).1 ≤ x.1 := by
  induction more with
  | nil => intro f; simp
  | cons y ys ih =>
    intro f
    obtain ⟨hm, hle⟩ := ih (better f y)
    have hb1 : (better f y).1 ≤ f.1 := by unfold better; split <;> omega
    have hb2 : (better f y).1 ≤ y.1 := by unfold better; split <;> omega
    have h0 := hle (better f y) List.mem_cons_self
    simp only [List.foldl_cons]
    refine ⟨?_, ?_⟩
    · rcases List.mem_cons.mp hm with h | h
      · rw [h]; unfold better; split <;> simp
      · simp [h]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hle x (List.mem_cons_of_mem _ hx)

lemma edgesCost_cons (D : DistanceTable) (e : ℕ × ℕ) (M : List (ℕ × ℕ)) :
    edgesCost D (e :: M) = D.d e.1 e.2 + edgesCost D M := by
  simp [edgesCost]

lemma edgesCost_perm (D : DistanceTable) {M M' : List (ℕ × ℕ)} (h : M.Perm M') :
    edgesCost D M = edgesCost D M' := by
  unfold edgesCost; exact (h.map _).sum_eq

/-- The only perfect matching on no points is the empty one. -/
lemma perfect_nil {M : List (ℕ × ℕ)} (h : IsPerfectMatching [] M) : M = [] := by
  unfold IsPerfectMatching at h
  have := List.Perm.eq_nil h
  rw [List.flatMap_eq_nil_iff] at this
  cases M with
  | nil => rfl
  | cons e _ => simpa using this e List.mem_cons_self

/-- `minMatching_isMinMatching`, by strong induction on the number of points: the first point's
partner in a least perfect matching is one of the partners `minMatching` tries, and what is left
is a perfect matching on the other points. -/
theorem minMatching_spec (D : DistanceTable) : ∀ (n : ℕ) (l : List ℕ), l.length = n →
    (∀ a ∈ l, ∀ b ∈ l, D.d a b = D.d b a) → Even l.length →
    (minMatching D l).1 = edgesCost D (minMatching D l).2 ∧
      IsMinMatching D l (minMatching D l).2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hn hs he
  match l with
  | [] =>
    rw [minMatching.eq_1]
    refine ⟨by simp [edgesCost], by simp [IsPerfectMatching], ?_⟩
    intro M' hM'
    rw [perfect_nil hM']
  | [_] => simp at he
  | a :: b :: rest =>
    rw [minMatching.eq_3]
    split
    · rename_i heq; simp at heq
    · rename_i first more heq
      obtain ⟨hmem, hle⟩ := foldl_better more first
      rw [← heq] at hmem hle
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists, List.mem_range]
        at hmem hle
      obtain ⟨k, hk, hR⟩ := hmem
      have hle' : ∀ j, j < (b :: rest).length →
          (List.foldl better first more).1 ≤
            D.d a ((b :: rest).getD j 0) + (minMatching D ((b :: rest).eraseIdx j)).1 :=
        fun j hj => hle _ ⟨j, hj, rfl⟩
      rw [← hR] at hle' ⊢
      clear hle heq hR
      generalize hothers : b :: rest = others at *
      have hsub : ∀ j, j < others.length →
          (minMatching D (others.eraseIdx j)).1 =
              edgesCost D (minMatching D (others.eraseIdx j)).2 ∧
            IsMinMatching D (others.eraseIdx j) (minMatching D (others.eraseIdx j)).2 := by
        intro j hj
        have hlen := List.length_eraseIdx_of_lt hj
        simp only [List.length_cons] at hn he
        apply ih _ _ _ rfl
        · intro x hx y hy
          exact hs x (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hx)) y
            (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hy))
        · rw [hlen]; obtain ⟨m, hm⟩ := he; exact ⟨m - 1, by omega⟩
        · rw [hlen]; omega
      obtain ⟨hcost, hperf, hleast⟩ := hsub k hk
      have hx : others.getD k 0 = others[k] := by simp [List.getD_eq_getElem?_getD, hk]
      refine ⟨?_, ?_, ?_⟩
      · simp only; rw [edgesCost_cons, hcost]
      · unfold IsPerfectMatching at hperf ⊢
        simp only [List.flatMap_cons, List.cons_append, List.nil_append]
        rw [hx]
        exact List.Perm.cons a ((hperf.cons _).trans (List.getElem_cons_eraseIdx_perm hk))
      · intro M' hM'
        unfold IsPerfectMatching at hM'
        have hin : ∀ v ∈ M'.flatMap (fun e => [e.1, e.2]), v ∈ a :: others :=
          fun v hv => hM'.subset hv
        obtain ⟨e, he', hae⟩ := List.mem_flatMap.mp (hM'.symm.subset List.mem_cons_self)
        have he1 : e.1 ∈ a :: others := hin _ (List.mem_flatMap.mpr ⟨e, he', by simp⟩)
        have he2 : e.2 ∈ a :: others := hin _ (List.mem_flatMap.mpr ⟨e, he', by simp⟩)
        have hsplit : M'.Perm (e :: M'.erase e) := List.perm_cons_erase he'
        have hflat := hsplit.flatMap_right (fun e => [e.1, e.2])
        simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hflat
        obtain ⟨y, hpair, hdy⟩ : ∃ y,
            (e.1 :: e.2 :: (M'.erase e).flatMap (fun e => [e.1, e.2])).Perm
              (a :: y :: (M'.erase e).flatMap (fun e => [e.1, e.2])) ∧
            D.d e.1 e.2 = D.d a y := by
          rcases List.mem_cons.mp hae with h | h
          · exact ⟨e.2, by rw [← h], by rw [← h]⟩
          · have h2 : a = e.2 := by simpa using h
            refine ⟨e.1, by rw [h2]; exact List.Perm.swap _ _ _, ?_⟩
            rw [h2]; exact hs _ he1 _ he2
        have hrest : (y :: (M'.erase e).flatMap (fun e => [e.1, e.2])).Perm others :=
          (hpair.symm.trans (hflat.symm.trans hM')).cons_inv
        have hy : y ∈ others := hrest.subset List.mem_cons_self
        have hj := List.idxOf_lt_length_of_mem hy
        have hyj : others[others.idxOf y] = y := List.getElem_idxOf hj
        have hF : IsPerfectMatching (others.eraseIdx (others.idxOf y)) (M'.erase e) := by
          unfold IsPerfectMatching
          apply List.Perm.cons_inv (a := y)
          refine hrest.trans ?_
          have := List.getElem_cons_eraseIdx_perm hj
          rw [hyj] at this
          exact this.symm
        obtain ⟨hcost', _, hleast'⟩ := hsub _ hj
        have h1 := hle' _ hj
        have hgy : others.getD (others.idxOf y) 0 = y := by
          simp [List.getD_eq_getElem?_getD, hj, hyj]
        rw [hgy] at h1
        have h2 := hleast' _ hF
        have h3 := edgesCost_perm D hsplit
        rw [edgesCost_cons, hdy] at h3
        simp only at h1 ⊢
        rw [edgesCost_cons, ← hcost]
        linarith

/-- **The reference matching is a minimum-weight perfect matching** on an even number of points
between which the distances are symmetric, and its first part is its total. -/
theorem minMatching_isMinMatching (D : DistanceTable) (l : List ℕ)
    (hs : ∀ a ∈ l, ∀ b ∈ l, D.d a b = D.d b a) (he : Even l.length) :
    (minMatching D l).1 = edgesCost D (minMatching D l).2 ∧
      IsMinMatching D l (minMatching D l).2 :=
  minMatching_spec D _ l rfl hs he

/-- **The multigraph Christofides walks, from a given matching `M`**: the tree's edges, then
`M`'s, by their smaller point. -/
def christofidesEdgesWith (D : DistanceTable) (M : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  tree D ++ (M.insertionSort fun e f => e.1 ≤ f.1)

/-- Hierholzer's walk on Christofides' multigraph from the matching `M`, from the depot. -/
def christofidesWalkWith (D : DistanceTable) (M : List (ℕ × ℕ)) : List ℕ × List ℕ :=
  hierholzer (christofidesEdgesWith D M) 0

/-- **Christofides' tour from the matching `M`**: the shortcut of the walk. -/
def christofidesWith (D : DistanceTable) (M : List (ℕ × ℕ)) : List ℕ :=
  shortcut (christofidesWalkWith D M).1

/-- **The multigraph Christofides walks**: the tree's edges, then the matching's, by their smaller
point. -/
def christofidesEdges (D : DistanceTable) : List (ℕ × ℕ) :=
  christofidesEdgesWith D (minMatching D (oddPoints D)).2

/-- Hierholzer's walk on Christofides' multigraph, from the depot. -/
def christofidesWalk (D : DistanceTable) : List ℕ × List ℕ :=
  christofidesWalkWith D (minMatching D (oddPoints D)).2

/-- **Christofides' tour**: the shortcut of the walk. -/
def christofides (D : DistanceTable) : List ℕ := christofidesWith D (minMatching D (oddPoints D)).2

/-- Argued, not proved: on a metric, twice the minimum matching on the tree's odd-degree points
costs at most every tour, an optimal one included. The optimal tour shortcut to the odd-degree
points costs at most the tour, by the triangle inequality, and its edges, taken alternately, are
two perfect matchings on them, each costing at least the minimum one (Williamson and Shmoys, *The
Design of Approximation Algorithms* (2011), proof of Theorem 2.13, pp. 46–47). -/
def ChristofidesMatchingBound : Prop :=
  ∀ D : DistanceTable, D.Metric → ∀ t, IsTour D t →
    2 * edgesCost D (minMatching D (oddPoints D)).2 ≤ walkCost D t

/-- Argued, not proved: on a metric with at least one point, Christofides' method gives a tour
that costs at most 3/2 of every tour. -/
def ChristofidesWithinThreeHalves : Prop :=
  ∀ D : DistanceTable, D.Metric → 0 < D.n →
    IsTour D (christofides D) ∧ ∀ t, IsTour D t → 2 * walkCost D (christofides D) ≤ 3 * walkCost D t

end AlgoDesign.Approx.Tour
