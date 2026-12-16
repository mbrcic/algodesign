/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.Tour.Euler
public import AlgoDesign.Approx.Tour.Shortcut
public import AlgoDesign.Approx.Tour.TreeBound
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The double tree

Sources: the chapter on approximation, "Double-tree algorithm"; Williamson and Shmoys, *The Design
of Approximation Algorithms* (2011), §2.4; Vazirani, *Approximation Algorithms* (2001), §3.2.

The double tree takes every edge of the cheapest spanning tree twice, the second copies numbered
after all first copies (`doubleTreeEdges`), walks Hierholzer's walk from the depot
(`doubleTreeWalk`), and shortcuts it (`doubleTree`). Every point of the doubled tree has even
degree and no edge is a loop, so the walk is a closed trail through every point; it costs the
edges it uses, at most twice the tree; the shortcut costs at most the walk; and the tree at most
every tour. So on a metric the double tree is a tour (`doubleTree_isTour`) costing at most twice
every tour, an optimal one included (`doubleTree_le_twice`).
-/

@[expose] public section

namespace AlgoDesign.Approx.Tour

open Finset AlgoDesign.Paths

/-- **The doubled tree**: the tree's edges, then their second copies. -/
def doubleTreeEdges (D : DistanceTable) : List (ℕ × ℕ) := tree D ++ tree D

/-- **Hierholzer's walk on the doubled tree**, from the depot: its points and the edges taken. -/
def doubleTreeWalk (D : DistanceTable) : List ℕ × List ℕ := hierholzer (doubleTreeEdges D) 0

/-- **The double tree's tour**: the shortcut of the walk. -/
def doubleTree (D : DistanceTable) : List ℕ := shortcut (doubleTreeWalk D).1

variable {D : DistanceTable}

lemma mem_tree {e : ℕ × ℕ} (he : e ∈ tree D) : e.1 < e.2 ∧ e.2 < D.n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have hks := (Kruskal.kruskal_cheapestForest (network_wellFormed D)).1.1
  exact mem_completeLinks.mp (network_ends (hks i hi))

lemma edgeAt_mem {E : List (ℕ × ℕ)} {k : ℕ} (hk : k < E.length) : edgeAt E k ∈ E := by
  simp only [edgeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

lemma mem_doubleTreeEdges {e : ℕ × ℕ} (he : e ∈ doubleTreeEdges D) : e.1 < e.2 ∧ e.2 < D.n := by
  rcases List.mem_append.mp he with he | he <;> exact mem_tree he

lemma doubleTree_noLoops : NoLoops (doubleTreeEdges D) := fun k hk h => by
  have := mem_doubleTreeEdges (edgeAt_mem hk)
  omega

lemma doubleTree_evenDegrees : EvenDegrees (doubleTreeEdges D) := by
  intro v
  have hlen : (doubleTreeEdges D).length = (tree D).length + (tree D).length := by
    simp [doubleTreeEdges]
  have hshift : ∀ x < (tree D).length,
      edgeAt (doubleTreeEdges D) ((tree D).length + x) = edgeAt (doubleTreeEdges D) x := by
    intro x hx
    simp only [edgeAt, doubleTreeEdges, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left hx]
  unfold unusedAt
  simp only [notMem_empty, not_false_eq_true, true_and]
  rw [card_eq_sum_ones, sum_filter, hlen, sum_range_add]
  have : ∀ x ∈ range (tree D).length,
      (if Touches (doubleTreeEdges D) ((tree D).length + x) v then 1 else 0) =
        (if Touches (doubleTreeEdges D) x v then 1 else 0) := by
    intro x hx
    simp only [Touches, hshift x (mem_range.mp hx)]
  rw [sum_congr rfl this]
  exact ⟨_, rfl⟩

lemma doubleTree_covers {v : ℕ} (hv : v < D.n) : v ∈ (doubleTreeWalk D).1 := by
  refine hierholzer_covers doubleTree_noLoops doubleTree_evenDegrees 0 v ?_
  have hsp := (Kruskal.kruskal_cheapestForest (network_wellFormed D)).1
  have hconn : (network D).g.Connected 0 v := by
    rcases Nat.eq_zero_or_pos v with rfl | hpos
    · exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single (Or.inl ?_)
      exact mem_completeLinks.mpr ⟨hpos, hv⟩
  have hj := hsp.2.1 0 v hconn
  refine Relation.EqvGen.mono (fun a b hab => ?_) _ _ hj
  exact List.mem_append_left _ hab

/-- Every point of a trail is its first point or an end of one of its edges. -/
lemma trail_points {E : List (ℕ × ℕ)} : ∀ {P es : List ℕ}, Trail E P es →
    ∀ x ∈ P, x = P.headD 0 ∨ ∃ k ∈ es, Touches E k x
  | [_], [], _, x, hx => Or.inl (by simpa using hx)
  | a :: b :: P, k :: es, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl rfl
    · rcases trail_points h.2 x hx with hb | ⟨k', hk', ht⟩
      · right
        refine ⟨k, by simp, ?_⟩
        rw [hb]
        exact (touches_iff_of_joinsEnds h.1 b).mpr (Or.inr rfl)
      · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', ht⟩
  | [], _, h, _, _ => by simp [Trail] at h
  | [_], _ :: _, h, _, _ => by simp [Trail] at h
  | _ :: _ :: _, [], h, _, _ => by simp [Trail] at h

/-- A trail costs the distances of its edges. -/
lemma walkCost_of_trail (hD : D.Metric) {E : List (ℕ × ℕ)} :
    ∀ {P es : List ℕ}, Trail E P es → (∀ x ∈ P, x < D.n) →
      walkCost D P = (es.map fun k => D.d (edgeAt E k).1 (edgeAt E k).2).sum
  | [_], [], _, _ => by simp [walkCost]
  | a :: b :: P, k :: es, h, hlt => by
    simp only [walkCost, List.map_cons, List.sum_cons]
    rw [walkCost_of_trail hD h.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))]
    congr 1
    rcases h.1 with he | he <;> rw [he]
    exact (hD.1 a b (hlt a (by simp)) (hlt b (by simp))).2
  | [], _, h, _ => by simp [Trail] at h
  | [_], _ :: _, h, _ => by simp [Trail] at h
  | _ :: _ :: _, [], h, _ => by simp [Trail] at h

lemma sum_range_edgeAt (f : ℕ × ℕ → ℤ) : ∀ E : List (ℕ × ℕ),
    ∑ k ∈ range E.length, f (edgeAt E k) = (E.map f).sum
  | [] => by simp
  | e :: E => by
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← sum_range_edgeAt f E,
      add_comm]
    rfl

/-- The double tree's walk is a closed trail from the depot through every point, all of them points
of the table. -/
lemma doubleTreeWalk_facts (hn : 0 < D.n) :
    Trail (doubleTreeEdges D) (doubleTreeWalk D).1 (doubleTreeWalk D).2 ∧
      (doubleTreeWalk D).2.Nodup ∧ (∀ k ∈ (doubleTreeWalk D).2, k < (doubleTreeEdges D).length) ∧
      (doubleTreeWalk D).1.head? = some 0 ∧ (doubleTreeWalk D).1.getLast? = some 0 ∧
      (∀ x ∈ (doubleTreeWalk D).1, x < D.n) ∧ ∀ x < D.n, x ∈ (doubleTreeWalk D).1 := by
  obtain ⟨htr, hnd, hlt⟩ := hierholzer_trail doubleTree_noLoops doubleTree_evenDegrees 0
  obtain ⟨hh, hl⟩ := hierholzer_closed doubleTree_noLoops doubleTree_evenDegrees 0
  refine ⟨htr, hnd, hlt, hh, hl, fun x hx => ?_, fun x hx => doubleTree_covers hx⟩
  rcases trail_points htr x hx with h | ⟨k, hk, ht⟩
  · rw [h, List.headD_eq_head?_getD, hh]; exact hn
  · have he := mem_doubleTreeEdges (edgeAt_mem (hlt k hk))
    rcases ht with ht | ht <;> omega

/-- **The double tree is a tour**, on a table with at least one point. -/
theorem doubleTree_isTour (hn : 0 < D.n) : IsTour D (doubleTree D) := by
  obtain ⟨-, -, -, hh, -, hlt, hall⟩ := doubleTreeWalk_facts (D := D) hn
  set P := (doubleTreeWalk D).1
  obtain ⟨rest, hP⟩ : ∃ rest, P = 0 :: rest := by
    cases hc : P with
    | nil => rw [hc] at hh; simp at hh
    | cons a rest => rw [hc] at hh; simp only [List.head?_cons, Option.some.injEq] at hh;
                     exact ⟨rest, by rw [hh]⟩
  have hshort : doubleTree D = firstVisits [] P ++ [0] := by
    unfold doubleTree shortcut
    rw [show (doubleTreeWalk D).1 = P from rfl, hP]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hshort, hP]; simp [firstVisits]
  · rw [hshort]; simp
  · rw [hshort, List.dropLast_concat]
    refine (List.perm_ext_iff_of_nodup (nodup_firstVisits [] P) List.nodup_range).mpr ?_
    intro x
    rw [mem_firstVisits, List.mem_range]
    exact ⟨fun h => hlt x h.1, fun h => ⟨hall x h, by simp⟩⟩

/-- **The double tree costs at most twice every tour**, an optimal one included, on a metric. -/
theorem doubleTree_le_twice (hD : D.Metric) {t : List ℕ} (ht : IsTour D t) :
    walkCost D (doubleTree D) ≤ 2 * walkCost D t := by
  rcases Nat.eq_zero_or_pos D.n with h0 | hn
  · -- no point: every tour is one point, and the double tree costs nothing
    have : walkCost D (doubleTree D) = 0 := by
      have htree : tree D = [] := by
        rcases ht2 : tree D with _ | ⟨e, T⟩
        · rfl
        · have := mem_tree (D := D) (e := e) (by rw [ht2]; simp)
          omega
      have hr : D.rows = [] := List.eq_nil_of_length_eq_zero h0
      simp [doubleTree, doubleTreeWalk, doubleTreeEdges, htree, hierholzer, walk, splice,
        lastFree, pick, shortcut, firstVisits, walkCost, DistanceTable.d, hr]
    have hdrop : t.dropLast = [] := by
      have := ht.2.2
      rw [h0, List.range_zero] at this
      exact List.perm_nil.mp this
    have htne : t ≠ [] := by rintro rfl; simp [IsTour] at ht
    have ht1 : t = [t.getLast htne] := by
      conv => lhs; rw [← List.dropLast_append_getLast htne, hdrop]
      rfl
    rw [ht1]
    simp [walkCost, this]
  obtain ⟨htr, hnd, hlt, hh, hl, hpts, -⟩ := doubleTreeWalk_facts (D := D) hn
  set P := (doubleTreeWalk D).1
  set c : ℕ → ℤ := fun k => D.d (edgeAt (doubleTreeEdges D) k).1 (edgeAt (doubleTreeEdges D) k).2
  have hc0 : ∀ k ∈ range (doubleTreeEdges D).length, 0 ≤ c k := by
    intro k hk
    have he := mem_doubleTreeEdges (edgeAt_mem (mem_range.mp hk))
    exact (hD.1 _ _ (by omega) he.2).1
  have hwalk : walkCost D P ≤ 2 * edgesCost D (tree D) := by
    rw [walkCost_of_trail hD htr hpts, ← List.sum_toFinset _ hnd]
    calc ∑ k ∈ (doubleTreeWalk D).2.toFinset, c k
        ≤ ∑ k ∈ range (doubleTreeEdges D).length, c k := by
          refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k hk _ => hc0 k hk)
          exact mem_range.mpr (hlt k (List.mem_toFinset.mp hk))
      _ = edgesCost D (doubleTreeEdges D) :=
          sum_range_edgeAt (fun e => D.d e.1 e.2) (doubleTreeEdges D)
      _ = 2 * edgesCost D (tree D) := by
          simp only [edgesCost, doubleTreeEdges, List.map_append, List.sum_append]; ring
  have hshort := shortcut_cost_le hD (w := P) (fun h => by simp [h] at hh) (by rw [hh, hl]) hpts
  have htree := tree_cost_le_tour hD ht
  unfold doubleTree
  linarith

end AlgoDesign.Approx.Tour
