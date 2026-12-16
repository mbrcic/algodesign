/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.Tour.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Tours of a metric: the tree bound

The cheapest spanning tree costs at most every tour (`tree_cost_le_tour`): a tour without its last
edge is a path through every point, whose links join every two points; a set of links that joins
every two points keeps doing so when a link that closes a cycle is dropped, so it contains a
spanning forest (`exists_spanningForest_sublist`), which costs no more, the costs being
non-negative; and Kruskal's tree is a cheapest spanning forest
(`Paths.Kruskal.kruskal_cheapestForest`).
-/

@[expose] public section

namespace AlgoDesign.Approx.Tour

open AlgoDesign.Paths AlgoDesign.Graphs

lemma mem_completeLinks {n : ℕ} {e : ℕ × ℕ} : e ∈ completeLinks n ↔ e.1 < e.2 ∧ e.2 < n := by
  obtain ⟨a, b⟩ := e
  simp only [completeLinks, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩; exact ⟨hij, hj⟩
  · rintro ⟨hab, hb⟩; exact ⟨a, by omega, b, ⟨hb, hab⟩, rfl, rfl⟩

variable {D : DistanceTable}

lemma network_wellFormed (D : DistanceTable) : (network D).WellFormed := by
  refine ⟨fun e he => ?_, by simp [network]⟩
  have := mem_completeLinks.mp he
  exact ⟨by simp only [network]; omega, this.2⟩

lemma network_ends {i : ℕ} (hi : i < (completeLinks D.n).length) :
    (network D).ends i ∈ completeLinks D.n := by
  rw [LinkNetwork.ends_of_lt (N := network D) hi]
  exact List.getElem_mem hi

lemma network_linkCost {i : ℕ} (hi : i < (completeLinks D.n).length) :
    (network D).linkCost i = D.d ((network D).ends i).1 ((network D).ends i).2 := by
  rw [LinkNetwork.ends_of_lt (N := network D) hi]
  simp [LinkNetwork.linkCost, network, List.getD_eq_getElem?_getD, hi]

/-- Dropping a link that closes a cycle keeps every pair the links join. -/
lemma joins_erase {N : LinkNetwork} {F : List ℕ} {i : ℕ}
    (hi : N.Joins (F.erase i) (N.ends i).1 (N.ends i).2) {u v : ℕ} (h : N.Joins F u v) :
    N.Joins (F.erase i) u v := by
  induction h with
  | rel a b hab =>
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hab
    by_cases hji : j = i
    · subst hji; rw [he] at hi; exact hi
    · exact Relation.EqvGen.rel _ _ (List.mem_map.mpr ⟨j, (List.mem_erase_of_ne hji).mpr hj, he⟩)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- **Links that join every two joined vertices contain a spanning forest.** -/
lemma exists_spanningForest_sublist (N : LinkNetwork) : ∀ (F : List ℕ),
    (∀ i ∈ F, i < N.g.links.length) → N.JoinsWhatGraphJoins F →
    ∃ G, G.Sublist F ∧ N.IsSpanningForest G := by
  intro F
  induction h : F.length using Nat.strong_induction_on generalizing F with
  | _ m ih =>
    intro hlt hj
    by_cases hc : N.ClosesNoCycle F
    · exact ⟨F, List.Sublist.refl F, hlt, hj, hc⟩
    · simp only [LinkNetwork.ClosesNoCycle, not_forall, not_not] at hc
      obtain ⟨i, hiF, hji⟩ := hc
      have hlen : (F.erase i).length < m := by
        rw [List.length_erase_of_mem hiF, ← h]
        have := List.length_pos_of_mem hiF
        omega
      obtain ⟨G, hG, hsp⟩ := ih _ hlen (F.erase i) rfl
        (fun j hj => hlt j (List.mem_of_mem_erase hj))
        (fun u v huv => joins_erase hji (hj u v huv))
      exact ⟨G, hG.trans (List.erase_sublist), hsp⟩

/-- The link id of the pair `a`, `b` in the complete graph. -/
def linkId (n a b : ℕ) : ℕ := (completeLinks n).idxOf (min a b, max a b)

/-- The links of a path's consecutive points. -/
def pathLinks (n : ℕ) : List ℕ → List ℕ
  | a :: b :: rest => linkId n a b :: pathLinks n (b :: rest)
  | _ => []

lemma linkId_spec {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    linkId n a b < (completeLinks n).length ∧
      (completeLinks n)[linkId n a b]? = some (min a b, max a b) := by
  have hmem : (min a b, max a b) ∈ completeLinks n := by
    rw [mem_completeLinks]; constructor <;> omega
  exact ⟨List.idxOf_lt_length_of_mem hmem, List.getElem?_idxOf hmem⟩

/-- The path's links, for a path of distinct points of the table. -/
lemma pathLinks_spec : ∀ (P : List ℕ), P.Nodup → (∀ x ∈ P, x < D.n) →
    (∀ i ∈ pathLinks D.n P, i < (completeLinks D.n).length) ∧
    (∀ x ∈ P, ∀ y ∈ P, (network D).Joins (pathLinks D.n P) x y) ∧
    (D.Metric → (network D).total (pathLinks D.n P) = walkCost D P)
  | [], _, _ => by simp [pathLinks, LinkNetwork.total, walkCost]
  | [a], _, _ => by
    refine ⟨by simp [pathLinks], ?_, by simp [pathLinks, LinkNetwork.total, walkCost]⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hx hy
    subst hx hy
    exact LinkNetwork.Joins.refl _ _
  | a :: b :: rest, hnd, hlt => by
    have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    have ha := hlt a (by simp)
    have hb := hlt b (by simp)
    obtain ⟨hid, hget⟩ := linkId_spec ha hb hab
    obtain ⟨h1, h2, h3⟩ := pathLinks_spec (b :: rest) (List.nodup_cons.mp hnd).2
      (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
    have hends : (network D).ends (linkId D.n a b) = (min a b, max a b) := by
      rw [LinkNetwork.ends_of_lt (N := network D) hid]
      exact Option.some.inj ((List.getElem?_eq_getElem hid).symm.trans hget)
    have hjab : (network D).Joins (pathLinks D.n (a :: b :: rest)) a b := by
      have := LinkNetwork.joins_of_mem (N := network D) (F := pathLinks D.n (a :: b :: rest))
        (i := linkId D.n a b) (by simp [pathLinks])
      rw [hends] at this
      rcases le_total a b with h | h
      · simpa [min_eq_left h, max_eq_right h] using this
      · simpa [min_eq_right h, max_eq_left h] using this.symm
    have hmono : ∀ {x y}, (network D).Joins (pathLinks D.n (b :: rest)) x y →
        (network D).Joins (pathLinks D.n (a :: b :: rest)) x y :=
      LinkNetwork.joins_mono (N := network D) (fun i hi => by simp [pathLinks, hi])
    have hto : ∀ x ∈ a :: b :: rest, (network D).Joins (pathLinks D.n (a :: b :: rest)) a x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact LinkNetwork.Joins.refl _ _
      · exact hjab.trans (hmono (h2 b (by simp) x hx))
    refine ⟨fun i hi => ?_, fun x hx y hy => (hto x hx).symm.trans (hto y hy), fun hD => ?_⟩
    · simp only [pathLinks, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact hid
      · exact h1 i hi
    · have hc : (network D).linkCost (linkId D.n a b) = D.d a b := by
        rw [network_linkCost hid, hends]
        rcases le_total a b with h | h
        · simp [min_eq_left h, max_eq_right h]
        · simp only [min_eq_right h, max_eq_left h]
          exact (hD.1 a b ha hb).2.symm
      simp only [pathLinks, LinkNetwork.total, List.map_cons, List.sum_cons, walkCost] at h3 ⊢
      rw [hc, h3 hD]

lemma walkCost_append_last (hD : D.Metric) (P : List ℕ) (x : ℕ) (hP : ∀ y ∈ P, y < D.n)
    (hx : P ≠ [] → x < D.n) : walkCost D P ≤ walkCost D (P ++ [x]) := by
  induction P with
  | nil => simp [walkCost]
  | cons a P ih =>
    cases P with
    | nil =>
      simp only [List.nil_append, List.cons_append, walkCost]
      have := (hD.1 a x (hP a (by simp)) (hx (by simp))).1
      linarith
    | cons b P =>
      simp only [List.cons_append, walkCost] at ih ⊢
      have := ih (fun y hy => hP y (List.mem_cons_of_mem _ hy)) (fun _ => hx (by simp))
      linarith

/-- **The cheapest spanning tree costs at most every tour.** -/
theorem tree_cost_le_tour (hD : D.Metric) {t : List ℕ} (ht : IsTour D t) :
    edgesCost D (tree D) ≤ walkCost D t := by
  obtain ⟨hhead, hlast, hperm⟩ := ht
  set P := t.dropLast
  have hPnd : P.Nodup := hperm.nodup_iff.mpr (List.nodup_range)
  have hPlt : ∀ x ∈ P, x < D.n := fun x hx => List.mem_range.mp (hperm.mem_iff.mp hx)
  have hPall : ∀ x < D.n, x ∈ P := fun x hx => hperm.mem_iff.mpr (List.mem_range.mpr hx)
  obtain ⟨hlt, hjoin, hcost⟩ := pathLinks_spec P hPnd hPlt
  have hjw : (network D).JoinsWhatGraphJoins (pathLinks D.n P) := by
    rw [LinkNetwork.joinsWhatGraphJoins_iff]
    intro i hi
    have he := mem_completeLinks.mp (network_ends (D := D) hi)
    exact hjoin _ (hPall _ (by omega)) _ (hPall _ he.2)
  obtain ⟨G, hG, hsp⟩ := exists_spanningForest_sublist (network D) _ hlt hjw
  have hk := (Kruskal.kruskal_cheapestForest (network_wellFormed D)).2 G hsp
  have htree : edgesCost D (tree D) = (network D).total (Kruskal.kruskal (network D)) := by
    have hks := (Kruskal.kruskal_cheapestForest (network_wellFormed D)).1.1
    simp only [edgesCost, tree, LinkNetwork.total, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    exact (network_linkCost (hks i hi)).symm
  have hGF : (network D).total G ≤ (network D).total (pathLinks D.n P) := by
    unfold LinkNetwork.total
    refine (hG.map _).sum_le_sum fun c hc => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    rw [network_linkCost (hlt i hi)]
    have he := mem_completeLinks.mp (network_ends (D := D) (hlt i hi))
    exact (hD.1 _ _ (by omega) he.2).1
  have htne : t ≠ [] := by rintro rfl; simp at hhead
  have ht : t = P ++ [0] := by
    rw [← List.dropLast_append_getLast htne]
    congr 2
    rw [List.getLast?_eq_some_getLast htne] at hlast
    exact Option.some.inj hlast
  have hn : P ≠ [] → 0 < D.n := by
    intro hP
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil P hP
    exact Nat.lt_of_le_of_lt (Nat.zero_le x) (hPlt x hx)
  rw [ht]
  calc edgesCost D (tree D) ≤ (network D).total G := by rw [htree]; exact hk
    _ ≤ (network D).total (pathLinks D.n P) := hGF
    _ = walkCost D P := hcost hD
    _ ≤ walkCost D (P ++ [0]) := walkCost_append_last hD P 0 hPlt hn

end AlgoDesign.Approx.Tour
