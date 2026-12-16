/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Primal-dual vertex cover

Sources: the chapter on approximation, "Primal-dual approximation"; Kleinberg and Tardos, *Algorithm
Design* (2006), §11.4, the pricing method, pp. 618–623 ("Let S be the set of all tight nodes",
p. 621); Vazirani, *Approximation Algorithms* (2001), p. 128.

An instance (`Instance`) has vertices `0, …, n - 1`, each with a weight, and edges in a stated
order. Each edge has a price (its dual variable, `≥ 0`), and a vertex is tight when the prices of
its edges add up to its weight. The method (`primalDual`) takes the edges in order: an edge with an
endpoint in the cover gets price 0; otherwise its price rises until an endpoint is tight, and every
endpoint that became tight enters the cover. A loop `(u, u)` counts once at `u`, so its price rises
until `u` is tight.

`primalDual_covers` shows the answer is a vertex cover; `primalDual_pricesFeasible` that the
prices are dual feasible (no price negative, each vertex's prices at most its weight);
`primalDual_le_twice` that its weight is at most twice every vertex cover's, an optimal one
included (Kleinberg and Tardos, (11.14), p. 622: each cover vertex is tight, each price is counted
at most twice, and by weak duality the prices add up to at most every cover's weight). The bound
needs every weight non-negative.
-/

@[expose] public section

namespace AlgoDesign.Approx.PrimalDual

open Finset

/-- **A vertex cover instance**: the vertices' weights, vertex `v` weighing `weights[v]`, and the
edges in the stated order. -/
structure Instance where
  /-- Each vertex's weight. -/
  weights : List ℚ
  /-- The edges, in the stated order. -/
  edges : List (ℕ × ℕ)

namespace Instance

variable (I : Instance)

/-- Vertex `v`'s weight, 0 beyond the vertices. -/
def w (v : ℕ) : ℚ := I.weights.getD v 0

/-- Edge `j`, `(0, 0)` beyond the edges. -/
def edge (j : ℕ) : ℕ × ℕ := I.edges.getD j (0, 0)

/-- Every weight is non-negative. -/
def WeightsNonNegative : Prop := ∀ x ∈ I.weights, 0 ≤ x

/-- **A vertex cover**: every edge has an endpoint in `C`. -/
def IsVertexCover (C : Finset ℕ) : Prop := ∀ e ∈ I.edges, e.1 ∈ C ∨ e.2 ∈ C

instance (C : Finset ℕ) : Decidable (I.IsVertexCover C) := by
  unfold IsVertexCover; infer_instance

/-- The weight of the vertices `C`. -/
def weightOf (C : Finset ℕ) : ℚ := ∑ v ∈ C, I.w v

end Instance

/-- 1 when `v` is an endpoint of `e`, else 0: a loop counts once. -/
def inc (e : ℕ × ℕ) (v : ℕ) : ℚ := if v = e.1 ∨ v = e.2 then 1 else 0

/-- **A state of the method**: what each vertex's edges have paid so far, the cover in the order
its vertices entered, and the price of each edge taken so far. -/
structure State where
  /-- What each vertex's edges have paid so far. -/
  paid : ℕ → ℚ
  /-- The cover, in the order its vertices entered. -/
  cover : List ℕ
  /-- The price of each edge taken so far, in edge order. -/
  prices : List ℚ

/-- **One edge**: price 0 if an endpoint is in the cover; otherwise the price rises by the smaller
of the endpoints' slacks, and each endpoint that became tight enters, the first endpoint first. -/
def step (I : Instance) (s : State) (e : ℕ × ℕ) : State :=
  if e.1 ∈ s.cover ∨ e.2 ∈ s.cover then ⟨s.paid, s.cover, s.prices ++ [0]⟩
  else
    let r := min (I.w e.1 - s.paid e.1) (I.w e.2 - s.paid e.2)
    let paid := fun v => s.paid v + inc e v * r
    let tight := (if paid e.1 = I.w e.1 then [e.1] else []) ++
      (if e.2 ≠ e.1 ∧ paid e.2 = I.w e.2 then [e.2] else [])
    ⟨paid, s.cover ++ tight, s.prices ++ [r]⟩

/-- The start: nothing paid, an empty cover, no price. -/
def start : State := ⟨fun _ => 0, [], []⟩

/-- **Primal-dual vertex cover**: the edges in the stated order, one step each. -/
def primalDual (I : Instance) : State := I.edges.foldl (step I) start

/-- The state after the first `k` edges. -/
def run (I : Instance) (k : ℕ) : State := (I.edges.take k).foldl (step I) start

/-- What the prices `y` (one per edge, in edge order) put on vertex `v`. -/
def paidBy (I : Instance) (y : List ℚ) (v : ℕ) : ℚ :=
  ∑ j ∈ range I.edges.length, inc (I.edge j) v * y.getD j 0

/-- **Dual feasible prices** for the vertex cover problem: no price is negative, and the prices of
each vertex's edges add up to at most its weight. -/
def PricesFeasible (I : Instance) (y : List ℚ) : Prop :=
  (∀ j < I.edges.length, 0 ≤ y.getD j 0) ∧ ∀ v, paidBy I y v ≤ I.w v

/-! ### The invariant of the method -/

/-- The method's invariant after the first `k` edges: one price per edge taken, what each vertex
has paid is the prices of its edges, no price is negative, no vertex has paid more than its weight,
every cover vertex is tight, every edge taken has an endpoint in the cover, and no vertex entered
twice. -/
structure Inv (I : Instance) (k : ℕ) (s : State) : Prop where
  len : s.prices.length = k
  paid : ∀ v, s.paid v = ∑ j ∈ range k, inc (I.edge j) v * s.prices.getD j 0
  nonneg : ∀ j < k, 0 ≤ s.prices.getD j 0
  le : ∀ v, s.paid v ≤ I.w v
  tight : ∀ v ∈ s.cover, s.paid v = I.w v
  covered : ∀ j < k, (I.edge j).1 ∈ s.cover ∨ (I.edge j).2 ∈ s.cover
  nodup : s.cover.Nodup

lemma w_nonneg {I : Instance} (hw : I.WeightsNonNegative) (v : ℕ) : 0 ≤ I.w v := by
  unfold Instance.w
  rcases Nat.lt_or_ge v I.weights.length with h | h
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact hw _ (List.getElem_mem h)
  · simp [List.getD_eq_getElem?_getD, h]

lemma inv_start {I : Instance} (hw : I.WeightsNonNegative) : Inv I 0 start where
  len := rfl
  paid v := by simp [start]
  nonneg j hj := absurd hj (Nat.not_lt_zero _)
  le v := w_nonneg hw v
  tight v hv := by simp [start] at hv
  covered j hj := absurd hj (Nat.not_lt_zero _)
  nodup := List.nodup_nil

lemma getD_append_lt {l : List ℚ} {j : ℕ} (x : ℚ) (h : j < l.length) :
    (l ++ [x]).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h, List.getElem?_append_left]

lemma getD_append_eq {l : List ℚ} (x : ℚ) : (l ++ [x]).getD l.length 0 = x := by
  simp

lemma inv_step {I : Instance} {k : ℕ} {s : State} (h : Inv I k s) :
    Inv I (k + 1) (step I s (I.edge k)) := by
  set e := I.edge k with he
  unfold step
  split_ifs with hc
  · refine ⟨by simp [h.len], fun v => ?_, fun j hj => ?_, h.le, h.tight, fun j hj => ?_, h.nodup⟩
    · rw [Finset.sum_range_succ, ← h.len, getD_append_eq, mul_zero, add_zero, h.len, h.paid v]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [getD_append_lt _ (by rw [h.len]; exact Finset.mem_range.mp hj)]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [getD_append_lt _ (by rw [h.len]; exact hj)]; exact h.nonneg j hj
      · rw [← h.len, getD_append_eq]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h.covered j hj
      · exact hc
  · push Not at hc
    obtain ⟨h1, h2⟩ := hc
    set r := min (I.w e.1 - s.paid e.1) (I.w e.2 - s.paid e.2) with hr
    have hr0 : 0 ≤ r := _root_.le_min (by linarith [h.le e.1]) (by linarith [h.le e.2])
    have hinc1 : inc e e.1 = 1 := by simp [inc]
    have hinc2 : inc e e.2 = 1 := by simp [inc]
    have hout : ∀ v, v ≠ e.1 → v ≠ e.2 → inc e v = 0 := fun v a b => by simp [inc, a, b]
    have hcov : ∀ v ∈ s.cover, v ≠ e.1 ∧ v ≠ e.2 :=
      fun v hv => ⟨fun h' => h1 (h' ▸ hv), fun h' => h2 (h' ▸ hv)⟩
    refine ⟨by simp [h.len], fun v => ?_, fun j hj => ?_, fun v => ?_, fun v hv => ?_,
      fun j hj => ?_, ?_⟩
    · simp only
      rw [Finset.sum_range_succ, ← h.len, getD_append_eq, h.len, h.paid v]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [getD_append_lt _ (by rw [h.len]; exact Finset.mem_range.mp hj)]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [getD_append_lt _ (by rw [h.len]; exact hj)]; exact h.nonneg j hj
      · rw [← h.len, getD_append_eq]; exact hr0
    · simp only
      by_cases ha : v = e.1
      · subst ha; rw [hinc1]; have := min_le_left (I.w e.1 - s.paid e.1) (I.w e.2 - s.paid e.2)
        linarith
      by_cases hb : v = e.2
      · subst hb; rw [hinc2]; have := min_le_right (I.w e.1 - s.paid e.1) (I.w e.2 - s.paid e.2)
        linarith
      rw [hout v ha hb, zero_mul, add_zero]; exact h.le v
    · simp only [List.mem_append] at hv
      rcases hv with hv | hv | hv
      · obtain ⟨a, b⟩ := hcov v hv
        simp only
        rw [hout v a b, zero_mul, add_zero]; exact h.tight v hv
      · split_ifs at hv with ha
        · rw [List.mem_singleton] at hv; subst hv; exact ha
        · simp at hv
      · split_ifs at hv with hb
        · rw [List.mem_singleton] at hv; subst hv; exact hb.2
        · simp at hv
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rcases h.covered j hj with hc | hc
        · exact Or.inl (List.mem_append_left _ hc)
        · exact Or.inr (List.mem_append_left _ hc)
      · rcases min_choice (I.w e.1 - s.paid e.1) (I.w e.2 - s.paid e.2) with hm | hm
        · left
          refine List.mem_append_right _ (List.mem_append_left _ ?_)
          rw [ite_eq_left_of_eq_true _ _
            (eq_true (by simp only; rw [hinc1, one_mul, hr, hm]; ring))]
          exact List.mem_singleton_self _
        · by_cases hab : e.2 = e.1
          · left
            refine List.mem_append_right _ (List.mem_append_left _ ?_)
            rw [ite_eq_left_of_eq_true _ _
              (eq_true (by simp only; rw [hinc1, one_mul, hr, hm, hab]; ring))]
            exact List.mem_singleton_self _
          · right
            refine List.mem_append_right _ (List.mem_append_right _ ?_)
            rw [ite_eq_left_of_eq_true _ _
              (eq_true ⟨hab, by simp only; rw [hinc2, one_mul, hr, hm]; ring⟩)]
            exact List.mem_singleton_self _
    · refine List.nodup_append.mpr ⟨h.nodup, ?_, ?_⟩
      · split_ifs with ha hb
        · simp only [List.singleton_append, List.nodup_cons, List.mem_singleton,
            List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
          exact fun h' => hb.1 h'.symm
        all_goals simp
      · intro a ha b hb hab
        subst hab
        obtain ⟨x, y⟩ := hcov a ha
        split_ifs at hb <;> simp_all

lemma edge_mem {I : Instance} {j : ℕ} (hj : j < I.edges.length) : I.edge j ∈ I.edges := by
  simp only [Instance.edge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]
  exact List.getElem_mem hj

lemma run_succ (I : Instance) {k : ℕ} (hk : k < I.edges.length) :
    run I (k + 1) = step I (run I k) (I.edge k) := by
  simp only [run, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, Instance.edge,
    List.getD_eq_getElem?_getD, Option.getD_some]

lemma inv_run {I : Instance} (hw : I.WeightsNonNegative) :
    ∀ k ≤ I.edges.length, Inv I k (run I k) := by
  intro k
  induction k with
  | zero => intro _; exact inv_start hw
  | succ k ih =>
    intro hk
    rw [run_succ I (by omega)]
    exact inv_step (ih (by omega))

lemma primalDual_eq_run (I : Instance) : primalDual I = run I I.edges.length := by
  simp [primalDual, run]

lemma inv_primalDual {I : Instance} (hw : I.WeightsNonNegative) :
    Inv I I.edges.length (primalDual I) := by
  rw [primalDual_eq_run]
  exact inv_run hw _ le_rfl

/-- An edge's endpoints in a set of vertices count at most twice. -/
lemma sum_inc_le_two (e : ℕ × ℕ) (S : Finset ℕ) : ∑ v ∈ S, inc e v ≤ 2 := by
  simp only [inc]
  rw [Finset.sum_boole]
  have : S.filter (fun v => v = e.1 ∨ v = e.2) ⊆ {e.1, e.2} := by
    intro v hv
    simp only [Finset.mem_filter] at hv
    rcases hv.2 with h | h <;> simp [h]
  have h2 := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
  simp only [Finset.card_singleton] at h2
  exact_mod_cast h2

/-- An edge with an endpoint in a set of vertices counts there at least once. -/
lemma one_le_sum_inc (e : ℕ × ℕ) (S : Finset ℕ) (h : e.1 ∈ S ∨ e.2 ∈ S) :
    1 ≤ ∑ v ∈ S, inc e v := by
  have hnn : ∀ v ∈ S, 0 ≤ inc e v := fun v _ => by unfold inc; split_ifs <;> norm_num
  rcases h with h | h
  · exact le_of_eq_of_le (by simp [inc]) (Finset.single_le_sum hnn h)
  · exact le_of_eq_of_le (by simp [inc]) (Finset.single_le_sum hnn h)

/-- **Weak duality**: dual feasible prices add up to at most every vertex cover's weight. -/
theorem prices_le_cover {I : Instance} {y : List ℚ} (hy : PricesFeasible I y) {D : Finset ℕ}
    (hD : I.IsVertexCover D) : ∑ j ∈ range I.edges.length, y.getD j 0 ≤ I.weightOf D := by
  calc ∑ j ∈ range I.edges.length, y.getD j 0
      ≤ ∑ j ∈ range I.edges.length, y.getD j 0 * ∑ v ∈ D, inc (I.edge j) v := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        have := one_le_sum_inc (I.edge j) D (hD _ (edge_mem hj'))
        nlinarith [hy.1 j hj']
    _ = ∑ v ∈ D, paidBy I y v := by
        simp only [paidBy, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ ≤ I.weightOf D := Finset.sum_le_sum fun v _ => hy.2 v

/-- **The answer is a vertex cover.** -/
theorem primalDual_covers {I : Instance} (hw : I.WeightsNonNegative) :
    I.IsVertexCover (primalDual I).cover.toFinset := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have h := (inv_primalDual hw).covered j hj
  have he' : I.edge j = I.edges[j] := by
    simp [Instance.edge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [he'] at h
  simpa using h

/-- **The prices are dual feasible**, one per edge. -/
theorem primalDual_pricesFeasible {I : Instance} (hw : I.WeightsNonNegative) :
    (primalDual I).prices.length = I.edges.length ∧ PricesFeasible I (primalDual I).prices := by
  have h := inv_primalDual hw
  refine ⟨h.len, h.nonneg, fun v => ?_⟩
  rw [paidBy, ← h.paid v]
  exact h.le v

/-- The cover weighs at most twice what its prices add up to: each cover vertex is tight, and each
price is counted at most twice. -/
theorem primalDual_le_twice_prices {I : Instance} (hw : I.WeightsNonNegative) :
    I.weightOf (primalDual I).cover.toFinset ≤
      2 * ∑ j ∈ range I.edges.length, (primalDual I).prices.getD j 0 := by
  have h := inv_primalDual hw
  set s := primalDual I
  calc I.weightOf s.cover.toFinset
      = ∑ v ∈ s.cover.toFinset, s.paid v := by
        refine Finset.sum_congr rfl fun v hv => (h.tight v (List.mem_toFinset.mp hv)).symm
    _ = ∑ j ∈ range I.edges.length,
          s.prices.getD j 0 * ∑ v ∈ s.cover.toFinset, inc (I.edge j) v := by
        simp only [h.paid, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => mul_comm _ _
    _ ≤ ∑ j ∈ range I.edges.length, s.prices.getD j 0 * 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_left (sum_inc_le_two _ _)
          (h.nonneg j (Finset.mem_range.mp hj))
    _ = 2 * ∑ j ∈ range I.edges.length, s.prices.getD j 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Primal-dual vertex cover is within twice the optimum**: with non-negative weights, the cover
weighs at most twice every vertex cover, an optimal one included. -/
theorem primalDual_le_twice {I : Instance} (hw : I.WeightsNonNegative) {D : Finset ℕ}
    (hD : I.IsVertexCover D) : I.weightOf (primalDual I).cover.toFinset ≤ 2 * I.weightOf D := by
  have := prices_le_cover (primalDual_pricesFeasible hw).2 hD
  linarith [primalDual_le_twice_prices hw]

/-- **No vertex enters the cover twice.** -/
theorem primalDual_nodup {I : Instance} (hw : I.WeightsNonNegative) :
    (primalDual I).cover.Nodup :=
  (inv_primalDual hw).nodup

end AlgoDesign.Approx.PrimalDual
