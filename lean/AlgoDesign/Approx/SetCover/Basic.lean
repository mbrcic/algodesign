/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.SetCover.Decide
public import Mathlib.NumberTheory.Harmonic.Int
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Greedy set cover: the charging argument

The proof form behind the bound. A replay (`Replay`) is a set of chosen sets with a price for every
element, 0 until it is covered; `Replay.take` adds one set and prices its newly covered elements at
its cost per newly covered element. `GreedyStep` is one step that takes a most cost-effective set,
under any tie rule, and `Reachable` collects the replays a run of such steps reaches. For every
reachable replay and every set `k`, the potential

  (prices already paid by `k`'s covered elements) + H(number of `k`'s uncovered elements) · cost k

never exceeds `H(|k|) · cost k` (`Reachable.potential`): when a step covers `e` of `k`'s `a`
uncovered elements, `k` was a candidate, so each new price is at most `cost k / a`, and
`(a - b) / a ≤ H(a) - H(b)` (`sub_div_le_harmonic_sub`). This is the charging bound of
Kleinberg and Tardos, (11.10), p. 615.

`replay L` replays an ordered list of chosen sets; when each set of the list was the most
cost-effective when it was taken (box invariant 2), the replay is reachable (`replay_reachable`),
and each element's replayed price is the cost per newly covered element of the set that covered it
(`replay_price`). `dual_le_cover` is weak duality for the covering problem on integral covers.
-/

@[expose] public section

namespace AlgoDesign.Approx.SetCover

open Finset

variable {U : Type*} [DecidableEq U] {m : ℕ}

/-- A replay of greedy steps: the chosen sets and a price for every element (0 until covered). -/
structure Replay (U : Type*) (m : ℕ) where
  /-- The chosen sets. -/
  chosen : Finset (Fin m)
  /-- Each element's price, 0 until it is covered. -/
  price : U → ℚ

section Defs

variable (S : Fin m → Finset U) (cost : Fin m → ℚ)

/-- The replay of nothing: no set chosen, every price 0. -/
def Replay.init : Replay U m := ⟨∅, fun _ => 0⟩

/-- Taking set `j`: it joins the chosen sets and its newly covered elements get price `ratio j`. -/
def Replay.take (st : Replay U m) (j : Fin m) : Replay U m :=
  ⟨insert j st.chosen, fun u => if u ∈ newly S st.chosen j then ratio S cost st.chosen j
    else st.price u⟩

/-- One greedy step, for any tie rule: `j` covers something new, and no set that covers something
new is more cost-effective. -/
def GreedyStep (st st' : Replay U m) : Prop :=
  ∃ j ∈ cand S st.chosen, (∀ k ∈ cand S st.chosen, ratio S cost st.chosen j ≤
    ratio S cost st.chosen k) ∧ st' = Replay.take S cost st j

/-- The replays a run of greedy steps reaches. -/
inductive Reachable : Replay U m → Prop
  | init : Reachable Replay.init
  | step {st st' : Replay U m} : Reachable st → GreedyStep S cost st st' → Reachable st'

/-- The replay of an ordered list of chosen sets. -/
def replay (L : List (Fin m)) : Replay U m := L.foldl (Replay.take S cost) Replay.init

end Defs

/-! ### Harmonic numbers -/

/-- `(a - b) / a ≤ H(a) - H(b)` for `b ≤ a`, `0 < a`: each of the `a - b` terms `1/i`, `b < i ≤ a`,
is at least `1/a`. -/
lemma sub_div_le_harmonic_sub {a b : ℕ} (hba : b ≤ a) (ha : 0 < a) :
    ((a : ℚ) - b) / a ≤ harmonic a - harmonic b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
  clear hba
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, harmonic_succ]
    rcases Nat.eq_zero_or_pos (b + d) with h0 | hpos
    · have hb : b = 0 := by omega
      have hd : d = 0 := by omega
      subst hb hd; simp
    have ih' := ih hpos
    push_cast at ih' ⊢
    have hbd : (0 : ℚ) < b + d := by exact_mod_cast hpos
    have key : ((b : ℚ) + d + 1 - b) / (b + d + 1) ≤
        ((b : ℚ) + d - b) / (b + d) + 1 / (b + d + 1) := by
      rw [div_add_div _ _ hbd.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (d : ℚ), (Nat.cast_nonneg b : (0 : ℚ) ≤ b)]
    calc ((b : ℚ) + d + 1 - b) / (b + d + 1) ≤ ((b : ℚ) + d - b) / (b + d) + 1 / (b + d + 1) := key
      _ ≤ (harmonic (b + d) - harmonic b) + 1 / (b + d + 1) := by gcongr
      _ = harmonic (b + d) + ((b : ℚ) + d + 1)⁻¹ - harmonic b := by ring

lemma harmonic_nonneg' (n : ℕ) : 0 ≤ harmonic n :=
  Finset.sum_nonneg fun i _ => by positivity

lemma harmonic_mono {a b : ℕ} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  have := sub_div_le_harmonic_sub h
  rcases Nat.eq_zero_or_pos b with hb | hb
  · have : a = 0 := by omega
    subst this hb; rfl
  have h1 := this hb
  have h2 : 0 ≤ ((b : ℚ) - a) / b := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    have : (a : ℚ) ≤ b := by exact_mod_cast h
    linarith
  linarith

/-! ### One step -/

section Step

variable (S : Fin m → Finset U) (cost : Fin m → ℚ)

lemma covered_insert (A : Finset (Fin m)) (j : Fin m) :
    covered S (insert j A) = covered S A ∪ newly S A j := by
  ext u
  simp only [covered, newly, Finset.biUnion_insert, Finset.mem_union, Finset.mem_sdiff]
  tauto

lemma disjoint_covered_newly (A : Finset (Fin m)) (j : Fin m) :
    Disjoint (covered S A) (newly S A j) :=
  Finset.disjoint_sdiff

lemma mem_cand {A : Finset (Fin m)} {j : Fin m} :
    j ∈ cand S A ↔ (newly S A j).Nonempty := by
  simp [cand]

lemma not_mem_of_cand {A : Finset (Fin m)} {j : Fin m} (hj : j ∈ cand S A) : j ∉ A := by
  intro hA
  obtain ⟨u, hu⟩ := (mem_cand S).mp hj
  simp only [newly, covered, Finset.mem_sdiff, Finset.mem_biUnion] at hu
  exact hu.2 ⟨j, hA, hu.1⟩

/-- **A set's key never falls**: with a non-negative cost, set `j`'s cost per newly covered
element after the sets `A` is at most its cost per newly covered element after more sets `B`,
while it still covers some new element. So a key computed earlier is a lower bound on the key
now, which is what lets a lazy priority queue recompute only the key on top. -/
theorem ratio_mono {A B : Finset (Fin m)} {j : Fin m} (hcost : 0 ≤ cost j) (hAB : A ⊆ B)
    (hB : (newly S B j).Nonempty) : ratio S cost A j ≤ ratio S cost B j := by
  have hsub : newly S B j ⊆ newly S A j :=
    Finset.sdiff_subset_sdiff le_rfl (Finset.biUnion_subset_biUnion_of_subset_left S hAB)
  have hpos : (0 : ℚ) < (newly S B j).card := by exact_mod_cast hB.card_pos
  exact div_le_div_of_nonneg_left hcost hpos (by exact_mod_cast Finset.card_le_card hsub)

lemma take_price_of_covered (st : Replay U m) (j : Fin m) {u : U}
    (hu : u ∈ covered S st.chosen) : (Replay.take S cost st j).price u = st.price u := by
  have : u ∉ newly S st.chosen j := fun h => Finset.disjoint_left.mp
    (disjoint_covered_newly S st.chosen j) hu h
  simp [Replay.take, this]

lemma take_price_of_newly (st : Replay U m) (j : Fin m) {u : U}
    (hu : u ∈ newly S st.chosen j) :
    (Replay.take S cost st j).price u = ratio S cost st.chosen j := by
  simp [Replay.take, hu]

end Step

/-! ### Invariants of every reachable replay -/

section Invariants

variable (S : Fin m → Finset U) (cost : Fin m → ℚ)

/-- Prices are non-negative when costs are. -/
lemma Reachable.price_nonneg (hcost : ∀ j, 0 ≤ cost j) {st : Replay U m}
    (h : Reachable S cost st) : ∀ u, 0 ≤ st.price u := by
  induction h with
  | init => intro u; simp [Replay.init]
  | step _ hstep ih =>
    obtain ⟨j, -, -, rfl⟩ := hstep
    intro u
    simp only [Replay.take]
    split_ifs
    · exact div_nonneg (hcost j) (Nat.cast_nonneg _)
    · exact ih u

/-- The charging potential for set `k`: the prices already paid by `k`'s covered elements, plus
`H(number of k's uncovered elements) · cost k`, never exceeds `H(|S k|) · cost k`. -/
lemma Reachable.potential (hcost : ∀ j, 0 ≤ cost j) {st : Replay U m} (h : Reachable S cost st)
    (k : Fin m) :
    ∑ u ∈ S k ∩ covered S st.chosen, st.price u +
        harmonic (S k \ covered S st.chosen).card * cost k ≤ harmonic (S k).card * cost k := by
  induction h with
  | init => simp [Replay.init, covered]
  | @step st st' _ hstep ih =>
    obtain ⟨j, hj, hmin, rfl⟩ := hstep
    set C := covered S st.chosen with hC
    set N := newly S st.chosen j with hNdef
    have hdisj : Disjoint C N := disjoint_covered_newly S st.chosen j
    change ∑ u ∈ S k ∩ covered S (insert j st.chosen), (Replay.take S cost st j).price u +
        harmonic (S k \ covered S (insert j st.chosen)).card * cost k ≤ _
    rw [covered_insert, ← hC, ← hNdef, Finset.inter_union_distrib_left,
      Finset.sum_union (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj))]
    rw [Finset.sum_congr rfl fun u hu =>
        take_price_of_covered S cost st j (Finset.mem_inter.mp hu).2,
      Finset.sum_congr rfl fun u hu =>
        take_price_of_newly S cost st j (Finset.mem_inter.mp hu).2,
      Finset.sum_const, nsmul_eq_mul]
    -- With X = S k \ C: |X| = |X \ N| + |X ∩ N|.
    have hXN : S k ∩ N = (S k \ C) ∩ N := by
      ext u; constructor
      · intro hu
        have hu' := Finset.mem_inter.mp hu
        have : u ∉ C := fun hc => Finset.disjoint_left.mp hdisj hc hu'.2
        exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu'.1, this⟩, hu'.2⟩
      · intro hu
        have hu' := Finset.mem_inter.mp hu
        exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hu'.1).1, hu'.2⟩
    have hXC : S k \ (C ∪ N) = (S k \ C) \ N := by
      ext u; simp [Finset.mem_sdiff]; tauto
    have hcard := Finset.card_sdiff_add_card_inter (S k \ C) N
    rw [hXC, hXN]
    set a := (S k \ C).card
    set b := ((S k \ C) \ N).card
    set e := ((S k \ C) ∩ N).card
    -- The step raises the potential by at most zero.
    suffices hstep : (e : ℚ) * ratio S cost st.chosen j + harmonic b * cost k ≤
        harmonic a * cost k by linarith
    rcases Nat.eq_zero_or_pos e with he | he
    · have : b = a := by omega
      rw [he, this]; simp
    -- `k` covers something new, so it is a candidate, and `ratio j ≤ cost k / a`.
    have ha : 0 < a := by omega
    have hk : k ∈ cand S st.chosen := by
      rw [mem_cand]
      obtain ⟨u, hu⟩ := Finset.card_pos.mp he
      have hu' := Finset.mem_inter.mp hu
      exact ⟨u, by simpa [newly, hC] using hu'.1⟩
    have hrk : ratio S cost st.chosen j ≤ cost k / a := by
      have := hmin k hk
      simpa [ratio, newly, hC] using this
    have hH := sub_div_le_harmonic_sub (show b ≤ a by omega) ha
    have hea : (e : ℚ) = a - b := by
      have : (a : ℚ) = b + e := by exact_mod_cast hcard.symm
      linarith
    have hapos : (0 : ℚ) < a := by exact_mod_cast ha
    calc (e : ℚ) * ratio S cost st.chosen j + harmonic b * cost k
        ≤ (e : ℚ) * (cost k / a) + harmonic b * cost k := by gcongr
      _ = ((a : ℚ) - b) / a * cost k + harmonic b * cost k := by rw [hea]; ring
      _ ≤ (harmonic a - harmonic b) * cost k + harmonic b * cost k := by
          gcongr; exact hcost k
      _ = harmonic a * cost k := by ring

end Invariants

/-! ### Replaying an ordered list of chosen sets -/

section Replaying

variable (S : Fin m → Finset U) (cost : Fin m → ℚ)

lemma replay_append (L : List (Fin m)) (j : Fin m) :
    replay S cost (L ++ [j]) = Replay.take S cost (replay S cost L) j := by
  simp [replay, List.foldl_append]

lemma replay_chosen (L : List (Fin m)) : (replay S cost L).chosen = L.toFinset := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L j ih =>
    rw [replay_append, List.toFinset_append, ← ih]
    ext i
    simp only [Replay.take, Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
      List.mem_singleton]
    tauto

/-- When each set of the list was the most cost-effective when it was taken, the replay is
reachable by greedy steps. -/
lemma replay_reachable (L : List (Fin m))
    (h : ∀ k (hk : k < L.length), L[k] ∈ cand S (L.take k).toFinset ∧
      ∀ j ∈ cand S (L.take k).toFinset,
        ratio S cost (L.take k).toFinset L[k] ≤ ratio S cost (L.take k).toFinset j) :
    Reachable S cost (replay S cost L) := by
  induction L using List.reverseRecOn with
  | nil => exact Reachable.init
  | append_singleton L j ih =>
    have hL : ∀ k (hk : k < L.length), L[k] ∈ cand S (L.take k).toFinset ∧
        ∀ i ∈ cand S (L.take k).toFinset,
          ratio S cost (L.take k).toFinset L[k] ≤ ratio S cost (L.take k).toFinset i := by
      intro k hk
      have := h k (by simp; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    have hj := h L.length (by simp)
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero, List.take_left'] at hj
    refine Reachable.step (ih hL) ?_
    rw [replay_append]
    exact ⟨j, by rw [replay_chosen]; exact hj.1,
      fun i hi => by rw [replay_chosen] at hi ⊢; exact hj.2 i hi, rfl⟩

/-- Each replayed price is the cost per newly covered element of the set that covered it, when it
was taken. -/
lemma replay_price (L : List (Fin m)) (k : ℕ) (hk : k < L.length) {u : U}
    (hu : u ∈ newly S (L.take k).toFinset L[k]) :
    (replay S cost L).price u = ratio S cost (L.take k).toFinset L[k] := by
  induction L using List.reverseRecOn with
  | nil => simp at hk
  | append_singleton L j ih =>
    rw [replay_append]
    rcases Nat.lt_or_ge k L.length with hlt | hge
    · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le] at hu ⊢
      have hcov : u ∈ covered S (replay S cost L).chosen := by
        rw [replay_chosen]
        have hu1 := (Finset.mem_sdiff.mp hu).1
        simp only [covered, Finset.mem_biUnion, List.mem_toFinset]
        exact ⟨L[k], List.getElem_mem hlt, hu1⟩
      rw [take_price_of_covered S cost _ j hcov]
      exact ih hlt hu
    · have hk' : k = L.length := by simp at hk; omega
      subst hk'
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hu ⊢
      rw [List.take_append_of_le_length (le_refl _), List.take_length] at hu ⊢
      rw [← replay_chosen S cost] at hu ⊢
      exact take_price_of_newly S cost _ j hu

end Replaying

/-! ### Weak duality on integral covers -/

omit [DecidableEq U] in
lemma card_le_maxSize (S : Fin m → Finset U) (k : Fin m) : (S k).card ≤ maxSize S :=
  Finset.le_sup (f := fun j => (S j).card) (Finset.mem_univ k)

omit [DecidableEq U] in
/-- Weak duality for the covering problem, on integral covers: the total of any dual feasible
prices is at most the cost of any cover. -/
lemma dual_le_cover [Fintype U] (S : Fin m → Finset U) (cost : Fin m → ℚ) (y : U → ℚ)
    (hy : DualFeasible S cost y) (A : Finset (Fin m)) (hA : IsCover S A) :
    ∑ u, y u ≤ setCost cost A := by
  classical
  obtain ⟨hy0, hy⟩ := hy
  calc ∑ u, y u ≤ ∑ u, ∑ j ∈ A, if u ∈ S j then y u else 0 := by
        refine Finset.sum_le_sum fun u _ => ?_
        obtain ⟨j, hjA, hju⟩ := hA u
        calc y u = if u ∈ S j then y u else 0 := by simp [hju]
          _ ≤ ∑ j ∈ A, if u ∈ S j then y u else 0 :=
            Finset.single_le_sum (f := fun j => if u ∈ S j then y u else 0)
              (fun i _ => by split_ifs <;> simp [hy0]) hjA
    _ = ∑ j ∈ A, ∑ u ∈ S j, y u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter]
        congr 1; ext u; simp
    _ ≤ setCost cost A := Finset.sum_le_sum fun j _ => hy j

end AlgoDesign.Approx.SetCover
