/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.LPRounding

/-!
# Primal-dual set cover

Sources: the chapter on approximation, "Primal-dual approximation"; Vazirani, *Approximation
Algorithms* (2001), Algorithm 15.2 and Theorem 15.3, p. 128; Kleinberg and Tardos, *Algorithm
Design* (2006), §11.4, the pricing method, pp. 618–623.

The instance is greedy set cover's (`SetCover.Instance`). Each element has a price (its dual
variable), and set `i`'s **slack** is its cost minus the prices of its elements; a set is tight when
its slack is 0. The method (`primalDualSetCover`) starts with every price 0 and nothing chosen, and
scans the elements in ascending order (`step`): an element already covered by a chosen set is
skipped; otherwise its price rises by the smallest slack among the sets containing it, and every
set containing it whose slack is now 0, not yet chosen, is chosen, in index order. The elements of
a chosen set are covered. An element in no set gets no raise (the smallest slack of no set is read
as 0); the bounds exclude that case by hypothesis.

`covers` shows the chosen sets cover every element when every element lies in some set (the set
with the smallest slack becomes tight and is chosen); `pricesFeasible` that the prices are dual
feasible, needing every cost non-negative (no raise exceeds a slack); `chosen_tight` that every
chosen set is tight at the end (a raised element lies in no chosen set); `le_f_prices` that the
chosen sets cost at most `f` times the prices' total, `f` the largest frequency (each chosen set's
cost is the prices of its elements, and each element's price is counted at most `f` times); and
`le_f_opt` that they cost at most `f` times every cover, an optimal one included, because dual
feasible prices add up to at most every cover's cost (`SetCover.dual_le_cover`: the cover counts
every element at least once, and each set's prices are at most its cost).
-/

@[expose] public section

namespace AlgoDesign.Approx.PrimalDualSetCover

open Finset AlgoDesign.Approx.SetCover AlgoDesign.Approx.LPRounding

variable (I : Instance)

/-- **A state of the method**: each element's price, and the chosen sets in the order they were
chosen. -/
structure State (I : Instance) where
  /-- Each element's price. -/
  price : Fin I.n → ℚ
  /-- The chosen sets, in the order they were chosen. -/
  chosen : List (Fin I.m)

/-- **Slack**: set `i`'s cost minus the prices `y` of its elements. -/
def slack (y : Fin I.n → ℚ) (i : Fin I.m) : ℚ := I.cost i - ∑ u ∈ I.sets i, y u

/-- The sets that contain element `e`, in index order. -/
def containingList (e : Fin I.n) : List (Fin I.m) :=
  (List.finRange I.m).filter fun i => e ∈ I.sets i

/-- The start: every price 0, nothing chosen. -/
def start : State I := ⟨fun _ => 0, []⟩

/-- **One element**: skipped if a chosen set covers it; otherwise its price rises by the smallest
slack among the sets containing it, and every set containing it whose slack is now 0, not yet
chosen, is chosen, in index order. -/
def step (s : State I) (e : Fin I.n) : State I :=
  if e ∈ covered I.sets s.chosen.toFinset then s
  else
    let δ := ((containingList I e).map (slack I s.price)).min?.getD 0
    let price := fun u => s.price u + if u = e then δ else 0
    ⟨price, s.chosen ++ (containingList I e).filter fun i => slack I price i = 0 ∧ i ∉ s.chosen⟩

/-- **Primal-dual set cover**: the elements in ascending order, one step each. -/
def primalDualSetCover : State I := (List.finRange I.n).foldl (step I) (start I)

variable {I}

/-! ### One step -/

lemma mem_containingList {e : Fin I.n} {i : Fin I.m} : i ∈ containingList I e ↔ e ∈ I.sets i := by
  simp [containingList]

lemma containingList_nodup (e : Fin I.n) : (containingList I e).Nodup :=
  (List.nodup_finRange I.m).filter _

/-- The raise is at most the slack of every set containing the element. -/
lemma raise_le (y : Fin I.n → ℚ) {e : Fin I.n} {i : Fin I.m} (hi : e ∈ I.sets i) :
    ((containingList I e).map (slack I y)).min?.getD 0 ≤ slack I y i := by
  have hmem : slack I y i ∈ (containingList I e).map (slack I y) :=
    List.mem_map_of_mem (mem_containingList.mpr hi)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem hmem)
  rw [hb, Option.getD_some]
  exact (List.min?_eq_some_iff.mp hb).2 _ hmem

/-- The raise is the slack of some set containing the element, when there is one. -/
lemma raise_eq (y : Fin I.n → ℚ) {e : Fin I.n} {i : Fin I.m} (hi : e ∈ I.sets i) :
    ∃ j, e ∈ I.sets j ∧ ((containingList I e).map (slack I y)).min?.getD 0 = slack I y j := by
  have hmem : slack I y i ∈ (containingList I e).map (slack I y) :=
    List.mem_map_of_mem (mem_containingList.mpr hi)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem hmem)
  obtain ⟨j, hj, hjb⟩ := List.mem_map.mp (List.min?_mem hb)
  exact ⟨j, mem_containingList.mp hj, by rw [hb, Option.getD_some, hjb]⟩

/-- Raising element `e`'s price by `δ` lowers the slack of each set containing `e` by `δ`. -/
lemma slack_raise (y : Fin I.n → ℚ) (e : Fin I.n) (δ : ℚ) (i : Fin I.m) :
    slack I (fun u => y u + if u = e then δ else 0) i =
      slack I y i - if e ∈ I.sets i then δ else 0 := by
  simp only [slack, Finset.sum_add_distrib, Finset.sum_ite_eq']
  ring

lemma step_of_covered {s : State I} {e : Fin I.n} (h : e ∈ covered I.sets s.chosen.toFinset) :
    step I s e = s := by
  simp [step, h]

/-- A step only appends to the chosen sets. -/
lemma step_prefix (s : State I) (e : Fin I.n) : ∃ l, (step I s e).chosen = s.chosen ++ l := by
  unfold step
  split_ifs
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩

lemma covered_mono {A B : List (Fin I.m)} (h : ∃ l, B = A ++ l) :
    covered I.sets A.toFinset ⊆ covered I.sets B.toFinset := by
  obtain ⟨l, rfl⟩ := h
  intro u hu
  simp only [covered, Finset.mem_biUnion, List.mem_toFinset] at hu ⊢
  obtain ⟨i, hi, hu⟩ := hu
  exact ⟨i, List.mem_append_left _ hi, hu⟩

/-- **After its step, an element that lies in some set is covered**: the set with the smallest
slack has slack 0 after the raise, and it was not chosen, since the element was not covered. -/
lemma step_covers (s : State I) {e : Fin I.n} {i : Fin I.m} (hi : e ∈ I.sets i) :
    e ∈ covered I.sets (step I s e).chosen.toFinset := by
  by_cases hc : e ∈ covered I.sets s.chosen.toFinset
  · rwa [step_of_covered hc]
  obtain ⟨j, hj, hδ⟩ := raise_eq s.price hi
  have hjs : j ∉ s.chosen := fun hjc => hc (by
    simp only [covered, Finset.mem_biUnion, List.mem_toFinset]; exact ⟨j, hjc, hj⟩)
  simp only [step, hc, ↓reduceIte]
  simp only [covered, Finset.mem_biUnion, List.mem_toFinset]
  refine ⟨j, List.mem_append_right _ (List.mem_filter.mpr ⟨mem_containingList.mpr hj, ?_⟩), hj⟩
  simp only [decide_eq_true_eq]
  refine ⟨?_, hjs⟩
  rw [slack_raise]
  simp only [hj, ↓reduceIte]
  rw [hδ, sub_self]

/-- **Chosen sets stay tight**: a new set is chosen only at slack 0, and a raised element lies in
no chosen set, so a chosen set's slack never moves again. -/
lemma step_tight {s : State I} (h : ∀ i ∈ s.chosen, slack I s.price i = 0) (e : Fin I.n) :
    ∀ i ∈ (step I s e).chosen, slack I (step I s e).price i = 0 := by
  by_cases hc : e ∈ covered I.sets s.chosen.toFinset
  · rwa [step_of_covered hc]
  intro i hi
  simp only [step, hc, ↓reduceIte, List.mem_append, List.mem_filter,
    decide_eq_true_eq] at hi ⊢
  rcases hi with hi | ⟨-, hi0, -⟩
  · have he : e ∉ I.sets i := fun he => hc (by
      simp only [covered, Finset.mem_biUnion, List.mem_toFinset]; exact ⟨i, hi, he⟩)
    rw [slack_raise]
    simp only [he, ↓reduceIte, sub_zero]
    exact h i hi
  · exact hi0

/-- No set is chosen twice. -/
lemma step_nodup {s : State I} (h : s.chosen.Nodup) (e : Fin I.n) : (step I s e).chosen.Nodup := by
  by_cases hc : e ∈ covered I.sets s.chosen.toFinset
  · rwa [step_of_covered hc]
  simp only [step, hc, ↓reduceIte]
  refine List.nodup_append.mpr ⟨h, (containingList_nodup e).filter _, ?_⟩
  intro a ha b hb hab
  subst hab
  simp only [List.mem_filter, decide_eq_true_eq] at hb
  exact hb.2.2 ha

/-- **Prices stay dual feasible**: no price is negative and no slack is negative. With every
slack non-negative the raise is non-negative, and it is at most the slack of every set containing
the element. -/
lemma step_feasible {s : State I}
    (h : (∀ u, 0 ≤ s.price u) ∧ ∀ i, 0 ≤ slack I s.price i) (e : Fin I.n) :
    (∀ u, 0 ≤ (step I s e).price u) ∧ ∀ i, 0 ≤ slack I (step I s e).price i := by
  by_cases hc : e ∈ covered I.sets s.chosen.toFinset
  · rwa [step_of_covered hc]
  set δ := ((containingList I e).map (slack I s.price)).min?.getD 0 with hδdef
  have hδ : 0 ≤ δ := by
    by_cases hin : ∃ i, e ∈ I.sets i
    · obtain ⟨i, hi⟩ := hin
      obtain ⟨j, -, hj⟩ := raise_eq s.price hi
      rw [hδdef, hj]; exact h.2 j
    · push Not at hin
      have : containingList I e = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun i hi => hin i (mem_containingList.mp hi)
      rw [hδdef, this]; simp
  simp only [step, hc, ↓reduceIte]
  refine ⟨fun u => ?_, fun i => ?_⟩
  · have := h.1 u
    split_ifs <;> linarith
  · rw [slack_raise]
    split_ifs with hi
    · rw [← hδdef]; linarith [raise_le s.price hi]
    · linarith [h.2 i]

/-! ### The whole run -/

lemma foldl_prefix (l : List (Fin I.n)) (s : State I) :
    ∃ r, (l.foldl (step I) s).chosen = s.chosen ++ r := by
  induction l generalizing s with
  | nil => exact ⟨[], by simp⟩
  | cons e l ih =>
    obtain ⟨r1, h1⟩ := step_prefix s e
    obtain ⟨r2, h2⟩ := ih (step I s e)
    exact ⟨r1 ++ r2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

lemma foldl_covers (l : List (Fin I.n)) (s : State I) (h : ∀ e, ∃ i, e ∈ I.sets i) :
    ∀ e ∈ l, e ∈ covered I.sets (l.foldl (step I) s).chosen.toFinset := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
    intro u hu
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hu with rfl | hu
    · obtain ⟨i, hi⟩ := h u
      exact covered_mono (foldl_prefix l _) (step_covers s hi)
    · exact ih _ u hu

lemma foldl_keeps {P : State I → Prop} (hP : ∀ s e, P s → P (step I s e)) (l : List (Fin I.n))
    (s : State I) (h : P s) : P (l.foldl (step I) s) := by
  induction l generalizing s with
  | nil => exact h
  | cons e l ih => exact ih _ (hP s e h)

/-- **The chosen sets cover every element**, when every element lies in some set. -/
theorem covers (h : ∀ e, ∃ i, e ∈ I.sets i) :
    IsCover I.sets (primalDualSetCover I).chosen.toFinset := by
  intro e
  have := foldl_covers (List.finRange I.n) (start I) h e (List.mem_finRange e)
  simpa [covered, primalDualSetCover] using this

/-- **Every chosen set is tight** at the end: its elements' prices add up to its cost. -/
theorem chosen_tight :
    ∀ i ∈ (primalDualSetCover I).chosen,
      ∑ u ∈ I.sets i, (primalDualSetCover I).price u = I.cost i := by
  have : ∀ i ∈ (primalDualSetCover I).chosen, slack I (primalDualSetCover I).price i = 0 :=
    foldl_keeps (P := fun s => ∀ i ∈ s.chosen, slack I s.price i = 0)
      (fun s e h => step_tight h e) (List.finRange I.n) (start I) (by simp [start])
  intro i hi
  have h0 := this i hi
  unfold slack at h0
  linarith

/-- **No set is chosen twice.** -/
theorem nodup : (primalDualSetCover I).chosen.Nodup :=
  foldl_keeps (P := fun s => s.chosen.Nodup) (fun _ e h => step_nodup h e) (List.finRange I.n)
    (start I) List.nodup_nil

/-- **The prices are dual feasible**: no price is negative, and the prices of each set's elements
add up to at most its cost. Needs every cost non-negative. -/
theorem pricesFeasible (hc : I.CostsNonNegative) :
    DualFeasible I.sets I.cost (primalDualSetCover I).price := by
  have : (∀ u, 0 ≤ (primalDualSetCover I).price u) ∧
      ∀ i, 0 ≤ slack I (primalDualSetCover I).price i :=
    foldl_keeps (P := fun s => (∀ u, 0 ≤ s.price u) ∧ ∀ i, 0 ≤ slack I s.price i)
      (fun s e h => step_feasible h e) (List.finRange I.n) (start I)
      ⟨fun _ => le_rfl, fun i => by simp [slack, start, hc i]⟩
  refine ⟨this.1, fun i => ?_⟩
  have := this.2 i
  unfold slack at this
  linarith

/-- **The chosen sets cost at most `f` times the prices' total**, `f` the largest frequency: each
chosen set's cost is the prices of its elements, and each element lies in at most `f` chosen sets,
so its price is counted at most `f` times. -/
theorem le_f_prices (hc : I.CostsNonNegative) :
    setCost I.cost (primalDualSetCover I).chosen.toFinset ≤
      maxFreq I * ∑ e, (primalDualSetCover I).price e := by
  set s := primalDualSetCover I
  have hy := (pricesFeasible hc).1
  calc setCost I.cost s.chosen.toFinset
      = ∑ i ∈ s.chosen.toFinset, ∑ u ∈ I.sets i, s.price u :=
        Finset.sum_congr rfl fun i hi => (chosen_tight i (List.mem_toFinset.mp hi)).symm
    _ = ∑ u, ∑ i ∈ s.chosen.toFinset, if u ∈ I.sets i then s.price u else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ ∑ u, ∑ i ∈ containing I u, s.price u := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [containing, Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => by split_ifs; exacts [hy u, le_rfl]
    _ = ∑ u, (freq I u : ℚ) * s.price u := by
        simp [freq, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u, (maxFreq I : ℚ) * s.price u := by
        refine Finset.sum_le_sum fun u _ => ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast freq_le_maxFreq u) (hy u)
    _ = maxFreq I * ∑ e, s.price e := by rw [Finset.mul_sum]

/-- **Primal-dual set cover is within `f` times every cover**, an optimal one included, `f` the
largest frequency: the chosen sets cost at most `f` times the prices' total, and dual feasible
prices add up to at most every cover's cost. Needs every cost non-negative. -/
theorem le_f_opt (hc : I.CostsNonNegative) {A : Finset (Fin I.m)} (hA : IsCover I.sets A) :
    setCost I.cost (primalDualSetCover I).chosen.toFinset ≤ maxFreq I * setCost I.cost A := by
  have h1 := le_f_prices hc (I := I)
  have h2 := dual_le_cover I.sets I.cost _ (pricesFeasible hc) A hA
  have hf : (0 : ℚ) ≤ maxFreq I := Nat.cast_nonneg _
  nlinarith

end AlgoDesign.Approx.PrimalDualSetCover
