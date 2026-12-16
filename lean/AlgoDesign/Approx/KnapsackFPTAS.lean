/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The knapsack FPTAS

Sources: the chapter on approximation, "Value scaling and the FPTAS" and the appendix "Why value
scaling keeps (1 − ε) × OPT"; Vazirani, *Approximation Algorithms* (2001), §8.2, p. 70; Williamson
and Shmoys, *The Design of Approximation Algorithms* (2011), §3.1, p. 68.

Items have values and weights; a packing (`IsPacking`) is a set of distinct items whose weights fit
the capacity. The method (`fptas`) drops the items heavier than the capacity (`kept`), sets
`K = ε · v_max / n` over the items left (`scale`), rounds each value down to `⌊v / K⌋` (`rv`),
fills the table of the least weight reaching each rounded value exactly, item by item, a tie
keeping the packing found first (`update`, `table`), and answers with the packing of the largest
rounded value whose weight fits (`best`).

The table is exact (`table_inv`): every entry is a packing of the items so far with that rounded
value and weight, and no packing of those items with the same rounded value is lighter. So the
answer fits (`fptas_fits`), and its value is at least `(1 − ε)` times every packing's
(`fptas_value_ge`): rounding loses less than `K` per item, `v_max` is a packing on its own, and
`n · K = ε · v_max`. The same rounding bounds every packing from above (`opt_lt_scaled_upper`):
it is worth less than `K` times the answer's rounded value plus the number of items kept.
-/

@[expose] public section

namespace AlgoDesign.Approx.KnapsackFPTAS

/-- **A knapsack instance**: each item's value and weight, the capacity, and `ε`. -/
structure Instance where
  /-- Each item's value. -/
  values : List ℚ
  /-- Each item's weight. -/
  weights : List ℚ
  /-- The capacity. -/
  capacity : ℚ
  /-- How far from the optimum the answer may be, as a fraction of it. -/
  eps : ℚ

namespace Instance

variable (I : Instance)

/-- Item `i`'s value. -/
def v (i : ℕ) : ℚ := I.values.getD i 0

/-- Item `i`'s weight. -/
def w (i : ℕ) : ℚ := I.weights.getD i 0

/-- The values, weights and capacity are non-negative, one weight per value, and `ε > 0`. -/
def WellFormed : Prop :=
  I.values.length = I.weights.length ∧ (∀ x ∈ I.values, 0 ≤ x) ∧ (∀ x ∈ I.weights, 0 ≤ x) ∧
    0 ≤ I.capacity ∧ 0 < I.eps

/-- **A packing**: distinct items whose weights fit the capacity. -/
def IsPacking (O : List ℕ) : Prop :=
  O.Nodup ∧ (∀ i ∈ O, i < I.values.length) ∧ (O.map I.w).sum ≤ I.capacity

/-- The items no heavier than the capacity, in increasing order. -/
def kept : List ℕ := (List.range I.values.length).filter fun i => I.w i ≤ I.capacity

/-- The largest value of an item kept, 0 for none. -/
def vmax : ℚ := (I.kept.map I.v).foldr max 0

/-- **The scale** `K = ε · v_max / n`, 0 when every value kept is 0. -/
def scale : ℚ := if I.vmax = 0 then 0 else I.eps * I.vmax / I.kept.length

/-- **Item `i`'s rounded value** `⌊v / K⌋`, 0 when `K` is 0. -/
def rv (i : ℕ) : ℕ := if I.scale = 0 then 0 else ⌊I.v i / I.scale⌋.toNat

/-- **One item**: each entry becomes the lighter of what it was and the entry `rv` below with the
item added, a tie keeping what it was. -/
def update (T : ℕ → Option (ℚ × List ℕ)) (i : ℕ) : ℕ → Option (ℚ × List ℕ) := fun r =>
  if I.rv i ≤ r then
    match T (r - I.rv i), T r with
    | some (w', S), none => some (w' + I.w i, S ++ [i])
    | some (w', S), some (w, S0) =>
      if w' + I.w i < w then some (w' + I.w i, S ++ [i]) else some (w, S0)
    | none, cur => cur
  else T r

/-- The empty table: rounded value 0 by no item. -/
def start : ℕ → Option (ℚ × List ℕ) := fun r => if r = 0 then some (0, []) else none

/-- **The table** after the items `L`. -/
def tableOf (L : List ℕ) : ℕ → Option (ℚ × List ℕ) := L.foldl I.update start

/-- **The table** after every item kept. -/
def table : ℕ → Option (ℚ × List ℕ) := I.tableOf I.kept

/-- The largest rounded value an item kept can add up to. -/
def total : ℕ := (I.kept.map I.rv).sum

/-- Whether entry `r` holds a packing that fits. -/
def Fits (r : ℕ) : Bool :=
  match I.table r with
  | some (w, _) => decide (w ≤ I.capacity)
  | none => false

/-- **The largest rounded value whose packing fits.** -/
def best : ℕ := ((List.range (I.total + 1)).filter I.Fits).foldr max 0

/-- **The knapsack FPTAS**: the items of the best entry. -/
def fptas : List ℕ :=
  match I.table I.best with
  | some (_, S) => S
  | none => []

end Instance

open Instance

variable {I : Instance}

lemma getD_nonneg {l : List ℚ} (h : ∀ x ∈ l, 0 ≤ x) (i : ℕ) : 0 ≤ l.getD i 0 := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact h _ (List.getElem_mem hi)
  · simp [List.getD_eq_getElem?_getD, hi]

lemma w_nonneg (hI : I.WellFormed) (i : ℕ) : 0 ≤ I.w i := getD_nonneg hI.2.2.1 i

lemma v_nonneg (hI : I.WellFormed) (i : ℕ) : 0 ≤ I.v i := getD_nonneg hI.2.1 i

variable (I) in
/-- **The table's invariant** after the items `L`: every entry is a packing of those items with
that rounded value and that weight, and no packing of those items with a rounded value is lighter
than its entry. -/
structure TableInv (L : List ℕ) (T : ℕ → Option (ℚ × List ℕ)) : Prop where
  sound : ∀ r w S, T r = some (w, S) →
    S.Sublist L ∧ (S.map I.rv).sum = r ∧ (S.map I.w).sum = w
  complete : ∀ U : List ℕ, U.Sublist L →
    ∃ w S, T (U.map I.rv).sum = some (w, S) ∧ w ≤ (U.map I.w).sum

lemma inv_start : TableInv I [] start := by
  refine ⟨fun r w S h => ?_, fun U hU => ?_⟩
  · unfold start at h
    split_ifs at h with hr
    · cases h; exact ⟨List.Sublist.slnil, by simp [hr], rfl⟩
  · rw [List.sublist_nil.mp hU]
    exact ⟨0, [], rfl, le_rfl⟩

/-- An update never makes an entry heavier. -/
lemma update_le (T : ℕ → Option (ℚ × List ℕ)) (i r : ℕ) {w : ℚ} {S : List ℕ}
    (h : T r = some (w, S)) : ∃ w' S', I.update T i r = some (w', S') ∧ w' ≤ w := by
  unfold update
  split_ifs with hr
  · rcases hT : T (r - I.rv i) with _ | ⟨w1, S1⟩
    · simp only [h]; exact ⟨w, S, rfl, le_rfl⟩
    · simp only [h]
      split_ifs with hlt
      · exact ⟨_, _, rfl, hlt.le⟩
      · exact ⟨w, S, rfl, le_rfl⟩
  · exact ⟨w, S, h, le_rfl⟩

lemma sublist_append_single {U L : List ℕ} {i : ℕ} (h : U.Sublist (L ++ [i])) :
    U.Sublist L ∨ ∃ U', U = U' ++ [i] ∧ U'.Sublist L := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.mp h
  rcases List.sublist_singleton.mp h₂ with rfl | rfl
  · left; simpa using h₁
  · right; exact ⟨l₁, rfl, h₁⟩

lemma inv_update {L : List ℕ} {T : ℕ → Option (ℚ × List ℕ)} {i : ℕ} (hT : TableInv I L T) :
    TableInv I (L ++ [i]) (I.update T i) := by
  refine ⟨fun r w S h => ?_, fun U hU => ?_⟩
  · unfold update at h
    split_ifs at h with hr
    · rcases hT1 : T (r - I.rv i) with _ | ⟨w1, S1⟩
      · simp only [hT1] at h
        obtain ⟨h1, h2, h3⟩ := hT.sound r w S h
        exact ⟨h1.trans (List.sublist_append_left _ _), h2, h3⟩
      · have hnew : (w1 + I.w i, S1 ++ [i]) = (w, S) →
            S.Sublist (L ++ [i]) ∧ (S.map I.rv).sum = r ∧ (S.map I.w).sum = w := by
          intro he
          cases he
          obtain ⟨h1, h2, h3⟩ := hT.sound _ _ _ hT1
          refine ⟨h1.append (List.Sublist.refl _), ?_, ?_⟩
          · simp [h2]; omega
          · simp [h3]
        rcases hT2 : T r with _ | ⟨w0, S0⟩
        · simp only [hT1, hT2, Option.some.injEq] at h
          exact hnew h
        · simp only [hT1, hT2] at h
          split_ifs at h with hlt
          · exact hnew (Option.some.inj h)
          · obtain ⟨h1, h2, h3⟩ := hT.sound r w S (hT2.trans h)
            exact ⟨h1.trans (List.sublist_append_left _ _), h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := hT.sound r w S h
      exact ⟨h1.trans (List.sublist_append_left _ _), h2, h3⟩
  · rcases sublist_append_single hU with hU | ⟨U', rfl, hU'⟩
    · obtain ⟨w, S, h, hw⟩ := hT.complete U hU
      obtain ⟨w', S', h', hw'⟩ := update_le (I := I) T i _ h
      exact ⟨w', S', h', hw'.trans hw⟩
    · obtain ⟨w1, S1, h1, hw1⟩ := hT.complete U' hU'
      have hsum : ((U' ++ [i]).map I.rv).sum = (U'.map I.rv).sum + I.rv i := by simp
      have hwsum : ((U' ++ [i]).map I.w).sum = (U'.map I.w).sum + I.w i := by simp
      rw [hsum, hwsum]
      unfold update
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Nat.add_sub_cancel, h1]
      rcases T ((U'.map I.rv).sum + I.rv i) with _ | ⟨w0, S0⟩
      · exact ⟨_, _, rfl, by linarith⟩
      · simp only
        split_ifs with hlt
        · exact ⟨_, _, rfl, by linarith⟩
        · exact ⟨_, _, rfl, by linarith⟩

lemma inv_foldl : ∀ (L M : List ℕ) (T : ℕ → Option (ℚ × List ℕ)), TableInv I M T →
    TableInv I (M ++ L) (L.foldl I.update T)
  | [], M, T, h => by simpa using h
  | i :: L, M, T, h => by
    have := inv_foldl L (M ++ [i]) (I.update T i) (inv_update h)
    simpa using this

lemma inv_tableOf (L : List ℕ) : TableInv I L (I.tableOf L) := by
  simpa [tableOf] using inv_foldl L [] start inv_start

lemma foldr_max_mem {α : Type*} [LinearOrder α] (z : α) : ∀ l : List α, l.foldr max z ∈ z :: l
  | [] => by simp
  | a :: l => by
    rw [List.foldr_cons]
    rcases le_total a (l.foldr max z) with h | h
    · rw [max_eq_right h]
      rcases List.mem_cons.mp (foldr_max_mem z l) with h' | h'
      · exact List.mem_cons.mpr (Or.inl h')
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')
    · rw [max_eq_left h]; simp

lemma le_foldr_max {α : Type*} [LinearOrder α] (z : α) : ∀ l : List α, ∀ x ∈ l, x ≤ l.foldr max z
  | [], _, h => by simp at h
  | a :: l, x, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max z l x h).trans (le_max_right _ _)

lemma le_sum_of_mem {f : ℕ → ℚ} : ∀ {l : List ℕ}, (∀ y ∈ l, 0 ≤ f y) → ∀ x ∈ l,
    f x ≤ (l.map f).sum
  | [], _, _, h => by simp at h
  | a :: l, hf, x, h => by
    simp only [List.map_cons, List.sum_cons]
    have hl : 0 ≤ (l.map f).sum := List.sum_nonneg (by
      intro c hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
      exact hf y (List.mem_cons_of_mem _ hy))
    rcases List.mem_cons.mp h with rfl | h
    · linarith
    · have := le_sum_of_mem (fun y hy => hf y (List.mem_cons_of_mem _ hy)) x h
      linarith [hf a (by simp)]

lemma mem_kept {i : ℕ} : i ∈ I.kept ↔ i < I.values.length ∧ I.w i ≤ I.capacity := by
  simp [kept]

lemma v_le_vmax {i : ℕ} (hi : i ∈ I.kept) : I.v i ≤ I.vmax :=
  le_foldr_max 0 _ _ (List.mem_map_of_mem hi)

lemma vmax_nonneg : 0 ≤ I.vmax := by
  unfold vmax
  induction I.kept.map I.v with
  | nil => exact le_rfl
  | cons a l ih => rw [List.foldr_cons]; exact le_max_of_le_right ih

lemma scale_nonneg (hI : I.WellFormed) : 0 ≤ I.scale := by
  unfold scale
  split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg hI.2.2.2.2.le vmax_nonneg) (Nat.cast_nonneg _)

/-- Rounding down: `K · ⌊v / K⌋ ≤ v`. -/
lemma scale_mul_rv_le (hI : I.WellFormed) (i : ℕ) : I.scale * I.rv i ≤ I.v i := by
  unfold rv
  split_ifs with h
  · simp [v_nonneg hI]
  · have hK : 0 < I.scale := lt_of_le_of_ne (scale_nonneg hI) (Ne.symm h)
    have hf : (0 : ℤ) ≤ ⌊I.v i / I.scale⌋ := Int.floor_nonneg.mpr (div_nonneg (v_nonneg hI i) hK.le)
    have hc : ((⌊I.v i / I.scale⌋.toNat : ℕ) : ℚ) = (⌊I.v i / I.scale⌋ : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hf]
    rw [hc]
    have := Int.floor_le (I.v i / I.scale)
    calc I.scale * (⌊I.v i / I.scale⌋ : ℚ) ≤ I.scale * (I.v i / I.scale) :=
          mul_le_mul_of_nonneg_left this hK.le
      _ = I.v i := by field_simp

/-- Rounding down loses less than `K`: `v - K ≤ K · ⌊v / K⌋`, for an item kept. -/
lemma sub_scale_le (hI : I.WellFormed) {i : ℕ} (hi : i ∈ I.kept) :
    I.v i - I.scale ≤ I.scale * I.rv i := by
  unfold rv
  split_ifs with h
  · have hv : I.v i ≤ 0 := by
      have := v_le_vmax hi
      unfold scale at h
      split_ifs at h with hm
      · linarith
      · exfalso
        have hk : I.kept ≠ [] := List.ne_nil_of_mem hi
        have : (0 : ℚ) < I.kept.length := by exact_mod_cast List.length_pos_of_ne_nil hk
        have := div_ne_zero (mul_ne_zero hI.2.2.2.2.ne' hm) this.ne'
        exact this h
    simp [h]; linarith
  · have hK : 0 < I.scale := lt_of_le_of_ne (scale_nonneg hI) (Ne.symm h)
    have hf : (0 : ℤ) ≤ ⌊I.v i / I.scale⌋ := Int.floor_nonneg.mpr (div_nonneg (v_nonneg hI i) hK.le)
    have hc : ((⌊I.v i / I.scale⌋.toNat : ℕ) : ℚ) = (⌊I.v i / I.scale⌋ : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hf]
    rw [hc]
    have := Int.lt_floor_add_one (I.v i / I.scale)
    have h2 : I.v i < I.scale * ((⌊I.v i / I.scale⌋ : ℚ) + 1) := by
      rw [div_lt_iff₀ hK] at this; linarith
    linarith

/-- The best entry holds the answer, a packing that fits. -/
lemma table_best (hI : I.WellFormed) : ∃ w, I.table I.best = some (w, I.fptas) ∧
    w ≤ I.capacity ∧ ∀ r ≤ I.total, I.Fits r = true → r ≤ I.best := by
  have hinv := inv_tableOf (I := I) I.kept
  set l := (List.range (I.total + 1)).filter I.Fits
  have h0 : 0 ∈ l := by
    obtain ⟨w, S, h, hw⟩ := hinv.complete [] (List.nil_sublist _)
    simp only [List.map_nil, List.sum_nil] at h hw
    simp only [l, List.mem_filter, List.mem_range, Fits, table, h]
    exact ⟨by omega, decide_eq_true (hw.trans hI.2.2.2.1)⟩
  have hmem : I.best ∈ l := by
    rcases List.mem_cons.mp (foldr_max_mem 0 l) with h | h
    · unfold best; rw [h]; exact h0
    · exact h
  simp only [l, List.mem_filter, List.mem_range, Fits] at hmem
  obtain ⟨-, hfits⟩ := hmem
  rcases ht : I.table I.best with _ | ⟨w, S⟩
  · simp [ht] at hfits
  · refine ⟨w, ?_, ?_, fun r hr hf => le_foldr_max 0 l r ?_⟩
    · simp [fptas, ht]
    · simp only [ht, decide_eq_true_eq] at hfits; exact hfits
    · simp only [l, List.mem_filter, List.mem_range]; exact ⟨by omega, hf⟩

/-- **The answer fits**: a packing of the items kept, its weight at most the capacity. -/
theorem fptas_fits (hI : I.WellFormed) : I.IsPacking I.fptas := by
  obtain ⟨w, h, hw, -⟩ := table_best hI
  obtain ⟨h1, -, h3⟩ := (inv_tableOf (I := I) I.kept).sound _ _ _ h
  refine ⟨h1.nodup (List.Nodup.filter _ List.nodup_range), fun i hi => ?_, h3 ▸ hw⟩
  exact (mem_kept.mp (h1.subset hi)).1

/-- **The answer is within `(1 − ε)` of every packing**, an optimal one included. -/
theorem fptas_value_ge (hI : I.WellFormed) {O : List ℕ} (hO : I.IsPacking O) :
    (1 - I.eps) * (O.map I.v).sum ≤ (I.fptas.map I.v).sum := by
  have hinv := inv_tableOf (I := I) I.kept
  obtain ⟨w, hbest, hw, hmax⟩ := table_best hI
  obtain ⟨hSsub, hSrv, -⟩ := hinv.sound _ _ _ hbest
  set S := I.fptas
  set K := I.scale
  have hK := scale_nonneg (I := I) hI
  -- every packing is a packing of the items kept, and is worth at most K per item more than
  -- K times its rounded value
  have hbound : ∀ P : List ℕ, I.IsPacking P →
      (P.map I.v).sum - P.length * K ≤ (S.map I.v).sum := by
    intro P hP
    have hsub : P ⊆ I.kept := by
      intro i hi
      refine mem_kept.mpr ⟨hP.2.1 i hi, ?_⟩
      exact (le_sum_of_mem (fun y _ => w_nonneg hI y) i hi).trans hP.2.2
    obtain ⟨U, hUP, hU⟩ := List.subperm_of_subset hP.1 hsub
    have hrvU : (U.map I.rv).sum = (P.map I.rv).sum := (hUP.map _).sum_eq
    obtain ⟨wU, SU, hTU, hwU⟩ := hinv.complete U hU
    have hfitsU : I.Fits (U.map I.rv).sum = true := by
      simp only [Fits, table, hTU, decide_eq_true_eq]
      rw [(hUP.map I.w).sum_eq] at hwU
      exact hwU.trans hP.2.2
    have hle : (U.map I.rv).sum ≤ I.total := by
      unfold total
      exact (hU.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
    have hrv : (P.map I.rv).sum ≤ I.best := hrvU ▸ hmax _ hle hfitsU
    -- the answer is worth at least K times its rounded value
    have h1 : K * I.best ≤ (S.map I.v).sum := by
      rw [← hSrv, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
      exact List.sum_le_sum (fun i _ => scale_mul_rv_le hI i)
    -- each item of the packing loses less than K in rounding
    have h2 : (P.map I.v).sum - P.length * K ≤ K * (P.map I.rv).sum := by
      rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
      have : ∀ i ∈ P, I.v i - K ≤ K * I.rv i := fun i hi => sub_scale_le hI (hsub hi)
      have h3 := List.sum_le_sum this
      have hsplit : ∀ Q : List ℕ,
          (Q.map fun i => I.v i - K).sum = (Q.map I.v).sum - Q.length * K := by
        intro Q
        induction Q with
        | nil => simp
        | cons a Q ih =>
          simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring
      rw [← hsplit]
      refine le_of_le_of_eq h3 ?_
      simp
    have h4 : K * ((P.map I.rv).sum : ℚ) ≤ K * I.best :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hrv) hK
    linarith
  have hS0 : 0 ≤ (S.map I.v).sum :=
    List.sum_nonneg (by intro c hc; obtain ⟨y, -, rfl⟩ := List.mem_map.mp hc; exact v_nonneg hI y)
  have hO0 : 0 ≤ (O.map I.v).sum :=
    List.sum_nonneg (by intro c hc; obtain ⟨y, -, rfl⟩ := List.mem_map.mp hc; exact v_nonneg hI y)
  have hε := hI.2.2.2.2
  by_cases hε1 : 1 ≤ I.eps
  · nlinarith
  by_cases hm : I.vmax = 0
  · -- every item kept is worth 0, so is every packing
    have hOle := hbound O hO
    have hK0 : K = 0 := by simp [K, scale, hm]
    rw [hK0, mul_zero, sub_zero] at hOle
    nlinarith
  · -- the most valuable item kept is a packing on its own
    obtain ⟨imax, himax, hvmax⟩ : ∃ i ∈ I.kept, I.v i = I.vmax := by
      rcases List.mem_cons.mp (foldr_max_mem (0 : ℚ) (I.kept.map I.v)) with h | h
      · exact absurd h hm
      · obtain ⟨i, hi, he⟩ := List.mem_map.mp h; exact ⟨i, hi, he⟩
    have hsingle : I.IsPacking [imax] := by
      refine ⟨by simp, by simpa using (mem_kept.mp himax).1, ?_⟩
      simpa using (mem_kept.mp himax).2
    have hb1 := hbound [imax] hsingle
    have hb2 := hbound O hO
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_singleton, Nat.cast_one, one_mul, hvmax] at hb1
    have hm0 : 0 < I.vmax := lt_of_le_of_ne vmax_nonneg (Ne.symm hm)
    have hkpos : (0 : ℚ) < I.kept.length := by
      exact_mod_cast List.length_pos_of_ne_nil (List.ne_nil_of_mem himax)
    have hKdef : K * I.kept.length = I.eps * I.vmax := by
      simp only [K, scale, hm, ↓reduceIte]; field_simp
    have hlen : (O.length : ℚ) ≤ I.kept.length := by
      have hsub : O ⊆ I.kept := by
        intro i hi
        refine mem_kept.mpr ⟨hO.2.1 i hi, ?_⟩
        exact (le_sum_of_mem (fun y _ => w_nonneg hI y) i hi).trans hO.2.2
      exact_mod_cast List.Subperm.length_le (List.subperm_of_subset hO.1 hsub)
    have hm1 : (1 : ℚ) ≤ I.kept.length := by
      exact_mod_cast List.length_pos_of_ne_nil (List.ne_nil_of_mem himax)
    have hKle : K ≤ I.eps * I.vmax := by
      rw [← hKdef]; nlinarith
    have hOK : (O.length : ℚ) * K ≤ I.eps * I.vmax := by rw [← hKdef]; nlinarith
    rcases le_total (O.map I.v).sum I.vmax with hv | hv
    · nlinarith
    · nlinarith

/-- Rounding down loses less than `K`: `v < K · (⌊v / K⌋ + 1)`, when `K > 0`. -/
lemma v_lt_scale_mul (hI : I.WellFormed) (hK : 0 < I.scale) (i : ℕ) :
    I.v i < I.scale * (I.rv i + 1) := by
  have hf : (0 : ℤ) ≤ ⌊I.v i / I.scale⌋ := Int.floor_nonneg.mpr (div_nonneg (v_nonneg hI i) hK.le)
  have hc : ((⌊I.v i / I.scale⌋.toNat : ℕ) : ℚ) = (⌊I.v i / I.scale⌋ : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hf]
  simp only [rv, hK.ne', ↓reduceIte, hc]
  have := Int.lt_floor_add_one (I.v i / I.scale)
  rw [div_lt_iff₀ hK] at this
  rw [mul_comm]; exact this

/-- A packing's items are kept: each weighs at most the capacity. -/
lemma packing_subset_kept (hI : I.WellFormed) {P : List ℕ} (hP : I.IsPacking P) :
    P ⊆ I.kept := by
  intro i hi
  refine mem_kept.mpr ⟨hP.2.1 i hi, ?_⟩
  exact (le_sum_of_mem (fun y _ => w_nonneg hI y) i hi).trans hP.2.2

/-- A packing's rounded value is at most the best entry's: the table holds an entry for it that
fits. -/
lemma rv_sum_le_best (hI : I.WellFormed) {P : List ℕ} (hP : I.IsPacking P) :
    (P.map I.rv).sum ≤ I.best := by
  have hinv := inv_tableOf (I := I) I.kept
  obtain ⟨-, -, -, hmax⟩ := table_best hI
  obtain ⟨U, hUP, hU⟩ := List.subperm_of_subset hP.1 (packing_subset_kept hI hP)
  have hrvU : (U.map I.rv).sum = (P.map I.rv).sum := (hUP.map _).sum_eq
  obtain ⟨wU, SU, hTU, hwU⟩ := hinv.complete U hU
  have hfitsU : I.Fits (U.map I.rv).sum = true := by
    simp only [Fits, table, hTU, decide_eq_true_eq]
    rw [(hUP.map I.w).sum_eq] at hwU
    exact hwU.trans hP.2.2
  have hle : (U.map I.rv).sum ≤ I.total := by
    unfold total
    exact (hU.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  exact hrvU ▸ hmax _ hle hfitsU

/-- A sum over a list with an item grows strictly when every term does. -/
lemma sum_map_lt {f g : ℕ → ℚ} (hfg : ∀ i, f i < g i) :
    ∀ (a : ℕ) (l : List ℕ), ((a :: l).map f).sum < ((a :: l).map g).sum
  | a, [] => by simpa using hfg a
  | a, b :: l => by
    have := sum_map_lt hfg b l
    simp only [List.map_cons, List.sum_cons] at this ⊢
    linarith [hfg a]

/-- **Every packing is worth less than `K (V_scaled + n)`**, an optimal one included, when some
item kept is worth more than 0: `V_scaled` is the answer's rounded value and `n` the number of
items kept. Each item of the packing is worth less than `K` times its rounded value plus 1, the
packing's rounded value is at most the answer's, and it has at most `n` items. The bound is the
chapter's own, built from the rounding step of Vazirani, *Approximation Algorithms* (2001), proof
of Lemma 8.3, p. 70. -/
theorem opt_lt_scaled_upper (hI : I.WellFormed) (hm : 0 < I.vmax) {O : List ℕ}
    (hO : I.IsPacking O) :
    (O.map I.v).sum < I.scale * ((I.fptas.map I.rv).sum + I.kept.length) := by
  have hne : I.kept ≠ [] := by
    intro h
    simp [vmax, h] at hm
  have hn : (1 : ℚ) ≤ I.kept.length := by exact_mod_cast List.length_pos_of_ne_nil hne
  have hK : 0 < I.scale := by
    simp only [scale, hm.ne', ↓reduceIte]
    exact div_pos (mul_pos hI.2.2.2.2 hm) (by linarith)
  obtain ⟨w, hbest, -, -⟩ := table_best hI
  obtain ⟨-, hSrv, -⟩ := (inv_tableOf (I := I) I.kept).sound _ _ _ hbest
  have hg : ∀ Q : List ℕ, (Q.map fun i => I.scale * ((I.rv i : ℚ) + 1)).sum =
      I.scale * ((Q.map I.rv).sum + Q.length) := by
    intro Q
    induction Q with
    | nil => simp
    | cons a Q ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring
  rcases O with _ | ⟨a, l⟩
  · simp only [List.map_nil, List.sum_nil]
    exact mul_pos hK (by positivity)
  · have h1 := sum_map_lt (fun i => v_lt_scale_mul hI hK i) a l
    rw [hg] at h1
    have h2 : ((a :: l).map I.rv).sum + (a :: l).length ≤
        (I.fptas.map I.rv).sum + I.kept.length := by
      rw [hSrv]
      exact Nat.add_le_add (rv_sum_le_best hI hO)
        (List.subperm_of_subset hO.1 (packing_subset_kept hI hO)).length_le
    refine h1.trans_le (mul_le_mul_of_nonneg_left ?_ hK.le)
    exact_mod_cast h2

end AlgoDesign.Approx.KnapsackFPTAS
