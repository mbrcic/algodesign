/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.LPRounding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Randomized rounding for set cover

Sources: the chapter on approximation, the randomized rounding section; Williamson and Shmoys,
*The Design of Approximation Algorithms* (2011), §1.7, pp. 28–31 (Theorem 1.17 and the retry
before it).

The procedure solves the covering LP once, for `x` (here a hypothesis: `x` is LP feasible, and
its cost `lpCost` is the LP value). A **trial** takes set `i` with probability
`pᵢ = min(xᵢ, 1)` (`prob`), each set independently; a **batch** is the union (`batchUnion`) of
`k = ⌈ln(2n)⌉` trials (`batchSize`); batches repeat until the union covers every element, and the
loop returns that union (`retry`).

The probabilities are finite sums. One trial's outcome is the set `T` of sets it takes, with
probability `trialProb p T = ∏ᵢ (pᵢ if i ∈ T, else 1 - pᵢ)`; a batch's outcome is `k` such sets,
with the product of their probabilities (`batchProb`); `t + 1` batches have the product of the
batches' probabilities. The proof follows the steps of the source.

1. One element, one trial (`trial_miss`, `miss_one_trial_le`): element `e` is missed with
   probability `∏ (1 - pᵢ)` over the sets containing it, at most `exp(-∑ pᵢ) ≤ e⁻¹`, since
   `1 - z ≤ e^(-z)` and the LP gives `∑ pᵢ ≥ 1` (`one_le_sum_prob`).
2. One batch (`batch_miss`, `union_bound`): over `k` independent trials `e` is missed with
   probability at most `e^(-k)`, and some element is missed with probability at most `n e^(-k)`.
3. Choosing `k` (`batchSize_le_iff`, `k_choice`): `⌈ln(2n)⌉` is the least `k` with `2n ≤ e^k`,
   so `n e^(-k) ≤ 1/2`; a batch's union costs at most the sum of its trials' costs, so its
   expected cost is at most `k ∑ cᵢ pᵢ ≤ k ∑ cᵢ xᵢ` (`expected_batch_cost_le`,
   `expected_batch_cost_le_lp`).
4. Retrying (`returnedAt_eq`, `expectedReturned_le`): the loop returns at batch `t` with
   probability `(1 - s)^t` times the success probability `s` of one batch; so the returned union
   costs `E[cost · 1_success] / s ≤ E[cost] / s ≤ 2k ∑ cᵢ xᵢ` in expectation
   (`expected_returned_cost_le`), the loop returns with probability 1 (`returns_surely`), after
   at most 2 batches on average (`expected_batches_le_two`), and what it returns covers every
   element (`returned_covers`).
-/

@[expose] public section

namespace AlgoDesign.Approx.RandomizedRounding

open Finset AlgoDesign.Approx.SetCover AlgoDesign.Approx.LPRounding

/-! ### One trial -/

section Trial

variable {m : ℕ}

/-- **One trial's outcome probability**: the trial takes set `i` with probability `p i`, each set
independently, and `T` is the sets it takes. -/
noncomputable def trialProb (p : Fin m → ℝ) (T : Finset (Fin m)) : ℝ :=
  ∏ i, if i ∈ T then p i else 1 - p i

/-- Summing a product over every subset: `∑_T ∏ᵢ (aᵢ if i ∈ T, else bᵢ) = ∏ᵢ (aᵢ + bᵢ)`. -/
lemma sum_prod_ite (a b : Fin m → ℝ) :
    ∑ T : Finset (Fin m), ∏ i, (if i ∈ T then a i else b i) = ∏ i, (a i + b i) := by
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

/-- The expectation over one trial of a function that is a product over the sets. -/
lemma trial_expect_prod (p u v : Fin m → ℝ) :
    ∑ T, trialProb p T * ∏ i, (if i ∈ T then u i else v i) =
      ∏ i, (p i * u i + (1 - p i) * v i) := by
  rw [← sum_prod_ite]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [trialProb, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> rfl

lemma trialProb_nonneg {p : Fin m → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (T : Finset (Fin m)) : 0 ≤ trialProb p T :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [h0 i, h1 i]

/-- One trial's outcome probabilities add up to 1. -/
lemma trialProb_sum (p : Fin m → ℝ) : ∑ T, trialProb p T = 1 := by
  unfold trialProb
  rw [sum_prod_ite]
  simp

/-- **The trial takes none of the sets `A`** with probability `∏_{i ∈ A} (1 - pᵢ)`. -/
lemma trial_avoid (p : Fin m → ℝ) (A : Finset (Fin m)) :
    ∑ T, trialProb p T * (if ∀ i ∈ T, i ∉ A then 1 else 0) = ∏ i ∈ A, (1 - p i) := by
  have hind : ∀ T : Finset (Fin m), (if ∀ i ∈ T, i ∉ A then (1 : ℝ) else 0) =
      ∏ i, (if i ∈ T then (if i ∈ A then 0 else 1) else 1) := by
    intro T
    split_ifs with h
    · refine (Finset.prod_eq_one fun i _ => ?_).symm
      split_ifs with hT hA
      · exact absurd hA (h i hT)
      · rfl
      · rfl
    · push Not at h
      obtain ⟨i, hiT, hiA⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiT, hiA])).symm
  simp only [hind]
  rw [trial_expect_prod]
  rw [show (∏ i, ((p i * if i ∈ A then 0 else 1) + (1 - p i) * 1)) =
      ∏ i, (if i ∈ A then 1 - p i else 1) from
    Finset.prod_congr rfl fun i _ => by split_ifs <;> ring]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- **The trial takes set `j`** with probability `p j`. -/
lemma trial_mem (p : Fin m → ℝ) (j : Fin m) :
    ∑ T, trialProb p T * (if j ∈ T then 1 else 0) = p j := by
  have hind : ∀ T : Finset (Fin m), (if j ∈ T then (1 : ℝ) else 0) =
      ∏ i, (if i ∈ T then 1 else (if i = j then 0 else 1)) := by
    intro T
    split_ifs with h
    · refine (Finset.prod_eq_one fun i _ => ?_).symm
      split_ifs with hT hj
      · rfl
      · exact absurd (hj ▸ h) hT
      · rfl
    · exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h])).symm
  simp only [hind]
  rw [trial_expect_prod]
  rw [show (∏ i, (p i * 1 + (1 - p i) * if i = j then 0 else 1)) =
      ∏ i, (if i = j then p i else 1) from
    Finset.prod_congr rfl fun i _ => by split_ifs <;> ring]
  simp

/-- **One trial's expected cost** is `∑ cᵢ pᵢ`. -/
lemma trial_cost (p c : Fin m → ℝ) : ∑ T, trialProb p T * ∑ i ∈ T, c i = ∑ i, c i * p i := by
  have h : ∀ T : Finset (Fin m), ∑ i ∈ T, c i = ∑ i, c i * (if i ∈ T then 1 else 0) := by
    intro T
    simp [mul_ite, Finset.sum_ite_mem]
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← trial_mem p i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

end Trial

/-! ### One batch: `k` independent trials -/

section Batch

variable {m k : ℕ}

/-- **Independence**: summing a product over every tuple of outcomes is the product of the sums. -/
lemma sum_prod_pi {α : Type*} [Fintype α] (f : Fin k → α → ℝ) :
    ∑ ω : Fin k → α, ∏ j, f j (ω j) = ∏ j, ∑ a, f j a :=
  (Fintype.prod_sum f).symm

/-- **One batch's outcome probability**: `k` independent trials, trial `j` taking the sets
`ω j`. -/
noncomputable def batchProb (p : Fin m → ℝ) (ω : Fin k → Finset (Fin m)) : ℝ :=
  ∏ j, trialProb p (ω j)

/-- **A batch's union**: the sets some trial of the batch takes. -/
def batchUnion (ω : Fin k → Finset (Fin m)) : Finset (Fin m) := univ.biUnion ω

lemma batchProb_nonneg {p : Fin m → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (ω : Fin k → Finset (Fin m)) : 0 ≤ batchProb p ω :=
  Finset.prod_nonneg fun j _ => trialProb_nonneg h0 h1 (ω j)

/-- One batch's outcome probabilities add up to 1. -/
lemma batchProb_sum (p : Fin m → ℝ) : ∑ ω : Fin k → Finset (Fin m), batchProb p ω = 1 := by
  unfold batchProb
  rw [sum_prod_pi]
  simp [trialProb_sum]

/-- **The batch takes none of the sets `A`** with probability `(∏_{i ∈ A} (1 - pᵢ))^k`: each of
its `k` independent trials must miss them. -/
lemma batch_avoid (p : Fin m → ℝ) (A : Finset (Fin m)) :
    ∑ ω : Fin k → Finset (Fin m), batchProb p ω * (if ∀ i ∈ batchUnion ω, i ∉ A then 1 else 0) =
      (∏ i ∈ A, (1 - p i)) ^ k := by
  have hind : ∀ ω : Fin k → Finset (Fin m), batchProb p ω *
      (if ∀ i ∈ batchUnion ω, i ∉ A then (1 : ℝ) else 0) =
      ∏ j, trialProb p (ω j) * (if ∀ i ∈ ω j, i ∉ A then 1 else 0) := by
    intro ω
    have hiff : (∀ i ∈ batchUnion ω, i ∉ A) ↔ ∀ j, ∀ i ∈ ω j, i ∉ A := by
      simp only [batchUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun h j i hi => h i ⟨j, hi⟩, fun h i ⟨j, hi⟩ => h j i hi⟩
    rw [Finset.prod_mul_distrib, Finset.prod_boole, batchProb]
    simp only [Finset.mem_univ, forall_const, hiff]
  simp only [hind]
  rw [sum_prod_pi (fun j T => trialProb p T * if ∀ i ∈ T, i ∉ A then 1 else 0),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, trial_avoid]

/-- **A batch's marginal**: a function of one trial has the same expectation over the batch as
over that trial. -/
lemma batch_marginal (p : Fin m → ℝ) (g : Finset (Fin m) → ℝ) (j : Fin k) :
    ∑ ω : Fin k → Finset (Fin m), batchProb p ω * g (ω j) = ∑ T, trialProb p T * g T := by
  have hind : ∀ ω : Fin k → Finset (Fin m), batchProb p ω * g (ω j) =
      ∏ l, trialProb p (ω l) * (if l = j then g (ω l) else 1) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', batchProb]
    simp
  simp only [hind]
  rw [sum_prod_pi (fun l T => trialProb p T * if l = j then g T else 1)]
  have : ∀ l, ∑ T, trialProb p T * (if l = j then g T else 1) =
      if l = j then ∑ T, trialProb p T * g T else 1 := by
    intro l
    split_ifs
    · rfl
    · simp [trialProb_sum]
  simp only [this]
  rw [Finset.prod_ite_eq']
  simp

/-- The union of some sets costs at most the sum of their costs, when no cost is negative. -/
lemma sum_biUnion_le {ι : Type*} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (s : Finset ι) (ω : ι → Finset (Fin m)) :
    ∑ i ∈ s.biUnion ω, c i ≤ ∑ j ∈ s, ∑ i ∈ ω j, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := ω a) (s₂ := s.biUnion ω) (f := c)
    have hi : 0 ≤ ∑ i ∈ ω a ∩ s.biUnion ω, c i := Finset.sum_nonneg fun i _ => hc i
    linarith

/-- **One batch's expected cost** is at most `k ∑ cᵢ pᵢ`: the union costs at most the sum of the
`k` trials' costs, each `∑ cᵢ pᵢ` in expectation. -/
theorem expected_batch_cost_le {p c : Fin m → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hc : ∀ i, 0 ≤ c i) :
    ∑ ω : Fin k → Finset (Fin m), batchProb p ω * ∑ i ∈ batchUnion ω, c i ≤
      k * ∑ i, c i * p i := by
  calc ∑ ω : Fin k → Finset (Fin m), batchProb p ω * ∑ i ∈ batchUnion ω, c i
      ≤ ∑ ω : Fin k → Finset (Fin m), batchProb p ω * ∑ j, ∑ i ∈ ω j, c i :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (sum_biUnion_le c hc univ ω) (batchProb_nonneg h0 h1 ω)
    _ = ∑ j : Fin k, ∑ ω : Fin k → Finset (Fin m), batchProb p ω * ∑ i ∈ ω j, c i := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = k * ∑ i, c i * p i := by
        simp only [batch_marginal p (fun T => ∑ i ∈ T, c i), trial_cost]
        simp

end Batch

/-! ### Missing an element -/

/-- **One element, one trial**: with every `pᵢ ≤ 1` and `∑ pᵢ ≥ 1`,
`∏ (1 - pᵢ) ≤ exp(-∑ pᵢ) ≤ e⁻¹`, since `1 - z ≤ e^(-z)`. -/
theorem miss_one_trial_le {ι : Type*} (s : Finset ι) (p : ι → ℝ) (h1 : ∀ i ∈ s, p i ≤ 1)
    (hs : 1 ≤ ∑ i ∈ s, p i) :
    ∏ i ∈ s, (1 - p i) ≤ Real.exp (-∑ i ∈ s, p i) ∧
      Real.exp (-∑ i ∈ s, p i) ≤ Real.exp (-1) := by
  refine ⟨?_, Real.exp_le_exp.mpr (by linarith)⟩
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod (fun i hi => by linarith [h1 i hi]) fun i _ => ?_
  have := Real.add_one_le_exp (-p i)
  linarith

variable (I : Instance)

/-- Missing every set of `T` that contains `e`, as a 0/1 value. -/
lemma ite_exists_eq {m n : ℕ} {S : Fin m → Finset (Fin n)} {T : Finset (Fin m)} {e : Fin n} :
    (if ∃ a ∈ T, e ∈ S a then (0 : ℝ) else 1) = if ∀ i ∈ T, e ∉ S i then 1 else 0 := by
  by_cases h : ∃ a ∈ T, e ∈ S a
  · obtain ⟨a, ha, he⟩ := h
    have hn : ¬ ∀ i ∈ T, e ∉ S i := fun hall => hall a ha he
    simp only [show ∃ a ∈ T, e ∈ S a from ⟨a, ha, he⟩, hn, ↓reduceIte]
  · have hy : ∀ i ∈ T, e ∉ S i := fun i hi he => h ⟨i, hi, he⟩
    simp only [h, ↓reduceIte]
    exact (ite_eq_left_of_eq_true _ _ (eq_true hy)).symm

/-- **Element `e` is missed by one trial** with probability `∏ (1 - pᵢ)` over the sets
containing it. -/
lemma trial_miss (p : Fin I.m → ℝ) (e : Fin I.n) :
    ∑ T, trialProb p T * (if e ∈ covered I.sets T then 0 else 1) =
      ∏ i ∈ containing I e, (1 - p i) := by
  rw [← trial_avoid]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  simp only [covered, Finset.mem_biUnion, mem_containing]
  exact ite_exists_eq

/-- **Element `e` is missed by one batch** with probability `(∏ (1 - pᵢ))^k`, the product over the
sets containing it. -/
lemma batch_miss (k : ℕ) (p : Fin I.m → ℝ) (e : Fin I.n) :
    ∑ ω : Fin k → Finset (Fin I.m), batchProb p ω *
        (if e ∈ covered I.sets (batchUnion ω) then 0 else 1) =
      (∏ i ∈ containing I e, (1 - p i)) ^ k := by
  rw [← batch_avoid]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  simp only [covered, Finset.mem_biUnion, mem_containing]
  exact ite_exists_eq

/-- **The union bound**: one batch fails to cover with probability at most `n e^(-k)`, when each
element's probabilities add up to at least 1. -/
theorem union_bound (k : ℕ) {p : Fin I.m → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hp : ∀ e, 1 ≤ ∑ i ∈ containing I e, p i) :
    ∑ ω : Fin k → Finset (Fin I.m), batchProb p ω *
        (if IsCover I.sets (batchUnion ω) then 0 else 1) ≤ I.n * Real.exp (-k) := by
  have hpt : ∀ ω : Fin k → Finset (Fin I.m),
      (if IsCover I.sets (batchUnion ω) then (0 : ℝ) else 1) ≤
        ∑ e, (if e ∈ covered I.sets (batchUnion ω) then 0 else 1) := by
    intro ω
    split_ifs with h
    · exact Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num
    · simp only [IsCover, not_forall] at h
      obtain ⟨e, he⟩ := h
      have hne : e ∉ covered I.sets (batchUnion ω) := by
        simp only [covered, Finset.mem_biUnion]; exact he
      calc (1 : ℝ) = if e ∈ covered I.sets (batchUnion ω) then 0 else 1 := by simp [hne]
        _ ≤ ∑ e, (if e ∈ covered I.sets (batchUnion ω) then (0 : ℝ) else 1) :=
          Finset.single_le_sum (f := fun e => if e ∈ covered I.sets (batchUnion ω) then
            (0 : ℝ) else 1) (fun u _ => by split_ifs <;> norm_num) (Finset.mem_univ e)
  calc ∑ ω : Fin k → Finset (Fin I.m), batchProb p ω *
        (if IsCover I.sets (batchUnion ω) then 0 else 1)
      ≤ ∑ ω : Fin k → Finset (Fin I.m), batchProb p ω *
          ∑ e, (if e ∈ covered I.sets (batchUnion ω) then 0 else 1) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hpt ω) (batchProb_nonneg h0 h1 ω)
    _ = ∑ e, (∏ i ∈ containing I e, (1 - p i)) ^ k := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => batch_miss I k p e
    _ ≤ ∑ _e : Fin I.n, Real.exp (-k) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have hm := miss_one_trial_le (containing I e) p (fun i _ => h1 i) (hp e)
        calc (∏ i ∈ containing I e, (1 - p i)) ^ k ≤ Real.exp (-1) ^ k :=
              pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => by linarith [h1 i])
                (hm.1.trans hm.2) k
          _ = Real.exp (-k) := by rw [← Real.exp_nat_mul]; ring_nf
    _ = I.n * Real.exp (-k) := by simp

/-! ### The batch size -/

/-- **The batch size**, `⌈ln(2n)⌉`. -/
noncomputable def batchSize (n : ℕ) : ℕ := ⌈Real.log (2 * n)⌉₊

/-- `⌈ln(2n)⌉` is the least `k` with `2n ≤ e^k`. -/
theorem batchSize_le_iff {n : ℕ} (hn : 0 < n) (k : ℕ) :
    batchSize n ≤ k ↔ (2 * n : ℝ) ≤ Real.exp k := by
  have : (0 : ℝ) < 2 * n := by positivity
  rw [batchSize, Nat.ceil_le, Real.log_le_iff_le_exp this]

/-- **Choosing `k = ⌈ln(2n)⌉`**: then `n e^(-k) ≤ 1/2`. -/
theorem k_choice {n : ℕ} (hn : 0 < n) : (n : ℝ) * Real.exp (-(batchSize n : ℝ)) ≤ 1 / 2 := by
  have h := (batchSize_le_iff hn (batchSize n)).mp le_rfl
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-! ### Probabilities from the LP -/

/-- **A trial's probabilities**: `min(xᵢ, 1)`. -/
noncomputable def prob {I : Instance} (x : Fin I.m → ℚ) (i : Fin I.m) : ℝ := min (x i : ℝ) 1

variable {I}

lemma prob_nonneg {x : Fin I.m → ℚ} (hx : ∀ i, 0 ≤ x i) (i : Fin I.m) : 0 ≤ prob x i :=
  le_min (by exact_mod_cast hx i) zero_le_one

lemma prob_le_one (x : Fin I.m → ℚ) (i : Fin I.m) : prob x i ≤ 1 := min_le_right _ _

lemma prob_le (x : Fin I.m → ℚ) (i : Fin I.m) : prob x i ≤ x i := min_le_left _ _

/-- **Each element's probabilities add up to at least 1**: if a set containing it has `xᵢ ≥ 1`,
its probability is already 1; otherwise every probability is `xᵢ`, and the LP gives
`∑ xᵢ ≥ 1`. -/
lemma one_le_sum_prob {x : Fin I.m → ℚ} (hx : LPFeasible I x) (e : Fin I.n) :
    1 ≤ ∑ i ∈ containing I e, prob x i := by
  by_cases h : ∃ i ∈ containing I e, (1 : ℝ) ≤ x i
  · obtain ⟨i, hi, h1⟩ := h
    calc (1 : ℝ) = prob x i := by simp [prob, h1]
      _ ≤ ∑ i ∈ containing I e, prob x i :=
        Finset.single_le_sum (fun j _ => prob_nonneg hx.1 j) hi
  · push Not at h
    have hs : ∑ i ∈ containing I e, prob x i = ((∑ i ∈ containing I e, x i : ℚ) : ℝ) := by
      push_cast
      exact Finset.sum_congr rfl fun i hi => min_eq_left (h i hi).le
    rw [hs]
    exact_mod_cast hx.2 e

/-- **One batch of `k` trials costs at most `k ∑ cᵢ xᵢ` in expectation**, `k` times the LP
value. -/
theorem expected_batch_cost_le_lp (hc : I.CostsNonNegative) {x : Fin I.m → ℚ}
    (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    ∑ ω : Fin k → Finset (Fin I.m), batchProb (prob x) ω * ∑ i ∈ batchUnion ω, (I.cost i : ℝ) ≤
      k * (lpCost I x : ℝ) := by
  have hc' : ∀ i, (0 : ℝ) ≤ I.cost i := fun i => by exact_mod_cast hc i
  have hE := expected_batch_cost_le (k := k) (prob_nonneg hx) (prob_le_one x) hc'
  have hpx : ∑ i, (I.cost i : ℝ) * prob x i ≤ (lpCost I x : ℝ) := by
    unfold lpCost
    push_cast
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (prob_le x i) (hc' i)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

/-! ### Retrying until a batch covers -/

section Retry

variable {α : Type*} (w : α → ℝ) (G : α → Prop) [DecidablePred G]

/-- **The loop**: the first outcome, in order, that succeeds. -/
def retry : List α → Option α
  | [] => none
  | a :: l => if G a then some a else retry l

/-- What the loop returns succeeds: it checks before it returns. -/
theorem retry_succeeds {l : List α} {a : α} (h : retry G l = some a) : G a := by
  induction l with
  | nil => simp [retry] at h
  | cons b l ih =>
    simp only [retry] at h
    split_ifs at h with hb
    · cases h; exact hb
    · exact ih h

/-- **The loop returns at attempt `t`** (counting from 0) on the outcomes `R`: the first `t` fail
and attempt `t` succeeds. -/
def ReturnsAt (t : ℕ) (R : Fin (t + 1) → α) : Prop :=
  (∀ r : Fin t, ¬ G (R r.castSucc)) ∧ G (R (Fin.last t))

instance (t : ℕ) (R : Fin (t + 1) → α) : Decidable (ReturnsAt G t R) := by
  unfold ReturnsAt; infer_instance

/-- On outcomes where it returns at attempt `t`, the loop returns attempt `t`'s outcome. -/
theorem retry_ofFn (t : ℕ) (R : Fin (t + 1) → α) (h : ReturnsAt G t R) :
    retry G (List.ofFn R) = some (R (Fin.last t)) := by
  induction t with
  | zero =>
    have h0 : G (R 0) := h.2
    simp [List.ofFn_succ, retry, h0]
  | succ t ih =>
    have h0 : ¬ G (R 0) := h.1 0
    have hR : ReturnsAt G t (fun i => R i.succ) :=
      ⟨fun r => by
        change ¬ G (R r.castSucc.succ)
        rw [Fin.succ_castSucc]; exact h.1 r.succ,
        by change G (R (Fin.last t).succ); rw [Fin.succ_last]; exact h.2⟩
    rw [List.ofFn_succ, retry]
    simp only [h0, ↓reduceIte]
    rw [ih _ hR]
    simp [Fin.succ_last]

lemma returnsAt_term (g : α → ℝ) (t : ℕ) (R : Fin (t + 1) → α) :
    (∏ r, w (R r)) * (if ReturnsAt G t R then g (R (Fin.last t)) else 0) =
      ∏ r, w (R r) * (if (r : ℕ) < t then (if G (R r) then 0 else 1)
        else (if G (R r) then g (R r) else 0)) := by
  rw [Fin.prod_univ_castSucc (f := fun r => w (R r) * _), Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false]
  rw [Finset.prod_mul_distrib]
  by_cases hA : ∀ r : Fin t, ¬ G (R r.castSucc)
  · have h1 : ∏ r : Fin t, (if G (R r.castSucc) then (0 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun r _ => by simp [hA r]
    rw [h1]
    by_cases hB : G (R (Fin.last t))
    · simp only [show ReturnsAt G t R from ⟨hA, hB⟩, hB, ↓reduceIte]
      ring
    · have hn : ¬ ReturnsAt G t R := fun h => hB h.2
      simp only [hn, hB, ↓reduceIte]
      ring
  · push Not at hA
    obtain ⟨r, hr⟩ := hA
    have h0 : ∏ r : Fin t, (if G (R r.castSucc) then (0 : ℝ) else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
    have hn : ¬ ReturnsAt G t R := fun h => h.1 r hr
    simp only [h0, hn, ↓reduceIte]
    ring

variable [Fintype α]

/-- **One attempt's success probability**, `s`. -/
def succProb : ℝ := ∑ a, w a * if G a then 1 else 0

/-- `E[g · 1_{the loop returns at attempt t}]`, over `t + 1` independent attempts. -/
def returnedAt (g : α → ℝ) (t : ℕ) : ℝ :=
  ∑ R : Fin (t + 1) → α, (∏ r, w (R r)) * if ReturnsAt G t R then g (R (Fin.last t)) else 0

/-- **The expected value of `g` at what the loop returns.** -/
noncomputable def expectedReturned (g : α → ℝ) : ℝ := ∑' t, returnedAt w G g t

/-- **The loop returns at attempt `t`** with weight `(1 - s)^t` times one attempt's
`E[g · 1_success]`: the attempts are independent, the first `t` fail and the last succeeds. -/
theorem returnedAt_eq (hw : ∑ a, w a = 1) (g : α → ℝ) (t : ℕ) :
    returnedAt w G g t = (1 - succProb w G) ^ t * ∑ a, w a * if G a then g a else 0 := by
  unfold returnedAt
  simp only [returnsAt_term]
  rw [sum_prod_pi (fun r a => w a * if (r : ℕ) < t then (if G a then 0 else 1)
    else (if G a then g a else 0)), Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false]
  have hf : ∑ a, w a * (if G a then (0 : ℝ) else 1) = 1 - succProb w G := by
    rw [succProb, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hw
    split_ifs <;> ring
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hf]

lemma succProb_le_one (hw0 : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1) : succProb w G ≤ 1 := by
  calc succProb w G ≤ ∑ a, w a :=
        Finset.sum_le_sum fun a _ => by split_ifs <;> linarith [hw0 a]
    _ = 1 := hw

/-- **The expected value at what the loop returns** is `E[g · 1_success] / s`: the geometric
series of the attempts. -/
theorem expectedReturned_eq (hw0 : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1) (hs : 0 < succProb w G)
    (g : α → ℝ) :
    expectedReturned w G g = (∑ a, w a * if G a then g a else 0) / succProb w G := by
  unfold expectedReturned
  simp only [returnedAt_eq w G hw]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by linarith [succProb_le_one w G hw0 hw])
    (by linarith)]
  rw [sub_sub_cancel, div_eq_mul_inv, mul_comm]

/-- **The series of the attempts converges** to `E[g · 1_success] / s`, so `expectedReturned` is a
genuine sum, not the value 0 of a divergent one. -/
theorem hasSum_returnedAt (hw0 : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1) (hs : 0 < succProb w G)
    (g : α → ℝ) :
    HasSum (returnedAt w G g) ((∑ a, w a * if G a then g a else 0) / succProb w G) := by
  have h := (hasSum_geometric_of_lt_one (r := 1 - succProb w G)
    (by linarith [succProb_le_one w G hw0 hw]) (by linarith)).mul_right
    (∑ a, w a * if G a then g a else 0)
  have he : returnedAt w G g = fun t =>
      (1 - succProb w G) ^ t * ∑ a, w a * if G a then g a else 0 :=
    funext fun t => returnedAt_eq w G hw g t
  rw [he, div_eq_mul_inv, mul_comm, ← sub_sub_cancel 1 (succProb w G)]
  simpa using h

/-- **The loop returns with probability 1**, when one attempt succeeds with positive
probability. -/
theorem returns_surely (hw0 : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1) (hs : 0 < succProb w G) :
    expectedReturned w G (fun _ => 1) = 1 := by
  rw [expectedReturned_eq w G hw0 hw hs]
  exact div_self hs.ne'

/-- **The conditioned bound**: with `g ≥ 0` and success probability at least `1/2`, the expected
value at what the loop returns is at most twice one attempt's expected value,
`E[g · 1_success] / s ≤ E[g] / s ≤ 2 E[g]`. -/
theorem expectedReturned_le (hw0 : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1)
    (hs : 1 / 2 ≤ succProb w G) {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) :
    expectedReturned w G g ≤ 2 * ∑ a, w a * g a := by
  have hspos : 0 < succProb w G := by linarith
  rw [expectedReturned_eq w G hw0 hw hspos, div_le_iff₀ hspos]
  have h1 : ∑ a, w a * (if G a then g a else 0) ≤ ∑ a, w a * g a :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (by split_ifs <;> linarith [hg a]) (hw0 a)
  have h2 : 0 ≤ ∑ a, w a * g a := Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (hg a)
  nlinarith

/-- **The expected number of attempts** is `1 / s`, at most 2 when `s ≥ 1/2`. -/
theorem expected_attempts (hw0 : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1)
    (hs : 1 / 2 ≤ succProb w G) :
    ∑' t : ℕ, ((t : ℝ) + 1) * returnedAt w G (fun _ => 1) t = 1 / succProb w G ∧
      1 / succProb w G ≤ 2 := by
  set s := succProb w G with hsdef
  have hspos : 0 < s := by linarith
  have hs1 : s ≤ 1 := succProb_le_one w G hw0 hw
  set r := 1 - s with hr
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have hE : ∑ a, w a * (if G a then (1 : ℝ) else 0) = s := rfl
  have hterm : ∀ t : ℕ, ((t : ℝ) + 1) * returnedAt w G (fun _ => 1) t =
      s * ((t : ℝ) * r ^ t) + s * r ^ t := by
    intro t
    rw [returnedAt_eq w G hw, hE]
    ring
  simp only [hterm]
  have hA : Summable fun t : ℕ => (t : ℝ) * r ^ t := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hB : Summable fun t : ℕ => r ^ t := summable_geometric_of_lt_one hr0 hr1
  rw [(hA.mul_left s).tsum_add (hB.mul_left s), tsum_mul_left, tsum_mul_left,
    tsum_coe_mul_geometric_of_norm_lt_one hnorm, tsum_geometric_of_lt_one hr0 hr1]
  have h1r : 1 - r = s := by rw [hr]; ring
  rw [h1r]
  refine ⟨?_, ?_⟩
  · field_simp
    ring
  · rw [div_le_iff₀ hspos]; linarith

end Retry

/-! ### The procedure's guarantee -/

/-- **What the loop returns covers every element**: it returns only a union it checked. -/
theorem returned_covers {k : ℕ} {l : List (Fin k → Finset (Fin I.m))}
    {ω : Fin k → Finset (Fin I.m)}
    (h : retry (fun ω => IsCover I.sets (batchUnion ω)) l = some ω) :
    IsCover I.sets (batchUnion ω) :=
  retry_succeeds (fun ω => IsCover I.sets (batchUnion ω)) h

/-- **A batch of `⌈ln(2n)⌉` trials covers with probability at least `1/2`.** -/
theorem succProb_ge_half {x : Fin I.m → ℚ} (hx : LPFeasible I x) (hn : 0 < I.n) :
    1 / 2 ≤ succProb (batchProb (k := batchSize I.n) (prob x))
      (fun ω => IsCover I.sets (batchUnion ω)) := by
  have hfail := union_bound I (batchSize I.n) (prob_nonneg hx.1) (prob_le_one x)
    (one_le_sum_prob hx)
  have hk := k_choice hn
  have hsum : succProb (batchProb (k := batchSize I.n) (prob x))
      (fun ω => IsCover I.sets (batchUnion ω)) =
      1 - ∑ ω : Fin (batchSize I.n) → Finset (Fin I.m), batchProb (prob x) ω *
        (if IsCover I.sets (batchUnion ω) then 0 else 1) := by
    rw [succProb, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun ω _ => ?_) (batchProb_sum (prob x))
    split_ifs <;> ring
  rw [hsum]
  linarith

/-- **Randomized rounding's expected cost**: with every cost non-negative and `x` LP feasible on
an instance with an element, the series over the batch at which the loop returns converges, and
the union the loop returns costs at most `2⌈ln(2n)⌉ ∑ cᵢ xᵢ` in expectation, so at most
`2⌈ln(2n)⌉ · OPT` when `x` is LP optimal (`lpCost_le_cover`). -/
theorem expected_returned_cost_le (hc : I.CostsNonNegative) {x : Fin I.m → ℚ}
    (hx : LPFeasible I x) (hn : 0 < I.n) :
    Summable (returnedAt (batchProb (k := batchSize I.n) (prob x))
        (fun ω => IsCover I.sets (batchUnion ω))
        (fun ω => ∑ i ∈ batchUnion ω, (I.cost i : ℝ))) ∧
      expectedReturned (batchProb (k := batchSize I.n) (prob x))
        (fun ω => IsCover I.sets (batchUnion ω))
        (fun ω => ∑ i ∈ batchUnion ω, (I.cost i : ℝ)) ≤
      2 * batchSize I.n * (lpCost I x : ℝ) := by
  have hc' : ∀ i, (0 : ℝ) ≤ I.cost i := fun i => by exact_mod_cast hc i
  have hw0 := batchProb_nonneg (k := batchSize I.n) (prob_nonneg hx.1) (prob_le_one x)
  have hw := batchProb_sum (k := batchSize I.n) (prob x)
  have hs := succProb_ge_half hx hn
  refine ⟨(hasSum_returnedAt _ _ hw0 hw (by linarith) _).summable, ?_⟩
  have hR := expectedReturned_le (batchProb (k := batchSize I.n) (prob x))
    (fun ω => IsCover I.sets (batchUnion ω)) hw0 hw hs
    (g := fun ω => ∑ i ∈ batchUnion ω, (I.cost i : ℝ))
    (fun ω => Finset.sum_nonneg fun i _ => hc' i)
  have hE := expected_batch_cost_le_lp hc hx.1 (batchSize I.n)
  linarith

/-- **The loop takes at most 2 batches on average** and returns with probability 1. -/
theorem expected_batches_le_two {x : Fin I.m → ℚ} (hx : LPFeasible I x) (hn : 0 < I.n) :
    expectedReturned (batchProb (k := batchSize I.n) (prob x))
        (fun ω => IsCover I.sets (batchUnion ω)) (fun _ => 1) = 1 ∧
      ∑' t : ℕ, ((t : ℝ) + 1) * returnedAt (batchProb (k := batchSize I.n) (prob x))
        (fun ω => IsCover I.sets (batchUnion ω)) (fun _ => 1) t ≤ 2 := by
  have hw0 := batchProb_nonneg (k := batchSize I.n) (prob_nonneg hx.1) (prob_le_one x)
  have hw := batchProb_sum (k := batchSize I.n) (prob x)
  have hs := succProb_ge_half hx hn
  obtain ⟨h1, h2⟩ := expected_attempts _ _ hw0 hw hs
  exact ⟨returns_surely _ _ hw0 hw (by linarith), h1 ▸ h2⟩

end AlgoDesign.Approx.RandomizedRounding
