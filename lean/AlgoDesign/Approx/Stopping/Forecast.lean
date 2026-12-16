/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The forecast rule

A run is watched stage by stage up to a horizon `J`. Stopping at stage `t` earns the reward
`Y t`, known once the history up to stage `t` is seen. The forecast rule continues at stage
`n < J` while some horizon `h` in a set `H` has an expected reward `E[Y_{n+h} | F_n]` above
`Y_n`, and stops otherwise (`forecastRule`).

* **Backward induction** (`backward_induction_optimal`). The value `V_J = Y_J`,
  `V_n = max(Y_n, E[V_{n+1} | F_n])` bounds the expected reward of every stopping rule by
  `E[V_0]`, and the rule `N*` that stops at the first `n` with `Y_n ≥ E[V_{n+1} | F_n]` attains it.
* **One-stage look-ahead** (`oneStep_optimal`). In a monotone problem, where `Y_n ≥
  E[Y_{n+1} | F_n]` at a state implies `Y_{n+1} ≥ E[Y_{n+2} | F_{n+1}]` there, the rule `N_1`
  that stops at the first `n` with `Y_n ≥ E[Y_{n+1} | F_n]` equals `N*` and is optimal.
* **Forecast** (`forecast_optimal`). In a monotone problem with `1 ∈ H`, the forecast rule equals
  `N_1` at every state, so it is optimal.
* **Total costs** (`total_cost_optimal`). With plan `U t` and block price `c`, the reward is
  `−(U t + t c)`. The forecast rule then continues while some horizon's expected saving
  `E[U_n − U_{n+h} | F_n]` exceeds `h c` (`totalCostRule`), and no stopping rule has a smaller
  expected total cost.

The conditional expectations come with the facts the proofs use: the tower property
(`condExp_tower`), pulling out a factor known at stage `t` (`E_mul_condExp`),
`E[E[f | F_t]] = E[f]` (`E_condExp`), monotonicity (`condExp_mono`) and linearity
(`condExp_sub`, `condExp_affine`).

Sources. Ferguson, *Optimal Stopping and Applications*, online text, UCLA: ch. 2, equation (1)
(backward induction); ch. 5, §5.1, equations (1)–(2) (the k-stage and one-stage look-ahead rules)
and equation (8) (the one-time look-ahead rule `T_1`); §5.2, Definition with equation (12)
(monotone problems), Theorem 1 (the one-stage look-ahead rule is optimal with a finite horizon)
and Corollary 1. The proof of `oneStep_optimal` is Ferguson's proof of Theorem 1: where `N_1`
continues so does `N*`, since `V_{n+1} ≥ Y_{n+1}`; where `N_1` stops, monotonicity gives
`A_{n+1}, …, A_{J−1}` and downward induction gives `V_n = Y_n`, so `N*` stops too.

Departures from Ferguson.
* The states are finite and every state has positive probability, so a conditional expectation
  is the probability-weighted average over the states with the same history, always defined,
  and "almost surely" means "at every state".
* The information at stage `t` is the history `obs 0, …, obs t` (`Same`). Stage 0 already sees
  `obs 0`; Ferguson's trivial `F_0` is the case of a constant `obs 0`.
* Monotonicity is asked only where the horizon uses it: `A_n ⊂ A_{n+1}` for `n + 1 < J`.
* The forecast rule is Ferguson's one-time look-ahead rule `T_1` with its future times `t > n`
  restricted to `n + h` for `h ∈ H` and `n + h ≤ J`. Corollary 1 is stated for the k-stage rules;
  for the forecast rule the same conclusion follows from the tower property and
  `A_n ⊂ A_{n+1} ⊂ ⋯` (`forecast_le_of_oneStepStop`).
-/

@[expose] public section

namespace AlgoDesign.Approx.Stopping.Forecast

open Finset

/-- A finite world: states `Ω` with positive probabilities `p` summing to 1, and an observation
`obs t ω` at each stage `t`. -/
structure Model (Ω : Type*) (α : Type*) [Fintype Ω] where
  /-- The probability of each state. -/
  p : Ω → ℝ
  pos : ∀ ω, 0 < p ω
  sum_one : ∑ ω, p ω = 1
  /-- The observation at stage `t` in state `ω`. -/
  obs : ℕ → Ω → α

open Classical in
/-- The rule that stops at the first stage `n` where `S n` holds, and at `J` at the latest. -/
noncomputable def firstHit {Ω : Type*} (J : ℕ) (S : ℕ → Ω → Prop) (ω : Ω) : ℕ :=
  Nat.find (⟨J, Or.inl rfl⟩ : ∃ n, n = J ∨ S n ω)

section firstHit

variable {Ω : Type*} {J : ℕ} {S S' : ℕ → Ω → Prop} {ω : Ω}

open Classical in
theorem firstHit_le : firstHit J S ω ≤ J := Nat.find_min' _ (Or.inl rfl)

open Classical in
theorem firstHit_le_of {m : ℕ} (hm : m = J ∨ S m ω) : firstHit J S ω ≤ m :=
  Nat.find_min' _ hm

open Classical in
theorem firstHit_spec : firstHit J S ω = J ∨ S (firstHit J S ω) ω :=
  Nat.find_spec (⟨J, Or.inl rfl⟩ : ∃ n, n = J ∨ S n ω)

open Classical in
theorem firstHit_min {n : ℕ} (h : n < firstHit J S ω) : n ≠ J ∧ ¬ S n ω :=
  not_or.mp (Nat.find_min (⟨J, Or.inl rfl⟩ : ∃ n, n = J ∨ S n ω) h)

/-- Two conditions that agree before the horizon give the same rule. -/
theorem firstHit_congr (h : ∀ n < J, S n ω ↔ S' n ω) : firstHit J S ω = firstHit J S' ω := by
  have key : ∀ {T T' : ℕ → Ω → Prop}, (∀ n < J, T n ω ↔ T' n ω) →
      firstHit J T ω ≤ firstHit J T' ω := by
    intro T T' hT
    apply firstHit_le_of
    rcases firstHit_spec (J := J) (S := T') (ω := ω) with h1 | h1
    · exact Or.inl h1
    · by_cases hJ : firstHit J T' ω = J
      · exact Or.inl hJ
      · exact Or.inr ((hT _ (lt_of_le_of_ne firstHit_le hJ)).2 h1)
  exact le_antisymm (key h) (key fun n hn => (h n hn).symm)

end firstHit

namespace Model

variable {Ω α : Type*} [Fintype Ω] (M : Model Ω α)

/-- States `ω` and `ω'` show the same history up to stage `t`. -/
def Same (t : ℕ) (ω ω' : Ω) : Prop := ∀ s ≤ t, M.obs s ω = M.obs s ω'

/-- `f` is determined by the history up to stage `t`. -/
def Adapted (t : ℕ) (f : Ω → ℝ) : Prop := ∀ ω ω', M.Same t ω ω' → f ω = f ω'

variable {M}

theorem same_refl {t : ℕ} (ω : Ω) : M.Same t ω ω := fun _ _ => rfl

theorem same_symm {t : ℕ} {ω ω' : Ω} (h : M.Same t ω ω') : M.Same t ω' ω :=
  fun s hs => (h s hs).symm

theorem same_trans {t : ℕ} {ω ω' ω'' : Ω} (h : M.Same t ω ω') (h' : M.Same t ω' ω'') :
    M.Same t ω ω'' := fun s hs => (h s hs).trans (h' s hs)

theorem same_mono {t t' : ℕ} (htt : t ≤ t') {ω ω' : Ω} (h : M.Same t' ω ω') : M.Same t ω ω' :=
  fun s hs => h s (hs.trans htt)

variable (M)

open Classical in
/-- The indicator of the states that share `ω`'s history up to stage `t`. -/
noncomputable def ind (t : ℕ) (ω ω' : Ω) : ℝ := if M.Same t ω ω' then 1 else 0

/-- The expectation of `f`. -/
noncomputable def E (f : Ω → ℝ) : ℝ := ∑ ω, M.p ω * f ω

/-- The probability of `ω`'s history up to stage `t`. -/
noncomputable def mass (t : ℕ) (ω : Ω) : ℝ := M.E (M.ind t ω)

/-- The conditional expectation of `f` given the history up to stage `t`: the average of `f`
over the states that share `ω`'s history, weighted by their probabilities. -/
noncomputable def condExp (t : ℕ) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  M.E (fun ω' => M.ind t ω ω' * f ω') / M.mass t ω

variable {M}

theorem ind_nonneg (t : ℕ) (ω ω' : Ω) : 0 ≤ M.ind t ω ω' := by
  unfold ind; split_ifs <;> norm_num

theorem ind_symm (t : ℕ) (ω ω' : Ω) : M.ind t ω ω' = M.ind t ω' ω := by
  unfold ind
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (same_symm h1) h2
  · exact absurd (same_symm h2) h1
  · rfl

theorem ind_eq_of_same {t : ℕ} {ω ω'' : Ω} (h : M.Same t ω ω'') : M.ind t ω = M.ind t ω'' := by
  funext ω'
  unfold ind
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (same_trans (same_symm h) h1) h2
  · exact absurd (same_trans h h2) h1
  · rfl

theorem mass_pos (t : ℕ) (ω : Ω) : 0 < M.mass t ω := by
  simp only [mass, E]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (M.pos i).le (ind_nonneg t ω i))
    ⟨ω, mem_univ _, ?_⟩
  have : M.ind t ω ω = 1 := by unfold ind; simp only [same_refl, ↓reduceIte]
  rw [this, mul_one]
  exact M.pos ω

theorem mass_eq_of_same {t : ℕ} {ω ω' : Ω} (h : M.Same t ω ω') : M.mass t ω = M.mass t ω' := by
  unfold mass; rw [ind_eq_of_same h]

/-- The conditional expectation is determined by the history. -/
theorem condExp_adapted (t : ℕ) (f : Ω → ℝ) : M.Adapted t (M.condExp t f) := by
  intro ω ω' h
  unfold condExp mass; rw [ind_eq_of_same h]

theorem E_ind_congr {t : ℕ} {ω : Ω} {f g : Ω → ℝ} (h : ∀ ω', M.Same t ω ω' → f ω' = g ω') :
    M.E (fun ω' => M.ind t ω ω' * f ω') = M.E (fun ω' => M.ind t ω ω' * g ω') := by
  simp only [E]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  unfold ind
  split_ifs with h1
  · rw [h ω' h1]
  · ring

/-- The conditional expectation depends only on the values on `ω`'s history. -/
theorem condExp_congr {t : ℕ} {ω : Ω} {f g : Ω → ℝ} (h : ∀ ω', M.Same t ω ω' → f ω' = g ω') :
    M.condExp t f ω = M.condExp t g ω := by
  unfold condExp; rw [E_ind_congr h]

/-- Monotonicity on `ω`'s history. -/
theorem condExp_mono {t : ℕ} {ω : Ω} {f g : Ω → ℝ} (h : ∀ ω', M.Same t ω ω' → f ω' ≤ g ω') :
    M.condExp t f ω ≤ M.condExp t g ω := by
  unfold condExp
  apply div_le_div_of_nonneg_right _ (M.mass_pos t ω).le
  simp only [E]
  refine Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left ?_ (M.pos ω').le
  unfold ind
  split_ifs with h1
  · rw [one_mul, one_mul]; exact h ω' h1
  · rw [zero_mul, zero_mul]

/-- A function determined by the history is its own conditional expectation. -/
theorem condExp_of_adapted {t : ℕ} {f : Ω → ℝ} (hf : M.Adapted t f) (ω : Ω) :
    M.condExp t f ω = f ω := by
  have h1 : M.E (fun ω' => M.ind t ω ω' * f ω') = M.E (fun ω' => M.ind t ω ω' * f ω) :=
    E_ind_congr fun ω' h => (hf ω ω' h).symm
  have h2 : M.E (fun ω' => M.ind t ω ω' * f ω) = f ω * M.mass t ω := by
    simp only [mass, E]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold condExp
  rw [h1, h2, mul_div_assoc, div_self (M.mass_pos t ω).ne', mul_one]

theorem condExp_sub (t : ℕ) (f g : Ω → ℝ) (ω : Ω) :
    M.condExp t (fun ω' => f ω' - g ω') ω = M.condExp t f ω - M.condExp t g ω := by
  simp only [condExp, E]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem condExp_affine (t : ℕ) (a b : ℝ) (f : Ω → ℝ) (ω : Ω) :
    M.condExp t (fun ω' => a * f ω' + b) ω = a * M.condExp t f ω + b := by
  have h : M.E (fun ω' => M.ind t ω ω' * (a * f ω' + b)) =
      a * M.E (fun ω' => M.ind t ω ω' * f ω') + b * M.mass t ω := by
    simp only [mass, E]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold condExp
  rw [h, add_div, mul_div_assoc, mul_div_assoc, div_self (M.mass_pos t ω).ne', mul_one]

theorem sum_div_mass (t : ℕ) (ω' : Ω) :
    ∑ ω, M.p ω * M.ind t ω ω' / M.mass t ω = 1 := by
  have h : ∀ ω, M.p ω * M.ind t ω ω' / M.mass t ω = M.p ω * M.ind t ω' ω / M.mass t ω' := by
    intro ω
    by_cases hs : M.Same t ω ω'
    · rw [mass_eq_of_same hs, ind_symm]
    · have h1 : M.ind t ω ω' = 0 := by unfold ind; simp only [hs, ↓reduceIte]
      have h2 : M.ind t ω' ω = 0 := by rw [← ind_symm]; exact h1
      rw [h1, h2, mul_zero, zero_div, zero_div]
  rw [Finset.sum_congr rfl fun ω _ => h ω, ← Finset.sum_div]
  exact div_self (M.mass_pos t ω').ne'

/-- Pulling out a factor determined by the history: `E[g · E[f | F_t]] = E[g · f]`. -/
theorem E_mul_condExp {t : ℕ} {g : Ω → ℝ} (hg : M.Adapted t g) (f : Ω → ℝ) :
    M.E (fun ω => g ω * M.condExp t f ω) = M.E (fun ω => g ω * f ω) := by
  calc M.E (fun ω => g ω * M.condExp t f ω)
      = ∑ ω, ∑ ω', M.p ω' * (g ω' * f ω') * (M.p ω * M.ind t ω ω' / M.mass t ω) := by
        simp only [E]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have h : ∀ ω', M.p ω' * (g ω' * f ω') * (M.p ω * M.ind t ω ω' / M.mass t ω) =
            M.p ω * g ω / M.mass t ω * (M.p ω' * (M.ind t ω ω' * f ω')) := by
          intro ω'
          unfold ind
          split_ifs with hs
          · rw [hg ω ω' hs]; ring
          · ring
        rw [Finset.sum_congr rfl fun ω' _ => h ω', ← Finset.mul_sum]
        simp only [condExp, E]
        ring
    _ = ∑ ω', ∑ ω, M.p ω' * (g ω' * f ω') * (M.p ω * M.ind t ω ω' / M.mass t ω) :=
        Finset.sum_comm
    _ = M.E (fun ω => g ω * f ω) := by
        simp only [E]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        rw [← Finset.mul_sum]
        have h : ∑ ω, M.p ω * M.ind t ω ω' / M.mass t ω = 1 := sum_div_mass t ω'
        simp only [mul_div_assoc] at h ⊢
        rw [h, mul_one]

/-- `E[E[f | F_t]] = E[f]`. -/
theorem E_condExp (t : ℕ) (f : Ω → ℝ) : M.E (M.condExp t f) = M.E f := by
  have h := E_mul_condExp (M := M) (t := t) (g := fun _ => 1) (fun _ _ _ => rfl) f
  simp only [one_mul] at h
  exact h

/-- The tower property: for `t ≤ t'`, `E[E[f | F_t'] | F_t] = E[f | F_t]`. -/
theorem condExp_tower {t t' : ℕ} (htt : t ≤ t') (f : Ω → ℝ) (ω : Ω) :
    M.condExp t (M.condExp t' f) ω = M.condExp t f ω := by
  have hg : M.Adapted t' (M.ind t ω) := by
    intro ω1 ω2 h12
    have h := same_mono htt h12
    unfold ind
    split_ifs with a b b
    · rfl
    · exact absurd (same_trans a h) b
    · exact absurd (same_trans b (same_symm h)) a
    · rfl
  have h := E_mul_condExp hg f
  change M.E (fun ω' => M.ind t ω ω' * M.condExp t' f ω') / M.mass t ω =
    M.E (fun ω' => M.ind t ω ω' * f ω') / M.mass t ω
  rw [h]

theorem E_mul_sub (g a b : Ω → ℝ) :
    M.E (fun ω => g ω * (a ω - b ω)) = M.E (fun ω => g ω * a ω) - M.E (fun ω => g ω * b ω) := by
  simp only [E]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem E_neg (f : Ω → ℝ) : M.E (fun ω => -f ω) = -M.E f := by
  simp only [E]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable (M)

/-! ## Backward induction (Ferguson, ch. 2, equation (1)) -/

/-- `valueAux Y k n` is the value at stage `n` with `k` stages left. -/
noncomputable def valueAux (Y : ℕ → Ω → ℝ) : ℕ → ℕ → Ω → ℝ
  | 0, n => Y n
  | k + 1, n => fun ω => max (Y n ω) (M.condExp n (valueAux Y k (n + 1)) ω)

/-- Ferguson, ch. 2, equation (1): `V_J = Y_J` and `V_n = max(Y_n, E[V_{n+1} | F_n])` for
`n < J`. -/
noncomputable def value (Y : ℕ → Ω → ℝ) (J n : ℕ) : Ω → ℝ := M.valueAux Y (J - n) n

variable {M}

theorem value_of_le {Y : ℕ → Ω → ℝ} {J n : ℕ} (h : J ≤ n) : M.value Y J n = Y n := by
  unfold value; rw [Nat.sub_eq_zero_of_le h]; rfl

theorem value_of_lt {Y : ℕ → Ω → ℝ} {J n : ℕ} (h : n < J) :
    M.value Y J n = fun ω => max (Y n ω) (M.condExp n (M.value Y J (n + 1)) ω) := by
  unfold value
  obtain ⟨k, hk⟩ : ∃ k, J - n = k + 1 := ⟨J - n - 1, by omega⟩
  rw [hk, show J - (n + 1) = k by omega]
  rfl

theorem le_value (Y : ℕ → Ω → ℝ) (J n : ℕ) (ω : Ω) : Y n ω ≤ M.value Y J n ω := by
  by_cases h : J ≤ n
  · rw [value_of_le h]
  · rw [value_of_lt (by omega)]; exact le_max_left _ _

theorem condExp_le_value {Y : ℕ → Ω → ℝ} {J n : ℕ} (h : n < J) (ω : Ω) :
    M.condExp n (M.value Y J (n + 1)) ω ≤ M.value Y J n ω := by
  rw [value_of_lt h]; exact le_max_right _ _

theorem value_eq_of_stop {Y : ℕ → Ω → ℝ} {J n : ℕ} {ω : Ω}
    (h : M.condExp n (M.value Y J (n + 1)) ω ≤ Y n ω) : M.value Y J n ω = Y n ω := by
  by_cases hJ : J ≤ n
  · rw [value_of_le hJ]
  · rw [value_of_lt (by omega)]; exact max_eq_left h

theorem value_eq_of_continue {Y : ℕ → Ω → ℝ} {J n : ℕ} {ω : Ω} (hn : n < J)
    (h : Y n ω < M.condExp n (M.value Y J (n + 1)) ω) :
    M.value Y J n ω = M.condExp n (M.value Y J (n + 1)) ω := by
  rw [value_of_lt hn]; exact max_eq_right h.le

variable (M)

/-- A stopping rule with horizon `J`: it stops by stage `J`, and whether it stops at stage `t` is
determined by the history up to stage `t`. -/
def IsStoppingRule (J : ℕ) (τ : Ω → ℕ) : Prop :=
  (∀ ω, τ ω ≤ J) ∧ ∀ t ω ω', M.Same t ω ω' → (τ ω = t ↔ τ ω' = t)

/-- The expected reward `E[Y_τ]` of stopping by `τ`. -/
noncomputable def payoff (Y : ℕ → Ω → ℝ) (τ : Ω → ℕ) : ℝ := M.E (fun ω => Y (τ ω) ω)

/-- Ferguson, ch. 5, §5.2, proof of Theorem 1: the rule `N*` that stops at the first `n` with
`Y_n ≥ E[V_{n+1} | F_n]`, or at `J`. -/
noncomputable def optRule (Y : ℕ → Ω → ℝ) (J : ℕ) : Ω → ℕ :=
  firstHit J fun n ω => M.condExp n (M.value Y J (n + 1)) ω ≤ Y n ω

variable {M}

/-- Whether a stopping rule is still running after stage `n` is determined by the history up to
stage `n`. -/
theorem lt_stop_iff {J : ℕ} {τ : Ω → ℕ} (hτ : M.IsStoppingRule J τ) {n : ℕ} {ω ω' : Ω}
    (h : M.Same n ω ω') : n < τ ω ↔ n < τ ω' := by
  have key : ∀ ω ω', M.Same n ω ω' → n < τ ω → n < τ ω' := by
    intro ω ω' h hlt
    by_contra hc
    rw [not_lt] at hc
    have := (hτ.2 (τ ω') ω ω' (same_mono hc h)).2 rfl
    omega
  exact ⟨key ω ω' h, key ω' ω (same_symm h)⟩

open Classical in
theorem firstHit_isStoppingRule {J : ℕ} {S : ℕ → Ω → Prop}
    (hS : ∀ n ω ω', M.Same n ω ω' → (S n ω ↔ S n ω')) : M.IsStoppingRule J (firstHit J S) := by
  have key : ∀ t ω ω', M.Same t ω ω' → firstHit J S ω = t → firstHit J S ω' = t := by
    intro t ω ω' h ht
    unfold firstHit at ht ⊢
    rw [Nat.find_eq_iff] at ht ⊢
    obtain ⟨h1, h2⟩ := ht
    refine ⟨?_, fun m hm => ?_⟩
    · rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ((hS t ω ω' h).1 h1)
    · rintro (hmJ | hmS)
      · exact h2 m hm (Or.inl hmJ)
      · exact h2 m hm (Or.inr ((hS m ω ω' (same_mono hm.le h)).2 hmS))
  exact ⟨fun _ => firstHit_le, fun t ω ω' h => ⟨key t ω ω' h, key t ω' ω (same_symm h)⟩⟩

open Classical in
/-- The indicator that `τ` is still running after stage `n`. -/
noncomputable def running (τ : Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ := if n < τ ω then 1 else 0

theorem running_adapted {J : ℕ} {τ : Ω → ℕ} (hτ : M.IsStoppingRule J τ) (n : ℕ) :
    M.Adapted n (running τ n) := by
  intro ω ω' h
  have hi := lt_stop_iff hτ h
  unfold running
  split_ifs with a b b
  · rfl
  · exact absurd (hi.1 a) b
  · exact absurd (hi.2 b) a
  · rfl

/-- The value stopped at `τ` or at stage `n`, whichever comes first, changes from `n` to `n + 1`
only where `τ` is still running. -/
theorem stopped_step (V : ℕ → Ω → ℝ) (τ : Ω → ℕ) (n : ℕ) :
    M.E (fun ω => V (min (τ ω) (n + 1)) ω) = M.E (fun ω => V (min (τ ω) n) ω) +
      M.E (fun ω => running τ n ω * (V (n + 1) ω - V n ω)) := by
  simp only [E]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold running
  split_ifs with h
  · rw [min_eq_right (by omega : n + 1 ≤ τ ω), min_eq_right h.le]; ring
  · rw [min_eq_left (by omega : τ ω ≤ n + 1), min_eq_left (by omega : τ ω ≤ n)]; ring

theorem stopped_step_condExp {Y : ℕ → Ω → ℝ} {J : ℕ} {τ : Ω → ℕ} (hτ : M.IsStoppingRule J τ)
    (n : ℕ) :
    M.E (fun ω => M.value Y J (min (τ ω) (n + 1)) ω) =
      M.E (fun ω => M.value Y J (min (τ ω) n) ω) +
      M.E (fun ω => running τ n ω *
        (M.condExp n (M.value Y J (n + 1)) ω - M.value Y J n ω)) := by
  rw [stopped_step, E_mul_sub, E_mul_sub, E_mul_condExp (running_adapted hτ n)]

theorem stopped_le {Y : ℕ → Ω → ℝ} {J : ℕ} {τ : Ω → ℕ} (hτ : M.IsStoppingRule J τ) (n : ℕ) :
    M.E (fun ω => M.value Y J (min (τ ω) n) ω) ≤ M.E (M.value Y J 0) := by
  induction n with
  | zero => simp only [Nat.min_zero]; exact le_refl _
  | succ n ih =>
    rw [stopped_step_condExp hτ]
    have h : M.E (fun ω => running τ n ω *
        (M.condExp n (M.value Y J (n + 1)) ω - M.value Y J n ω)) ≤ 0 := by
      simp only [E]
      refine Finset.sum_nonpos fun ω _ => mul_nonpos_of_nonneg_of_nonpos (M.pos ω).le ?_
      unfold running
      split_ifs with hn
      · have := condExp_le_value (M := M) (Y := Y) (lt_of_lt_of_le hn (hτ.1 ω)) ω
        linarith
      · rw [zero_mul]
    linarith

/-- Ferguson, ch. 2, equation (1), and ch. 5, §5.2, proof of Theorem 1: no stopping rule expects
more than `E[V_0]`, and the rule `N*` expects exactly `E[V_0]`. -/
theorem backward_induction_optimal {Y : ℕ → Ω → ℝ} (hY : ∀ t, M.Adapted t (Y t)) (J : ℕ) :
    (∀ τ, M.IsStoppingRule J τ → M.payoff Y τ ≤ M.E (M.value Y J 0)) ∧
      M.IsStoppingRule J (M.optRule Y J) ∧ M.payoff Y (M.optRule Y J) = M.E (M.value Y J 0) := by
  refine ⟨fun τ hτ => ?_, ?_, ?_⟩
  · have h1 : M.payoff Y τ ≤ M.E (fun ω => M.value Y J (min (τ ω) J) ω) := by
      simp only [payoff, E]
      refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (M.pos ω).le
      rw [min_eq_left (hτ.1 ω)]
      exact le_value Y J (τ ω) ω
    exact h1.trans (stopped_le hτ J)
  · refine firstHit_isStoppingRule fun n ω ω' h => ?_
    rw [condExp_adapted n _ ω ω' h, hY n ω ω' h]
  · set τ := M.optRule Y J with hτdef
    have hτ : M.IsStoppingRule J τ := by
      refine firstHit_isStoppingRule fun n ω ω' h => ?_
      rw [condExp_adapted n _ ω ω' h, hY n ω ω' h]
    have h1 : M.payoff Y τ = M.E (fun ω => M.value Y J (min (τ ω) J) ω) := by
      simp only [payoff, E]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [min_eq_left (hτ.1 ω)]
      rcases firstHit_spec (J := J)
          (S := fun n ω => M.condExp n (M.value Y J (n + 1)) ω ≤ Y n ω) (ω := ω) with h | h
      · rw [hτdef, optRule, h, value_of_le le_rfl]
      · rw [hτdef, optRule, value_eq_of_stop h]
    have h2 : ∀ n, M.E (fun ω => M.value Y J (min (τ ω) n) ω) = M.E (M.value Y J 0) := by
      intro n
      induction n with
      | zero => simp only [Nat.min_zero]
      | succ n ih =>
        rw [stopped_step_condExp hτ, ih]
        have h : M.E (fun ω => running τ n ω *
            (M.condExp n (M.value Y J (n + 1)) ω - M.value Y J n ω)) = 0 := by
          simp only [E]
          refine Finset.sum_eq_zero fun ω _ => ?_
          unfold running
          split_ifs with hn
          · have hm := firstHit_min hn
            have hnJ : n < J := lt_of_lt_of_le hn (hτ.1 ω)
            rw [value_eq_of_continue hnJ (not_le.mp hm.2)]
            ring
          · ring
        rw [h, add_zero]
    rw [h1, h2]

/-! ## The one-stage look-ahead rule (Ferguson, ch. 5, §5.1–5.2) -/

variable (M)

/-- The event `A_n` of Ferguson, ch. 5, §5.2, Definition: `Y_n ≥ E[Y_{n+1} | F_n]`, where the
one-stage look-ahead rule stops. -/
def OneStepStop (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Prop := M.condExp n (Y (n + 1)) ω ≤ Y n ω

/-- Ferguson, ch. 5, §5.1, equation (2): the one-stage look-ahead rule
`N_1 = min {n ≥ 0 : Y_n ≥ E[Y_{n+1} | F_n]}`, stopped at `J` at the latest. -/
noncomputable def oneStepRule (Y : ℕ → Ω → ℝ) (J : ℕ) : Ω → ℕ := firstHit J (M.OneStepStop Y)

/-- Ferguson, ch. 5, §5.2, Definition, equation (12), with horizon `J`: `A_n ⊂ A_{n+1}` for
`n + 1 < J`. -/
def IsMonotone (Y : ℕ → Ω → ℝ) (J : ℕ) : Prop :=
  ∀ n ω, n + 2 ≤ J → M.OneStepStop Y n ω → M.OneStepStop Y (n + 1) ω

variable {M}

/-- Where `A_n` holds at `ω`, monotonicity gives `A_m` for `n ≤ m < J` at every state sharing
`ω`'s history up to stage `n`. -/
theorem stop_spreads {Y : ℕ → Ω → ℝ} (hY : ∀ t, M.Adapted t (Y t)) {J : ℕ}
    (hmono : M.IsMonotone Y J) {n : ℕ} {ω ω' : Ω} (hA : M.OneStepStop Y n ω)
    (h : M.Same n ω ω') : ∀ m, n ≤ m → m + 1 ≤ J → M.OneStepStop Y m ω' := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    unfold OneStepStop at hA ⊢
    rw [← condExp_adapted n _ ω ω' h, ← hY n ω ω' h]
    exact hA
  | succ m _ ih =>
    intro hmJ
    exact hmono m ω' (by omega) (ih (by omega))

/-- Ferguson, ch. 5, §5.2, proof of Theorem 1: where `A_m` holds, downward induction gives
`V_m = Y_m`. -/
theorem value_eq_of_oneStepStop {Y : ℕ → Ω → ℝ} (hY : ∀ t, M.Adapted t (Y t)) {J : ℕ}
    (hmono : M.IsMonotone Y J) :
    ∀ k m, J - m = k → m ≤ J → ∀ ω, (m = J ∨ M.OneStepStop Y m ω) →
      M.value Y J m ω = Y m ω := by
  intro k
  induction k with
  | zero =>
    intro m hk hm ω _
    rw [value_of_le (by omega)]
  | succ k ih =>
    intro m hk hm ω hcase
    have hA : M.OneStepStop Y m ω := by
      rcases hcase with h | h
      · omega
      · exact h
    apply value_eq_of_stop
    have hc : M.condExp m (M.value Y J (m + 1)) ω = M.condExp m (Y (m + 1)) ω := by
      refine condExp_congr fun ω' h => ih (m + 1) (by omega) (by omega) ω' ?_
      by_cases hJ : m + 1 = J
      · exact Or.inl hJ
      · exact Or.inr (stop_spreads hY hmono hA h (m + 1) (by omega) (by omega))
    rw [hc]
    exact hA

/-- In a monotone problem the one-stage look-ahead rule and `N*` coincide. -/
theorem oneStepRule_eq_optRule {Y : ℕ → Ω → ℝ} (hY : ∀ t, M.Adapted t (Y t)) {J : ℕ}
    (hmono : M.IsMonotone Y J) (ω : Ω) : M.oneStepRule Y J ω = M.optRule Y J ω := by
  refine firstHit_congr fun n hn => ⟨fun hA => ?_, fun hopt => ?_⟩
  · have hV := value_eq_of_oneStepStop hY hmono (J - n) n rfl hn.le ω (Or.inr hA)
    have := condExp_le_value (M := M) (Y := Y) hn ω
    linarith
  · exact (condExp_mono fun ω' _ => le_value Y J (n + 1) ω').trans hopt

/-- Ferguson, ch. 5, §5.2, Theorem 1: in a finite-horizon monotone problem the one-stage
look-ahead rule is optimal. -/
theorem oneStep_optimal {Y : ℕ → Ω → ℝ} (hY : ∀ t, M.Adapted t (Y t)) {J : ℕ}
    (hmono : M.IsMonotone Y J) :
    M.IsStoppingRule J (M.oneStepRule Y J) ∧
      M.payoff Y (M.oneStepRule Y J) = M.E (M.value Y J 0) ∧
      ∀ τ, M.IsStoppingRule J τ → M.payoff Y τ ≤ M.payoff Y (M.oneStepRule Y J) := by
  obtain ⟨hall, hst, hpay⟩ := backward_induction_optimal hY J
  have heq : M.oneStepRule Y J = M.optRule Y J := funext (oneStepRule_eq_optRule hY hmono)
  rw [heq]
  exact ⟨hst, hpay, fun τ hτ => hpay ▸ hall τ hτ⟩

/-! ## The forecast rule (Ferguson, ch. 5, §5.1, equation (8)) -/

variable (M)

/-- Where the forecast rule stops at stage `n`: no horizon `h ∈ H` with `n + h ≤ J` has
`E[Y_{n+h} | F_n] > Y_n`. -/
def ForecastStop (Y : ℕ → Ω → ℝ) (J : ℕ) (H : Finset ℕ) (n : ℕ) (ω : Ω) : Prop :=
  ∀ h ∈ H, n + h ≤ J → M.condExp n (Y (n + h)) ω ≤ Y n ω

/-- The forecast rule: continue at stage `n < J` while some horizon `h ∈ H` with `n + h ≤ J`
has `E[Y_{n+h} | F_n] > Y_n`. It is Ferguson's one-time look-ahead rule `T_1` (ch. 5, §5.1,
equation (8)) with the future times `t` restricted to `n + h`, `h ∈ H`, and the horizon `J`. -/
noncomputable def forecastRule (Y : ℕ → Ω → ℝ) (J : ℕ) (H : Finset ℕ) : Ω → ℕ :=
  firstHit J (M.ForecastStop Y J H)

variable {M}

/-- Where `A_n` holds, every forecast is at most `Y_n`: by the tower property and
`A_n ⊂ A_{n+1} ⊂ ⋯`, `E[Y_{n+i+1} | F_n] ≤ E[Y_{n+i} | F_n] ≤ ⋯ ≤ Y_n`. -/
theorem forecast_le_of_oneStepStop {Y : ℕ → Ω → ℝ} (hY : ∀ t, M.Adapted t (Y t)) {J : ℕ}
    (hmono : M.IsMonotone Y J) {n : ℕ} {ω : Ω} (hA : M.OneStepStop Y n ω) :
    ∀ i, n + i ≤ J → M.condExp n (Y (n + i)) ω ≤ Y n ω := by
  intro i
  induction i with
  | zero => intro _; exact (condExp_of_adapted (hY n) ω).le
  | succ i ih =>
    intro hi
    have htower : M.condExp n (Y (n + (i + 1))) ω =
        M.condExp n (M.condExp (n + i) (Y (n + i + 1))) ω :=
      (condExp_tower (by omega) _ ω).symm
    have hle : M.condExp n (M.condExp (n + i) (Y (n + i + 1))) ω ≤
        M.condExp n (Y (n + i)) ω :=
      condExp_mono fun ω' h => stop_spreads hY hmono hA h (n + i) (by omega) (by omega)
    rw [htower]
    exact hle.trans (ih (by omega))

/-- In a monotone problem with `1 ∈ H`, the forecast rule stops at `n < J` exactly where the
one-stage look-ahead rule stops. -/
theorem forecastStop_iff {Y : ℕ → Ω → ℝ} (hY : ∀ t, M.Adapted t (Y t)) {J : ℕ}
    (hmono : M.IsMonotone Y J) {H : Finset ℕ} (h1 : 1 ∈ H) {n : ℕ} (hn : n < J) (ω : Ω) :
    M.ForecastStop Y J H n ω ↔ M.OneStepStop Y n ω :=
  ⟨fun h => h 1 h1 (by omega), fun hA h _ hh => forecast_le_of_oneStepStop hY hmono hA h hh⟩

theorem forecastRule_eq_oneStepRule {Y : ℕ → Ω → ℝ} (hY : ∀ t, M.Adapted t (Y t)) {J : ℕ}
    (hmono : M.IsMonotone Y J) {H : Finset ℕ} (h1 : 1 ∈ H) (ω : Ω) :
    M.forecastRule Y J H ω = M.oneStepRule Y J ω :=
  firstHit_congr fun _ hn => forecastStop_iff hY hmono h1 hn ω

/-- Ferguson, ch. 5, §5.2, Theorem 1 with the argument of Corollary 1, for the forecast rule: in a
finite-horizon monotone problem, the forecast rule over any set of horizons containing 1 equals
the one-stage look-ahead rule and is optimal. -/
theorem forecast_optimal {Y : ℕ → Ω → ℝ} (hY : ∀ t, M.Adapted t (Y t)) {J : ℕ}
    (hmono : M.IsMonotone Y J) {H : Finset ℕ} (h1 : 1 ∈ H) :
    M.forecastRule Y J H = M.oneStepRule Y J ∧
      M.IsStoppingRule J (M.forecastRule Y J H) ∧
      M.payoff Y (M.forecastRule Y J H) = M.E (M.value Y J 0) ∧
      ∀ τ, M.IsStoppingRule J τ → M.payoff Y τ ≤ M.payoff Y (M.forecastRule Y J H) := by
  have heq : M.forecastRule Y J H = M.oneStepRule Y J :=
    funext (forecastRule_eq_oneStepRule hY hmono h1)
  rw [heq]
  exact ⟨rfl, oneStep_optimal hY hmono⟩

/-! ## Total costs -/

/-- The reward of stopping at stage `t` with plan `U t` after buying `t` blocks at price `c`:
minus the total cost `U t + t c`. -/
def negTotalCost (U : ℕ → Ω → ℝ) (c : ℝ) (t : ℕ) (ω : Ω) : ℝ := -(U t ω + t * c)

variable (M)

/-- The total cost rule: continue at stage `n < J` while some horizon `h ∈ H` with `n + h ≤ J`
has an expected saving `E[U_n − U_{n+h} | F_n]` above its price `h c`. -/
noncomputable def totalCostRule (U : ℕ → Ω → ℝ) (c : ℝ) (J : ℕ) (H : Finset ℕ) : Ω → ℕ :=
  firstHit J fun n ω =>
    ∀ h ∈ H, n + h ≤ J → M.condExp n (fun ω' => U n ω' - U (n + h) ω') ω ≤ h * c

variable {M}

theorem total_cost_stop_iff {U : ℕ → Ω → ℝ} (c : ℝ) {n : ℕ} (hU : M.Adapted n (U n)) (h : ℕ)
    (ω : Ω) :
    M.condExp n (negTotalCost U c (n + h)) ω ≤ negTotalCost U c n ω ↔
      M.condExp n (fun ω' => U n ω' - U (n + h) ω') ω ≤ h * c := by
  have hf : negTotalCost U c (n + h) =
      fun ω' => (-1) * U (n + h) ω' + (-(((n + h : ℕ) : ℝ) * c)) := by
    funext ω'; unfold negTotalCost; ring
  rw [hf, condExp_affine, condExp_sub, condExp_of_adapted hU]
  unfold negTotalCost
  rw [Nat.cast_add]
  constructor <;> intro hle <;> linarith

/-- The total cost rule is the forecast rule for the reward `−(U_t + t c)`. -/
theorem totalCostRule_eq_forecastRule {U : ℕ → Ω → ℝ} (hU : ∀ t, M.Adapted t (U t)) (c : ℝ)
    (J : ℕ) (H : Finset ℕ) : M.totalCostRule U c J H = M.forecastRule (negTotalCost U c) J H := by
  funext ω
  refine firstHit_congr fun n _ => ?_
  exact forall₂_congr fun h _ => imp_congr_right fun _ => (total_cost_stop_iff c (hU n) h ω).symm

/-- Ferguson, ch. 5, §5.2, Theorem 1, for total costs: when the problem with reward
`−(U_t + t c)` is monotone, the total cost rule over any set of horizons containing 1 is a stopping
rule and no stopping rule has a smaller expected total cost. -/
theorem total_cost_optimal {U : ℕ → Ω → ℝ} (hU : ∀ t, M.Adapted t (U t)) (c : ℝ) {J : ℕ}
    (hmono : M.IsMonotone (negTotalCost U c) J) {H : Finset ℕ} (h1 : 1 ∈ H) :
    M.IsStoppingRule J (M.totalCostRule U c J H) ∧
      ∀ τ, M.IsStoppingRule J τ →
        M.E (fun ω => U (M.totalCostRule U c J H ω) ω + M.totalCostRule U c J H ω * c) ≤
          M.E (fun ω => U (τ ω) ω + τ ω * c) := by
  have hY : ∀ t, M.Adapted t (negTotalCost U c t) := fun t ω ω' h => by
    unfold negTotalCost; rw [hU t ω ω' h]
  obtain ⟨_, hst, _, hopt⟩ := forecast_optimal hY hmono h1
  rw [totalCostRule_eq_forecastRule hU c J H]
  refine ⟨hst, fun τ hτ => ?_⟩
  have h := hopt τ hτ
  unfold payoff at h
  have e : ∀ σ : Ω → ℕ, M.E (fun ω => negTotalCost U c (σ ω) ω) =
      -M.E (fun ω => U (σ ω) ω + σ ω * c) := fun σ => by
    unfold negTotalCost; exact E_neg _
  rw [e, e] at h
  linarith

end Model

end AlgoDesign.Approx.Stopping.Forecast
