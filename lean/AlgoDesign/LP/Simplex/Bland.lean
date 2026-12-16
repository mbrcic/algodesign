/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# The simplex method: Bland's rule never revisits a basis

Matoušek and Gärtner, *Understanding and Using Linear Programming* (2006), Theorem 5.8.1,
pp. 73–76, on a dictionary model of the method.

## The dictionary model

Equational form: `N` variables, the system `A x = b` (`A : Matrix (Fin m) (Fin N) ℚ`), objective
`cᵀ x` to maximize. A dictionary has a basis `B` (a finset of variables) and numbers `p`, `q`, `z0`,
`r` read as

* `x i = p i + ∑ j ∉ B, q i j * x j` for each basic `i`,
* `z = z0 + ∑ j ∉ B, r j * x j`.

Entries of `p`, `q`, `r` outside these index ranges are never read.

`Valid` is semantic: the rows have exactly the solutions of `A x = b` among *all* `x : Fin N → ℚ`
(no sign condition), and on those solutions `cᵀ x` equals the `z`-row. This is what the proof
needs, because it plugs a non-feasible point into a dictionary's rows. `Feasible`: `p i ≥ 0` for
basic `i`.

Bland's rule is stated as a relation on a dictionary (`BlandEnters`, `BlandLeaves`): the entering
variable is the lowest-index nonbasic variable with positive reduced cost; the leaving variable
minimizes the ratio `-p i / q i e` over basic `i` with `q i e < 0`, ties to the lowest index. A
pivot (`Step`) is any valid dictionary whose basis is `B - {l} + {e}`; the theorem never needs the
pivot's arithmetic, only that the next dictionary is valid for the new basis, so it covers every
pivot formula that produces one. `Simplex/Terminates.lean` shows that the tableau's pivot is one.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace AlgoDesign.LP.Simplex.Bland

open Matrix Finset

/-- A dictionary over `N` variables. -/
structure Dict (N : ℕ) where
  /-- The basic variables. -/
  basis : Finset (Fin N)
  /-- The value of each basic variable when every nonbasic variable is zero. -/
  p : Fin N → ℚ
  /-- `q i j`: the coefficient of nonbasic `x j` in the row of basic `x i`. -/
  q : Fin N → Fin N → ℚ
  /-- The objective value at the dictionary's basic solution. -/
  z0 : ℚ
  /-- The reduced cost of each nonbasic variable. -/
  r : Fin N → ℚ

namespace Dict

variable {m N : ℕ} (D : Dict N)

/-- Right side of basic variable `i`'s row at `x`. -/
def row (x : Fin N → ℚ) (i : Fin N) : ℚ := D.p i + ∑ j ∈ D.basisᶜ, D.q i j * x j

/-- The `z`-row at `x`. -/
def obj (x : Fin N → ℚ) : ℚ := D.z0 + ∑ j ∈ D.basisᶜ, D.r j * x j

/-- The dictionary is equivalent to `A x = b`, objective `cᵀ x`, over all of `ℚ^N`. -/
def Valid (A : Matrix (Fin m) (Fin N) ℚ) (b : Fin m → ℚ) (c : Fin N → ℚ) : Prop :=
  (∀ x, A *ᵥ x = b ↔ ∀ i ∈ D.basis, x i = D.row x i) ∧
  ∀ x, A *ᵥ x = b → c ⬝ᵥ x = D.obj x

/-- Every basic variable has a nonnegative value. -/
def Feasible : Prop := ∀ i ∈ D.basis, 0 ≤ D.p i

/-- The basic solution: `p` on the basis, zero elsewhere. -/
def bfs : Fin N → ℚ := fun j => if j ∈ D.basis then D.p j else 0

/-- The ratio of the minimum-ratio test for entering variable `e`, row `i`. -/
def ratio (e i : Fin N) : ℚ := -D.p i / D.q i e

/-- Bland's entering rule: `e` is the lowest-index nonbasic variable with positive reduced cost. -/
def BlandEnters (e : Fin N) : Prop :=
  e ∉ D.basis ∧ 0 < D.r e ∧ ∀ j ∉ D.basis, 0 < D.r j → e ≤ j

/-- Bland's leaving rule: `l` minimizes the ratio among basic rows with `q i e < 0`, ties to the
lowest index. -/
def BlandLeaves (e l : Fin N) : Prop :=
  l ∈ D.basis ∧ D.q l e < 0 ∧
    ∀ i ∈ D.basis, D.q i e < 0 → D.ratio e l ≤ D.ratio e i ∧ (D.ratio e i = D.ratio e l → l ≤ i)

end Dict

/-- One pivot with Bland's rule: `e` enters, `l` leaves. -/
def Step {N : ℕ} (D D' : Dict N) (e l : Fin N) : Prop :=
  D.BlandEnters e ∧ D.BlandLeaves e l ∧ D'.basis = insert e (D.basis.erase l)

section Lemmas

variable {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℚ} {b : Fin m → ℚ} {c : Fin N → ℚ}

namespace Dict

variable {D : Dict N}

lemma bfs_of_mem {j : Fin N} (h : j ∈ D.basis) : D.bfs j = D.p j := by simp [Dict.bfs, h]

lemma bfs_of_notMem {j : Fin N} (h : j ∉ D.basis) : D.bfs j = 0 := by simp [Dict.bfs, h]

/-- A sum over the nonbasic variables, of a point that vanishes at every nonbasic variable but
`e`, is its `e` term. -/
lemma sum_single (f x : Fin N → ℚ) {e : Fin N} (he : e ∉ D.basis)
    (h0 : ∀ j ∉ D.basis, j ≠ e → x j = 0) :
    ∑ j ∈ D.basisᶜ, f j * x j = f e * x e :=
  Finset.sum_eq_single_of_mem e (mem_compl.mpr he)
    (fun j hj hje => by rw [h0 j (mem_compl.mp hj) hje, mul_zero])

lemma sum_zero (f x : Fin N → ℚ) (h0 : ∀ j ∉ D.basis, x j = 0) :
    ∑ j ∈ D.basisᶜ, f j * x j = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [h0 j (mem_compl.mp hj), mul_zero]

lemma Valid.bfs_sol (hD : D.Valid A b c) : A *ᵥ D.bfs = b :=
  (hD.1 _).mpr fun i hi => by
    rw [row, sum_zero _ _ (fun j hj => bfs_of_notMem hj), add_zero, bfs_of_mem hi]

/-- A solution of `A x = b` that is zero off the basis is the basic solution. -/
lemma Valid.eq_bfs (hD : D.Valid A b c) {x : Fin N → ℚ} (hx : A *ᵥ x = b)
    (h0 : ∀ j ∉ D.basis, x j = 0) : x = D.bfs := by
  funext j
  by_cases hj : j ∈ D.basis
  · rw [bfs_of_mem hj, (hD.1 x).mp hx j hj, row, sum_zero _ _ h0, add_zero]
  · rw [bfs_of_notMem hj, h0 j hj]

lemma Valid.obj_bfs (hD : D.Valid A b c) : c ⬝ᵥ D.bfs = D.z0 := by
  rw [hD.2 _ hD.bfs_sol, obj, sum_zero _ _ (fun j hj => bfs_of_notMem hj), add_zero]

lemma ratio_nonneg (hf : D.Feasible) {e l : Fin N} (hl : D.BlandLeaves e l) :
    0 ≤ D.ratio e l :=
  div_nonneg_of_nonpos (neg_nonpos.mpr (hf l hl.1)) hl.2.1.le

end Dict

section Step

variable {D D' : Dict N} {e l : Fin N}

lemma Step.mem_iff (hs : Step D D' e l) (j : Fin N) :
    j ∈ D'.basis ↔ j = e ∨ (j ≠ l ∧ j ∈ D.basis) := by
  rw [hs.2.2, mem_insert, mem_erase]

lemma Step.e_notMem (hs : Step D D' e l) : e ∉ D.basis := hs.1.1

lemma Step.l_mem (hs : Step D D' e l) : l ∈ D.basis := hs.2.1.1

lemma Step.l_ne_e (hs : Step D D' e l) : l ≠ e := fun h => hs.e_notMem (h ▸ hs.l_mem)

lemma Step.notMem_of_notMem (hs : Step D D' e l) {j : Fin N} (hj : j ∉ D.basis) (hje : j ≠ e) :
    j ∉ D'.basis := by
  rw [hs.mem_iff]
  rintro (h | h)
  · exact hje h
  · exact hj h.2

lemma Step.l_notMem' (hs : Step D D' e l) : l ∉ D'.basis := by
  rw [hs.mem_iff]
  rintro (h | h)
  · exact hs.l_ne_e h
  · exact h.1 rfl

/-- In the new basic solution, each old basic variable moves along the entering column. -/
lemma Step.bfs_row (hD : D.Valid A b c) (hD' : D'.Valid A b c) (hs : Step D D' e l) {i : Fin N}
    (hi : i ∈ D.basis) : D'.bfs i = D.p i + D.q i e * D'.bfs e := by
  rw [(hD.1 _).mp hD'.bfs_sol i hi, Dict.row,
    Dict.sum_single _ _ hs.e_notMem
      (fun j hj hje => Dict.bfs_of_notMem (hs.notMem_of_notMem hj hje))]

/-- The entering variable's new value is the minimum ratio. -/
lemma Step.bfs_e (hD : D.Valid A b c) (hD' : D'.Valid A b c) (hs : Step D D' e l) :
    D'.bfs e = D.ratio e l := by
  have h := hs.bfs_row hD hD' hs.l_mem
  rw [Dict.bfs_of_notMem hs.l_notMem'] at h
  have hq : D.q l e ≠ 0 := hs.2.1.2.1.ne
  rw [Dict.ratio, eq_div_iff hq]
  linarith

lemma Step.obj (hD : D.Valid A b c) (hD' : D'.Valid A b c) (hs : Step D D' e l) :
    c ⬝ᵥ D'.bfs = c ⬝ᵥ D.bfs + D.r e * D.ratio e l := by
  rw [hD.obj_bfs, hD.2 _ hD'.bfs_sol, Dict.obj,
    Dict.sum_single _ _ hs.e_notMem
      (fun j hj hje => Dict.bfs_of_notMem (hs.notMem_of_notMem hj hje)),
    hs.bfs_e hD hD']

lemma Step.feasible (hD : D.Valid A b c) (hD' : D'.Valid A b c) (hs : Step D D' e l)
    (hf : D.Feasible) : D'.Feasible := by
  intro i hi
  rw [← Dict.bfs_of_mem hi]
  rcases (hs.mem_iff i).mp hi with rfl | ⟨hil, hiB⟩
  · rw [hs.bfs_e hD hD']
    exact Dict.ratio_nonneg hf hs.2.1
  · rw [hs.bfs_row hD hD' hiB, hs.bfs_e hD hD']
    have hθ := Dict.ratio_nonneg hf hs.2.1
    rcases le_or_gt 0 (D.q i e) with hq | hq
    · have := hf i hiB
      positivity
    · have hmin := (hs.2.1.2.2 i hiB hq).1
      have : D.q i e * D.ratio e i = -D.p i := by
        have hne := hq.ne
        rw [Dict.ratio, mul_div_assoc', mul_neg, neg_div, mul_div_cancel_left₀ _ hne]
      nlinarith

end Step

end Lemmas

section Run

variable {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℚ} {b : Fin m → ℚ} {c : Fin N → ℚ}
  {D : ℕ → Dict N} {E L : ℕ → Fin N} {T : ℕ}

/-- Every dictionary of a run from a feasible dictionary is feasible. -/
lemma run_feasible (hval : ∀ t ≤ T, (D t).Valid A b c) (hfeas : (D 0).Feasible)
    (hstep : ∀ t < T, Step (D t) (D (t + 1)) (E t) (L t)) : ∀ t ≤ T, (D t).Feasible := by
  intro t
  induction t with
  | zero => exact fun _ => hfeas
  | succ t ih =>
    intro ht
    exact (hstep t ht).feasible (hval t (by omega)) (hval (t + 1) ht) (ih (by omega))

/-- The objective value of the basic solution never decreases along a run. -/
lemma run_obj_mono (hval : ∀ t ≤ T, (D t).Valid A b c) (hfeas : (D 0).Feasible)
    (hstep : ∀ t < T, Step (D t) (D (t + 1)) (E t) (L t)) {t t' : ℕ} (htt : t ≤ t')
    (ht' : t' ≤ T) : c ⬝ᵥ (D t).bfs ≤ c ⬝ᵥ (D t').bfs := by
  induction t', htt using Nat.le_induction with
  | base => exact le_rfl
  | succ t' htt ih =>
    refine (ih (by omega)).trans ?_
    have hs := hstep t' (by omega)
    rw [hs.obj (hval t' (by omega)) (hval (t' + 1) ht')]
    have h1 := hs.1.2.1
    have h2 := Dict.ratio_nonneg (run_feasible hval hfeas hstep t' (by omega)) hs.2.1
    nlinarith

section Cycle

variable (hval : ∀ t ≤ T, (D t).Valid A b c) (hfeas : (D 0).Feasible)
  (hstep : ∀ t < T, Step (D t) (D (t + 1)) (E t) (L t))
  {k k' : ℕ} (hkk : k < k') (hk'T : k' ≤ T) (hB : (D k).basis = (D k').basis)
include hval hfeas hstep hkk hk'T hB

/-- Claim of M-G p. 73: along a cycle the basic solution never moves. -/
lemma cycle_bfs_const : ∀ t, k ≤ t → t ≤ k' → (D t).bfs = (D k).bfs := by
  have hend : (D k').bfs = (D k).bfs :=
    (hval k (by omega)).eq_bfs (hval k' hk'T).bfs_sol
      (fun j hj => Dict.bfs_of_notMem (hB ▸ hj))
  have hval_eq : ∀ t, k ≤ t → t ≤ k' → c ⬝ᵥ (D t).bfs = c ⬝ᵥ (D k).bfs := fun t h1 h2 =>
    le_antisymm (by
      have := run_obj_mono hval hfeas hstep h2 hk'T
      rwa [hend] at this) (run_obj_mono hval hfeas hstep h1 (by omega))
  intro t h1 h2
  induction t, h1 using Nat.le_induction with
  | base => rfl
  | succ t h1 ih =>
    have hs := hstep t (by omega)
    have hD := hval t (by omega)
    have hD' := hval (t + 1) (by omega)
    have hθ : (D t).ratio (E t) (L t) = 0 := by
      have h := hs.obj hD hD'
      rw [hval_eq t h1 (by omega), hval_eq (t + 1) (by omega) h2] at h
      have hr := hs.1.2.1
      have : (D t).r (E t) * (D t).ratio (E t) (L t) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hr.ne'
      · exact h
    rw [← ih (by omega)]
    funext j
    by_cases hje : j = E t
    · subst hje
      rw [hs.bfs_e hD hD', hθ, Dict.bfs_of_notMem hs.e_notMem]
    · by_cases hj : j ∈ (D t).basis
      · rw [hs.bfs_row hD hD' hj, hs.bfs_e hD hD', hθ, mul_zero, add_zero, Dict.bfs_of_mem hj]
      · rw [Dict.bfs_of_notMem hj, Dict.bfs_of_notMem (hs.notMem_of_notMem hj hje)]

/-- Every variable that enters during the cycle is zero in the cycle's basic solution. -/
lemma cycle_fickle_zero {t : ℕ} (h1 : k ≤ t) (h2 : t < k') : (D k).bfs (E t) = 0 := by
  rw [← cycle_bfs_const hval hfeas hstep hkk hk'T hB t h1 h2.le]
  exact Dict.bfs_of_notMem (hstep t (by omega)).e_notMem

/-- A variable that never enters during the cycle keeps its status throughout. -/
lemma cycle_status_const {j : Fin N} (hj : ∀ t, k ≤ t → t < k' → E t ≠ j) :
    ∀ t, k ≤ t → t ≤ k' → (j ∈ (D t).basis ↔ j ∈ (D k).basis) := by
  have down : ∀ t t', k ≤ t → t ≤ t' → t' ≤ k' → j ∈ (D t').basis → j ∈ (D t).basis := by
    intro t t' h1 htt h2
    induction t', htt using Nat.le_induction with
    | base => exact id
    | succ t' htt ih =>
      intro hmem
      apply ih (by omega)
      rcases ((hstep t' (by omega)).mem_iff j).mp hmem with h | h
      · exact absurd h.symm (hj t' (by omega) (by omega))
      · exact h.2
  intro t h1 h2
  constructor
  · exact down k t le_rfl h1 h2
  · intro hk
    exact down t k' h1 h2 le_rfl (hB ▸ hk)

/-- A variable that enters during the cycle also leaves during it. -/
lemma cycle_fickle_leaves {t : ℕ} (h1 : k ≤ t) (h2 : t < k') :
    ∃ s, k ≤ s ∧ s < k' ∧ L s = E t := by
  by_contra hno
  push Not at hno
  have up : ∀ s s', k ≤ s → s ≤ s' → s' ≤ k' → E t ∈ (D s).basis → E t ∈ (D s').basis := by
    intro s s' hs1 hss hs2
    induction s', hss using Nat.le_induction with
    | base => exact id
    | succ s' hss ih =>
      intro hmem
      have := ih (by omega) hmem
      rw [(hstep s' (by omega)).mem_iff]
      exact Or.inr ⟨fun h => hno s' (by omega) (by omega) h.symm, this⟩
  have hin : E t ∈ (D (t + 1)).basis := ((hstep t (by omega)).mem_iff _).mpr (Or.inl rfl)
  have hk : E t ∈ (D k).basis := hB ▸ up (t + 1) k' (by omega) (by omega) le_rfl hin
  exact (hstep t (by omega)).e_notMem (up k t le_rfl h1 h2.le hk)

end Cycle

/-- **Bland's rule never revisits a basis** (M-G Theorem 5.8.1, pp. 73-76). Along a run of valid
dictionaries, started from a feasible one, in which each step is a Bland pivot, no two
dictionaries have the same basis. -/
theorem bland_no_cycle (hval : ∀ t ≤ T, (D t).Valid A b c) (hfeas : (D 0).Feasible)
    (hstep : ∀ t < T, Step (D t) (D (t + 1)) (E t) (L t))
    {k k' : ℕ} (hkk : k < k') (hk'T : k' ≤ T) : (D k).basis ≠ (D k').basis := by
  intro hB
  -- the fickle variables: those entering during the cycle
  set F : Finset (Fin N) := (Finset.Ico k k').image E with hF
  have hFmem : ∀ j, j ∈ F ↔ ∃ t, k ≤ t ∧ t < k' ∧ E t = j := by
    intro j
    simp only [hF, mem_image, mem_Ico]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, h3⟩; exact ⟨t, h1, h2, h3⟩
    · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, ⟨h1, h2⟩, h3⟩
  have hFne : F.Nonempty := ⟨E k, (hFmem _).mpr ⟨k, le_rfl, hkk, rfl⟩⟩
  set v := F.max' hFne with hv
  have hvF : v ∈ F := F.max'_mem hFne
  have hle_v : ∀ j ∈ F, j ≤ v := fun j hj => F.le_max' j hj
  obtain ⟨tv, htv1, htv2, htv⟩ := (hFmem v).mp hvF
  obtain ⟨s, hs1, hs2, hsv⟩ := cycle_fickle_leaves hval hfeas hstep hkk hk'T hB htv1 htv2
  rw [htv] at hsv
  set u := E s with hu
  have huF : u ∈ F := (hFmem u).mpr ⟨s, hs1, hs2, rfl⟩
  -- the two dictionaries: `D tv` where `v` enters, `D s` where `v` leaves and `u` enters
  have hst := hstep tv (by omega)
  have hss := hstep s (by omega)
  rw [htv] at hst
  rw [hsv] at hss
  have hDv := hval tv (by omega)
  have hDs := hval s (by omega)
  have hbfs : ∀ t, k ≤ t → t ≤ k' → (D t).bfs = (D k).bfs :=
    cycle_bfs_const hval hfeas hstep hkk hk'T hB
  have hzeroF : ∀ j ∈ F, (D k).bfs j = 0 := by
    intro j hj
    obtain ⟨t, h1, h2, rfl⟩ := (hFmem j).mp hj
    exact cycle_fickle_zero hval hfeas hstep hkk hk'T hB h1 h2
  -- (5.4): at `D tv`, every other fickle nonbasic variable has reduced cost `≤ 0`
  have hrv : 0 < (D tv).r v := hst.1.2.1
  have hvnotin : v ∉ (D tv).basis := hst.1.1
  have h54 : ∀ j ∉ (D tv).basis, j ∈ F → j ≠ v → (D tv).r j ≤ 0 := by
    intro j hj hjF hjv
    by_contra hpos
    have := hst.1.2.2 j hj (lt_of_not_ge hpos)
    exact hjv (le_antisymm (hle_v j hjF) this)
  -- (5.5): at `D s`, `v` is the only fickle basic variable with a negative entry in `u`'s column
  have hvin' : v ∈ (D s).basis := hss.2.1.1
  have hqv : (D s).q v u < 0 := hss.2.1.2.1
  have hp' : ∀ i ∈ (D s).basis, i ∈ F → (D s).p i = 0 := by
    intro i hi hiF
    rw [← Dict.bfs_of_mem hi, hbfs s hs1 (by omega)]
    exact hzeroF i hiF
  have h55 : ∀ i ∈ (D s).basis, i ∈ F → i ≠ v → 0 ≤ (D s).q i u := by
    intro i hi hiF hiv
    by_contra hneg
    have hneg' : (D s).q i u < 0 := lt_of_not_ge hneg
    have htie := (hss.2.1.2.2 i hi hneg').2
    have hri : (D s).ratio u i = 0 := by rw [Dict.ratio, hp' i hi hiF, neg_zero, zero_div]
    have hrv' : (D s).ratio u v = 0 := by rw [Dict.ratio, hp' v hvin' hvF, neg_zero, zero_div]
    exact hiv (le_antisymm (hle_v i hiF) (htie (hri.trans hrv'.symm)))
  have hru : 0 < (D s).r u := hss.1.2.1
  have hunotin : u ∉ (D s).basis := hss.1.1
  -- the ray from `D s`'s basic solution along `u`
  let x : ℚ → Fin N → ℚ := fun τ j =>
    if j ∈ (D s).basis then (D s).p j + (D s).q j u * τ else if j = u then τ else 0
  have hx0 : ∀ τ, ∀ j ∉ (D s).basis, j ≠ u → x τ j = 0 := by
    intro τ j hj hju
    simp [x, hj, hju]
  have hxu : ∀ τ, x τ u = τ := by intro τ; simp [x, hunotin]
  have hxsol : ∀ τ, A *ᵥ x τ = b := by
    intro τ
    refine (hDs.1 _).mpr fun i hi => ?_
    rw [Dict.row, Dict.sum_single _ _ hunotin (hx0 τ), hxu]
    simp [x, hi]
  -- its objective value grows with `τ` by `D s`'s `z`-row
  have hobj' : ∀ τ, c ⬝ᵥ x τ = (D s).z0 + (D s).r u * τ := by
    intro τ
    rw [hDs.2 _ (hxsol τ), Dict.obj, Dict.sum_single _ _ hunotin (hx0 τ), hxu]
  -- but `D tv`'s `z`-row bounds it by `z0` for `τ ≥ 0`
  have hobj : ∀ τ, 0 ≤ τ → c ⬝ᵥ x τ ≤ (D tv).z0 := by
    intro τ hτ
    rw [hDv.2 _ (hxsol τ), Dict.obj]
    suffices h : ∑ j ∈ (D tv).basisᶜ, (D tv).r j * x τ j ≤ 0 by linarith
    refine Finset.sum_nonpos fun j hj => ?_
    rw [mem_compl] at hj
    by_cases hjF : j ∈ F
    · by_cases hjv : j = v
      · rw [hjv]
        have : x τ v = (D s).q v u * τ := by
          simp [x, hvin', hp' v hvin' hvF]
        rw [this]
        have := mul_nonpos_of_nonpos_of_nonneg hqv.le hτ
        nlinarith
      · have hr := h54 j hj hjF hjv
        have hxj : 0 ≤ x τ j := by
          by_cases hjs : j ∈ (D s).basis
          · have : x τ j = (D s).q j u * τ := by simp [x, hjs, hp' j hjs hjF]
            rw [this]
            exact mul_nonneg (h55 j hjs hjF hjv) hτ
          · by_cases hju : j = u
            · rw [hju, hxu]; exact hτ
            · rw [hx0 τ j hjs hju]
        nlinarith
    · -- a variable that never enters keeps its status: nonbasic at `D s` too, and it is not `u`
      have hjnot : ∀ t, k ≤ t → t < k' → E t ≠ j :=
        fun t h1 h2 h => hjF ((hFmem j).mpr ⟨t, h1, h2, h⟩)
      have hst_ := cycle_status_const hval hfeas hstep hkk hk'T hB hjnot
      have hjs : j ∉ (D s).basis := by
        rw [hst_ s hs1 (by omega), ← hst_ tv htv1 (by omega)]
        exact hj
      have hju : j ≠ u := fun h => hjF (h ▸ huF)
      rw [hx0 τ j hjs hju, mul_zero]
  -- pick `τ` large
  set τ : ℚ := max 0 (((D tv).z0 - (D s).z0 + 1) / (D s).r u) with hτ
  have hτ0 : 0 ≤ τ := le_max_left _ _
  have hτ1 : (D tv).z0 - (D s).z0 + 1 ≤ (D s).r u * τ := by
    rw [mul_comm]
    exact (div_le_iff₀ hru).mp (le_max_right _ _)
  have := hobj τ hτ0
  rw [hobj' τ] at this
  linarith

/-- A Bland run visits pairwise different bases, so it has at most `2 ^ N` dictionaries. -/
theorem bland_run_length (hval : ∀ t ≤ T, (D t).Valid A b c) (hfeas : (D 0).Feasible)
    (hstep : ∀ t < T, Step (D t) (D (t + 1)) (E t) (L t)) : T + 1 ≤ 2 ^ N := by
  classical
  have hinj : Set.InjOn (fun t => (D t).basis) (Finset.range (T + 1) : Set ℕ) := by
    intro t1 h1 t2 h2 heq
    simp only [coe_range, Set.mem_Iio] at h1 h2
    rcases lt_trichotomy t1 t2 with h | h | h
    · exact absurd heq (bland_no_cycle hval hfeas hstep h (by omega))
    · exact h
    · exact absurd heq.symm (bland_no_cycle hval hfeas hstep h (by omega))
  have := Finset.card_le_card_of_injOn (fun t => (D t).basis)
    (t := (Finset.univ : Finset (Finset (Fin N)))) (fun _ _ => mem_univ _) hinj
  simpa [Fintype.card_finset] using this

end Run

/-- **Bland's rule terminates**: there is no infinite run of Bland pivots through valid
dictionaries from a feasible start. -/
theorem bland_terminates {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℚ} {b : Fin m → ℚ} {c : Fin N → ℚ}
    (D : ℕ → Dict N) (hval : ∀ t, (D t).Valid A b c) (hfeas : (D 0).Feasible) :
    ¬ ∀ t, ∃ e l, Step (D t) (D (t + 1)) e l := by
  intro h
  choose E L hEL using h
  have := bland_run_length (T := 2 ^ N) (E := E) (L := L) (fun t _ => hval t) hfeas
    (fun t _ => hEL t)
  omega

end AlgoDesign.LP.Simplex.Bland
