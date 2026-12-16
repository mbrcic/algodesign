/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# What the two bounds decide about a purchase

A minimization problem has a checked plan of cost `U` and a valid floor `L`, so the optimum lies
between them, and the gap is `G = U − L`. A purchase (one more search step, a search inside one
part, a change to the problem, a commitment to one first move) has a net gain in money that the
bounds do not fix but do bracket: the gain lies in `[a, b]` in every world consistent with them.

* Four brackets, one per purchase: `search_gain_mem`, `part_gain_mem`, `change_gain_mem`,
  `commit_gain_mem`.
* Three outcomes for any bracket: `b ≤ 0` makes declining right in every world
  (`decline_right`), `a ≥ 0` makes buying right in every world (`buy_right`). When both ends
  are possible, every choice that reads only the bounds is wrong in some world, and the least
  worst regret it can promise is `min (−a) b` (`choice_regret_ge`, `minimax_choice_le`).
* For one search step both ends are possible (`search_low_world`, `search_high_world`), so a
  single final offer is taken exactly when `G > 2c` (`final_offer_minimax`).

Sources. The minimax choice is Manski's minimax-regret rule restricted to the two singleton
allocations: Manski, *Diversified treatment under ambiguity* (manuscript 2008; International
Economic Review 50, 2009), §2.3, equations (6a)–(6b) with the allocation `δ ∈ {0, 1}`, and the
paragraph after the proof: "Maximum regret would be min[M(a), M(b)]". His `M(a)` is the worst loss
`(−a)₊` of buying here (`buy_regret_le`, attained at `a`), his `M(b)` the best missed gain `b₊` of
declining (`decline_regret_le`, attained at `b`). On a tie both choices are minimax; this rule then
declines. The four brackets are interval arithmetic on the bounds and need no source; the single
final offer applies the rule to the search bracket.
-/

@[expose] public section

namespace AlgoDesign.Approx.Stopping

/-- The positive part `z₊ = max z 0`. -/
def pos (z : ℚ) : ℚ := max z 0

theorem le_pos (z : ℚ) : z ≤ pos z := le_max_left _ _

theorem pos_nonneg (z : ℚ) : 0 ≤ pos z := le_max_right _ _

theorem pos_mono {y z : ℚ} (h : y ≤ z) : pos y ≤ pos z := max_le_max h le_rfl

theorem pos_of_nonpos {z : ℚ} (h : z ≤ 0) : pos z = 0 := max_eq_right h

theorem pos_of_nonneg {z : ℚ} (h : 0 ≤ z) : pos z = z := max_eq_left h

/-! ## The four purchases -/

/-- A world consistent with plan `U` and floor `L` after one search step: the optimum `opt` and
the plan `after` the step leaves you holding, the better of the old plan and what it found. -/
structure SearchWorld (U L : ℚ) where
  opt : ℚ
  after : ℚ
  floor_le : L ≤ opt
  opt_le : opt ≤ after
  after_le : after ≤ U

/-- The net gain of one search step at price `c` against acting on the plan now. -/
def SearchWorld.gain {U L : ℚ} (w : SearchWorld U L) (c : ℚ) : ℚ := U - w.after - c

/-- One search step at price `c` gains at least `−c` and at most `G − c`. -/
theorem search_gain_mem {U L : ℚ} (w : SearchWorld U L) (c : ℚ) :
    -c ≤ w.gain c ∧ w.gain c ≤ (U - L) - c := by
  have := w.floor_le; have := w.opt_le; have := w.after_le
  unfold SearchWorld.gain; constructor <;> linarith

/-- The world where the step finds nothing: the gain is `−c`. -/
def search_low_world {U L : ℚ} (h : L ≤ U) : SearchWorld U L :=
  ⟨L, U, le_rfl, h, le_rfl⟩

theorem search_low_world_gain {U L : ℚ} (h : L ≤ U) (c : ℚ) :
    (search_low_world h).gain c = -c := by
  simp [search_low_world, SearchWorld.gain]

/-- The world where the step finds a plan at the floor: the gain is `G − c`. -/
def search_high_world {U L : ℚ} (h : L ≤ U) : SearchWorld U L :=
  ⟨L, L, le_rfl, le_rfl, h⟩

theorem search_high_world_gain {U L : ℚ} (h : L ≤ U) (c : ℚ) :
    (search_high_world h).gain c = (U - L) - c := by
  simp [search_high_world, SearchWorld.gain]

/-- A world for a search confined to one part with floor `Lp`: the best plan `found` in the part
is at least that part's floor and at least the optimum, which is at least `L`. You keep the
better of `U` and `found`. -/
structure PartWorld (U L Lp : ℚ) where
  opt : ℚ
  found : ℚ
  floor_le : L ≤ opt
  opt_le : opt ≤ found
  part_floor_le : Lp ≤ found

/-- The net gain of searching the part at price `c`. -/
def PartWorld.gain {U L Lp : ℚ} (w : PartWorld U L Lp) (c : ℚ) : ℚ := U - min U w.found - c

/-- A search inside one part gains at least `−c` and at most `(U − max L Lp)₊ − c`. -/
theorem part_gain_mem {U L Lp : ℚ} (w : PartWorld U L Lp) (c : ℚ) :
    -c ≤ w.gain c ∧ w.gain c ≤ pos (U - max L Lp) - c := by
  have h1 := w.floor_le; have h2 := w.opt_le; have h3 := w.part_floor_le
  unfold PartWorld.gain
  constructor
  · have : min U w.found ≤ U := min_le_left _ _
    linarith
  · have hmax : max L Lp ≤ w.found := max_le (by linarith) h3
    rcases le_total U w.found with h | h
    · rw [min_eq_left h]; linarith [pos_nonneg (U - max L Lp)]
    · rw [min_eq_right h]; linarith [le_pos (U - max L Lp)]

/-- Two problems, each solved optimally: problem 0 with optimum in `[L0, U0]` and problem 1 with
optimum in `[L1, U1]`. -/
structure ChangeWorld (L0 U0 L1 U1 : ℚ) where
  opt0 : ℚ
  opt1 : ℚ
  le0 : L0 ≤ opt0
  ge0 : opt0 ≤ U0
  le1 : L1 ≤ opt1
  ge1 : opt1 ≤ U1

/-- The net gain of paying `p` to change problem 0 into problem 1. -/
def ChangeWorld.gain {L0 U0 L1 U1 : ℚ} (w : ChangeWorld L0 U0 L1 U1) (p : ℚ) : ℚ :=
  w.opt0 - w.opt1 - p

/-- A change to the problem at fee `p` gains at least `L0 − U1 − p` and at most
`U0 − L1 − p`: the bounds are read crosswise. -/
theorem change_gain_mem {L0 U0 L1 U1 : ℚ} (w : ChangeWorld L0 U0 L1 U1) (p : ℚ) :
    L0 - U1 - p ≤ w.gain p ∧ w.gain p ≤ U0 - L1 - p := by
  have := w.le0; have := w.ge0; have := w.le1; have := w.ge1
  unfold ChangeWorld.gain; constructor <;> linarith

/-- First move `i` with optimal completion in `[Li, Ui]`, and the best rival first move with
optimal completion in `[Lr, Ur]`. -/
structure CommitWorld (Li Ui Lr Ur : ℚ) where
  opti : ℚ
  optr : ℚ
  lei : Li ≤ opti
  gei : opti ≤ Ui
  ler : Lr ≤ optr
  ger : optr ≤ Ur

/-- The net gain of committing to `i` now against paying `w` to keep every first move open:
you save `w` and lose `(opti − optr)₊`. -/
def CommitWorld.gain {Li Ui Lr Ur : ℚ} (x : CommitWorld Li Ui Lr Ur) (w : ℚ) : ℚ :=
  w - pos (x.opti - x.optr)

/-- Committing to `i` gains at least `w − (Ui − Lr)₊` and at most `w − (Li − Ur)₊`. -/
theorem commit_gain_mem {Li Ui Lr Ur : ℚ} (x : CommitWorld Li Ui Lr Ur) (w : ℚ) :
    w - pos (Ui - Lr) ≤ x.gain w ∧ x.gain w ≤ w - pos (Li - Ur) := by
  have := x.lei; have := x.gei; have := x.ler; have := x.ger
  unfold CommitWorld.gain
  constructor
  · linarith [pos_mono (show x.opti - x.optr ≤ Ui - Lr by linarith)]
  · linarith [pos_mono (show Li - Ur ≤ x.opti - x.optr by linarith)]

/-! ## Three outcomes for any bracket -/

/-- Regret of a choice once the gain `g` is known: buying regrets a loss, declining regrets a
missed gain. -/
def regret (buy : Bool) (g : ℚ) : ℚ := if buy then pos (-g) else pos g

/-- If the bracket's top `b` is at most zero, declining has no regret in any world. -/
theorem decline_right {a b g : ℚ} (hg : a ≤ g ∧ g ≤ b) (hb : b ≤ 0) : regret false g = 0 := by
  simp [regret, pos_of_nonpos (show g ≤ 0 by linarith)]

/-- If the bracket's bottom `a` is at least zero, buying has no regret in any world. -/
theorem buy_right {a b g : ℚ} (hg : a ≤ g ∧ g ≤ b) (ha : 0 ≤ a) : regret true g = 0 := by
  simp [regret, pos_of_nonpos (show -g ≤ 0 by linarith)]

/-- Manski (6a) with `δ = 1`: buying regrets at most `(−a)₊` over the bracket, his `M(a)`, and
regrets exactly that in the world at `a`. -/
theorem buy_regret_le {a b g : ℚ} (hg : a ≤ g ∧ g ≤ b) : regret true g ≤ pos (-a) :=
  pos_mono (by linarith)

/-- Manski (6b) with `δ = 0`: declining regrets at most `b₊` over the bracket, his `M(b)`, and
regrets exactly that in the world at `b`. -/
theorem decline_regret_le {a b g : ℚ} (hg : a ≤ g ∧ g ≤ b) : regret false g ≤ pos b :=
  pos_mono hg.2

/-- The singleton allocation with the smaller maximum regret: buy when the worst loss `−a` is
smaller than the best missed gain `b` (Manski, after the proof of (5)). -/
def minimaxChoice (a b : ℚ) : Bool := decide (-a < b)

/-- The minimax choice never regrets more than `min (−a)₊ b₊` in any world of the bracket. -/
theorem minimax_choice_le {a b g : ℚ} (hg : a ≤ g ∧ g ≤ b) :
    regret (minimaxChoice a b) g ≤ min (pos (-a)) (pos b) := by
  unfold minimaxChoice
  by_cases h : -a < b
  · simp only [h, decide_true]
    have h1 := buy_regret_le hg
    exact le_min h1 (h1.trans (pos_mono h.le))
  · simp only [h, decide_false]
    have h1 := decline_regret_le hg
    exact le_min (h1.trans (pos_mono (by linarith))) h1

/-- When both ends of the bracket happen in some world, every choice that reads only the bracket
regrets at least `min (−a)₊ b₊` in one of those two worlds. -/
theorem choice_regret_ge (buy : Bool) (a b : ℚ) :
    min (pos (-a)) (pos b) ≤ max (regret buy a) (regret buy b) := by
  cases buy
  · exact (min_le_right _ _).trans (le_max_right _ _)
  · exact (min_le_left _ _).trans (le_max_left _ _)

/-- A single final offer of one search step at price `c`: every choice that reads only `U`, `L`
and `c` regrets at least `min c₊ (G − c)₊` in some consistent world, and buying exactly when
`G > 2c` never regrets more. -/
theorem final_offer_minimax {U L : ℚ} (h : L ≤ U) (c : ℚ) :
    (∀ buy : Bool, ∃ w : SearchWorld U L,
        min (pos c) (pos ((U - L) - c)) ≤ regret buy (w.gain c)) ∧
    (∀ w : SearchWorld U L,
        regret (decide (2 * c < U - L)) (w.gain c) ≤ min (pos c) (pos ((U - L) - c))) := by
  constructor
  · intro buy
    have hc := choice_regret_ge buy (-c) ((U - L) - c)
    rw [neg_neg] at hc
    rcases le_total (regret buy (-c)) (regret buy ((U - L) - c)) with hle | hle
    · exact ⟨search_high_world h, by
        rw [search_high_world_gain]; exact hc.trans (max_le hle le_rfl)⟩
    · exact ⟨search_low_world h, by
        rw [search_low_world_gain]; exact hc.trans (max_le le_rfl hle)⟩
  · intro w
    have hm := minimax_choice_le (search_gain_mem w c)
    have hd : minimaxChoice (-c) ((U - L) - c) = decide (2 * c < U - L) := by
      unfold minimaxChoice
      congr 1
      exact propext ⟨fun h => by linarith, fun h => by linarith⟩
    rw [hd, neg_neg] at hm
    exact hm

end AlgoDesign.Approx.Stopping
