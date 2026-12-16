/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.Stopping.Bracket
public import AlgoDesign.Approx.Stopping.TestValue
public import AlgoDesign.Approx.Stopping.Prepay
public import AlgoDesign.Approx.Stopping.Timing
public import AlgoDesign.Approx.Stopping.LastSaving
public import AlgoDesign.Approx.Stopping.Quarter
public import AlgoDesign.Approx.Stopping.Randomized
public import AlgoDesign.Approx.Stopping.SkiRental
public import AlgoDesign.Approx.Stopping.Forecast
public import AlgoDesign.Approx.Stopping.ForecastGeneral

/-! When to compute and when to act, from a plan and a floor. What the bounds decide about one
purchase in `Stopping/Bracket.lean`; what settling a choice is worth in `Stopping/TestValue.lean`;
the prepayment rule in `Stopping/Prepay.lean`; why no deterministic rule can time the departure in
`Stopping/Timing.lean`; the last-saving rule in `Stopping/LastSaving.lean`; a booking made in
advance in `Stopping/Quarter.lean`; the randomized clock in `Stopping/Randomized.lean`; ski
rental, deterministic and randomized, with the matching lower bounds, in
`Stopping/SkiRental.lean`; the forecast rule, optimal in a finite-horizon monotone problem, in
`Stopping/Forecast.lean`; the same results on a general measure space, with Mathlib's
conditional expectations and stopping times, in `Stopping/ForecastGeneral.lean`.

These results are in Lean only: no Python or Rust runs them. Five of the files back sentences of
the Approximation chapter's section "Stopping and the value of computation":

* `Stopping/Bracket.lean`: with bounds alone, rule out a computation that costs more than the
  gap (`decline_right`); one that costs less is left open by the bounds (`choice_regret_ge`).
* `Stopping/Timing.lean`: with only the gap, you still have to decide whether to risk the next
  iteration, since no deterministic rule that reads the bounds can time the departure
  (`timing_lower`).
* `Stopping/LastSaving.lean`: can you say of another minute, as of a permit, that its saving only
  shrinks? If so, stopping before the first step that does not pay is optimal
  (`myopic_optimal`); if not, as for a solver that finds nothing for twenty minutes and much in
  the twenty-first, stopping after a step that saved too little can lose much
  (`lastSaving_needs_shrinking`).
* `Stopping/Forecast.lean`: with records of similar runs, one-stage look-ahead is optimal over a
  finite horizon where the expected gain of another iteration, once at most its cost, never
  exceeds it later (`oneStep_optimal`, `forecast_optimal`, `total_cost_optimal`).
* `Stopping/Prepay.lean`: with no records, stop before the next iteration once the charges reach
  the gap; the charges paid plus the gap left are then at most twice the least such sum
  (`prepay_two_approx`), and charges 0, 1, 1 with gaps 2, 1, 0 meet the factor
  (`prepayTightRun_tight`).

The other five go beyond the chapter: `Stopping/TestValue.lean`, `Stopping/Quarter.lean`,
`Stopping/Randomized.lean`, `Stopping/SkiRental.lean` and `Stopping/ForecastGeneral.lean`. -/
