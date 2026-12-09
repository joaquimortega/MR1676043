/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.Grid

/-!
# M05 — Points where a measure has mass at all scales

The union `lightUnion μ ε` of the dyadic squares of side `2^{-k}` whose `μ`-mass is `< ε 8^{-k}`
carries little mass in every unit disc, and at every point outside it `μ` has mass at all
scales, uniformly.

See `blueprint/M05_Profile.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-- The union of the *light* dyadic squares: the squares of side `2^{-k}`, `k ≥ 0`, of the grids
with a vertex at `0`, whose `μ`-mass is `< ε 8^{-k}`. -/
def lightUnion (μ : Measure ℂ) (ε : ℝ) : Set ℂ :=
  ⋃ (k : ℕ) (j : ℤ) (l : ℤ)
    (_ : μ (gridSquare ((1 / 2 : ℝ) ^ k) 0 j l) < ENNReal.ofReal (ε * (1 / 8 : ℝ) ^ k)),
    gridSquare ((1 / 2 : ℝ) ^ k) 0 j l

/-- The union of the light dyadic squares is measurable. -/
theorem measurableSet_lightUnion (μ : Measure ℂ) (ε : ℝ) : MeasurableSet (lightUnion μ ε) := by
  sorry

/-- The light squares carry little mass: `μ(L ∩ D(w,1)) ≤ 18 ε` (at most `9 · 4^k` squares of
level `k` meet a unit disc). -/
theorem measure_lightUnion_inter_ball_le (μ : Measure ℂ) (ε : ℝ) (w : ℂ) :
    μ (lightUnion μ ε ∩ ball w 1) ≤ ENNReal.ofReal (18 * ε) := by
  sorry

/-- Outside the light squares `μ` has mass at every scale, uniformly. -/
theorem exists_le_measure_ball_of_notMem_lightUnion (μ : Measure ℂ) {ε : ℝ} (hε : 0 < ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, z ∉ lightUnion μ ε → ENNReal.ofReal δ ≤ μ (ball z η) := by
  sorry

end SM
