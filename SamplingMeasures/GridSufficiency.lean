/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.GridNecessity
import SamplingMeasures.Profile
import SamplingMeasures.Sufficiency

/-!
# M09 — The corrected Theorem, grid form

If `μ(D(z,1))` is bounded and the density condition (1) holds for *every* translate of the grid
of side `r`, then `μ` is a sampling measure.  With M08 this is the Theorem of p. 561 with "for
every grid of side `r`" in place of "a grid".

See `blueprint/M09_GridSufficiency.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-- If the density condition (1) holds for every translate of the grid of side `r` (the integer
`N` and the threshold `δ` may depend on the translate), then `μ` is a sampling measure. -/
theorem isSamplingMeasure_of_forall_densityCondition {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ} {C : ℝ≥0}
    (hC : ∀ z : ℂ, μ (ball z 1) ≤ C) {r : ℝ} (hr : 0 < r)
    (h : ∀ z₀ : ℂ, ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ DensityCondition ν μ r z₀ N δ) :
    IsSamplingMeasure φ p μ := by
  sorry

/-- **Corrected Theorem, grid form** (NOTEBOOK N-02): the Theorem of p. 561 with "for every grid
of side `r`" in place of "a grid".  A measure `μ` is a sampling measure for `𝓕^p_φ` if and only
if `μ(D(z, 1)) ≤ C` for all `z` and there is `r > 0` such that for every grid of squares of side
`r` there are an integer `N` and a `δ > 0` with `inf_S n(S) / ∫_S Δφ > 1 / (2π)`. -/
theorem sampling_measure_iff_grid {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℂ) :
    IsSamplingMeasure φ p μ ↔
      (∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ z₀ : ℂ, ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ DensityCondition ν μ r z₀ N δ := by
  sorry

end SM
