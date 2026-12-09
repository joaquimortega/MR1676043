/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.Discretization

/-!
# M08 — Necessity of the density condition (1)

The "only if" part of the Theorem of p. 561, following pp. 564–565 of the paper: if `μ` is a
sampling measure then, for every grid of small side, the density condition (1) holds.

See `blueprint/M08_GridNecessity.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-- **Theorem (p. 561), "only if"**: if `μ` is a sampling measure then the density condition (1)
holds for every grid of small side `r`, with a threshold `δ` that does not depend on the
position of the grid. -/
theorem densityCondition_of_isSamplingMeasure {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ z₀ : ℂ,
      ∃ N : ℕ, 0 < N ∧ DensityCondition ν μ r z₀ N δ := by
  sorry

end SM
