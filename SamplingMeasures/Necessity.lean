/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.Discretization
import SamplingMeasures.Profile
import SamplingMeasures.Sufficiency

/-!
# M06 — The corrected Theorem, sequence form

A sampling measure has mass at every scale, uniformly, around the points of a uniformly separated
sequence of lower density `> 1/(2π)`; together with M05 this is the sequence form of the
corrected Theorem.

See `blueprint/M06_Necessity.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-- **Corrected Theorem, sequence form, "only if"** (NOTEBOOK N-02). -/
theorem exists_concentration_of_isSamplingMeasure {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) :
    ∃ Γ : Set ℂ, IsSeparated Γ ∧ criticalDensity < lowerDensity ν Γ ∧
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η) := by
  sorry

/-- **Corrected Theorem, sequence form** (NOTEBOOK N-02).  A measure `μ` is a sampling measure
for `𝓕^p_φ` if and only if `μ(D(z, 1)) ≤ C` for all `z` and there is a uniformly separated
sequence `Γ` with `liminf_{r → ∞} inf_z #(D(z, r) ∩ Γ) / ∫_{D(z, r)} Δφ > 1 / (2π)` such that
`inf_{γ ∈ Γ} μ(D(γ, η)) > 0` for every `η > 0`. -/
theorem sampling_measure_iff {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℂ) :
    IsSamplingMeasure φ p μ ↔
      (∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C) ∧
        ∃ Γ : Set ℂ, IsSeparated Γ ∧ criticalDensity < lowerDensity ν Γ ∧
          ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η) := by
  sorry

end SM
