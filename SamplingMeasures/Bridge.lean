/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.Defs
import BeurlingDensity.Main

/-!
# M01 — Bridge to the formalization of [OS98]

Translation between the conventions of *Sampling measures* (standard Laplacian, critical density
`1/(2π)`, `p`-th powers of norms, real exponent) and those of the vendored library
`BeurlingDensity` (namespace `BD`), and the results quoted from [OS98] in the form used here:
Theorem A, uniform peak functions, and the stability of sampling sums.

See `blueprint/M01_Bridge.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-- A weight of this paper is a weight of [OS98] after dividing the Laplacian measure by `4`. -/
theorem IsBoundedLapWeight.toBD {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) :
    BD.IsBoundedLapWeight φ ((4 : ℝ≥0∞)⁻¹ • ν) (m / 4) (M / 4) := by
  sorry

/-- Membership in `𝓕^p_φ` agrees with that of [OS98]. -/
theorem memFock_iff_bd {φ : ℂ → ℝ} {p : ℝ} (hp : 1 ≤ p) (f : ℂ → ℂ) :
    MemFock φ p f ↔ BD.MemFock φ (ENNReal.ofReal p) f := by
  sorry

/-- Sampling sequences agree with those of [OS98]. -/
theorem isSamplingSeq_iff_bd {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (Γ : Set ℂ) :
    IsSamplingSeq φ p Γ ↔ BD.IsSampling φ (ENNReal.ofReal p) Γ := by
  sorry

/-- **Theorem A** (p. 561; Theorem 1 of [OS98]).  A sequence `Γ` is a sampling sequence for
`𝓕^p_φ` (`1 ≤ p < ∞`) if and only if it is a finite union of uniformly separated sequences and
contains a uniformly separated subsequence `Γ'` with
`liminf_{r → ∞} inf_z #(D(z, r) ∩ Γ') / ∫_{D(z, r)} Δφ > 1 / (2π)`. -/
theorem theoremA {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (Γ : Set ℂ) :
    IsSamplingSeq φ p Γ ↔
      IsFiniteUnionSeparated Γ ∧
        ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity ν Γ' := by
  sorry

/-- `∫ |f|^p e^{-pφ} d(∑_{γ ∈ Γ} δ_γ) = ∑_{γ ∈ Γ} |f(γ)|^p e^{-pφ(γ)}`. -/
theorem weightedIntegral_countMeasure (φ : ℂ → ℝ) (p : ℝ) (Γ : Set ℂ) (f : ℂ → ℂ) :
    weightedIntegral φ p (countMeasure Γ) f =
      ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ p * Real.exp (-p * φ γ)) := by
  sorry

/-- Uniform peak functions (p. 563: "any single point is an interpolating sequence by itself"):
there is `K` such that for every `z` some `f ∈ 𝓕^p_φ` has `|f(z)|^p e^{-pφ(z)} = 1` and
`‖f‖^p_{φ,p} ≤ K`. -/
theorem exists_peak {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ z : ℂ, ∃ f : ℂ → ℂ, MemFock φ p f ∧
      ‖f z‖ ^ p * Real.exp (-p * φ z) = 1 ∧ weightedIntegral φ p volume f ≤ K := by
  sorry

/-- Stability of sampling sums under perturbation of the points (equation (3.4) of [OS98]): for a
`σ`-separated `Γ`, moving each point by at most `η ≤ 1/2` changes `∑_Γ |f|^p e^{-pφ}` by at most
`C η ‖f‖^p_{φ,p}`. -/
theorem oscillation_sum {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {Γ : Set ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → σ ≤ dist a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 ≤ η → η ≤ 1 / 2 → ∀ q : Γ → ℂ, (∀ γ : Γ, dist (q γ) γ ≤ η) →
      ∀ f : ℂ → ℂ, MemFock φ p f →
        ∑' γ : Γ, ENNReal.ofReal |‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ)) -
            ‖f γ‖ ^ p * Real.exp (-p * φ γ)| ≤
          ENNReal.ofReal (C * η) * weightedIntegral φ p volume f := by
  sorry

end SM
