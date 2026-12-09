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

## Main statements

* `SM.exists_isReverseCarlesonMeasure_restrict_compl_lightUnion`: erasing the mass of the light
  dyadic squares (`lightUnion μ ε`, `ε` small) keeps a reverse Carleson inequality.
* `SM.exists_isSamplingSeq_subset`: a measure with `μ(D(z,1)) ≤ C`, concentrated on a set `P`,
  that satisfies a reverse Carleson inequality, yields a sampling sequence contained in `P`
  (discretization on a grid of small side).
* `SM.exists_concentration_of_isSamplingMeasure`: the corrected Theorem, sequence form,
  "only if".
* `SM.sampling_measure_iff`: the corrected Theorem, sequence form.

See `blueprint/M06_Necessity.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-! ## Elementary helpers -/

/-- Absorption of the error term: if `N < ∞`, `K c ≤ 1/2` and `N ≤ K (S + c N)`, then
`N ≤ 2 K S`. -/
private theorem le_two_mul_of_le_mul_add' {N S c K : ℝ≥0∞} (hN : N ≠ ∞) (hc : K * c ≤ 2⁻¹)
    (h : N ≤ K * (S + c * N)) : N ≤ 2 * (K * S) := by
  have hN' : 2⁻¹ * N ≠ ∞ := ENNReal.mul_ne_top (by simp) hN
  have h1 : 2⁻¹ * N + 2⁻¹ * N ≤ K * S + 2⁻¹ * N := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    calc N ≤ K * (S + c * N) := h
      _ = K * S + K * c * N := by ring
      _ ≤ K * S + 2⁻¹ * N := by gcongr
  have h2 : 2⁻¹ * N ≤ K * S := ENNReal.le_of_add_le_add_right hN' h1
  calc N = 2 * (2⁻¹ * N) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (K * S) := by gcongr

/-- A small parameter: for `A ≥ 0` there is `t ∈ (0, 1/4]` with `A t ≤ 1/2`. -/
private theorem exists_small_param {A : ℝ} (hA : 0 ≤ A) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 4 ∧ A * t ≤ 1 / 2 := by
  refine ⟨1 / (4 * (A + 1)), by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- `a x ≤ 1/2` in `ℝ` gives `a · ofReal x ≤ 2⁻¹` in `ℝ≥0∞`. -/
private theorem coe_mul_ofReal_le_inv_two {a : ℝ≥0} {x : ℝ} (h : (a : ℝ) * x ≤ 1 / 2) :
    (a : ℝ≥0∞) * ENNReal.ofReal x ≤ 2⁻¹ := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul a.coe_nonneg]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- A choice of a point of `P` in every square of the grid of side `σ` that meets `P`. -/
private theorem exists_pts (σ : ℝ) (P : Set ℂ) :
    ∃ pts : ℤ → ℤ → ℂ, ∀ j k, (gridSquare σ 0 j k ∩ P).Nonempty →
      pts j k ∈ gridSquare σ 0 j k ∩ P := by
  have h : ∀ j k : ℤ, ∃ q : ℂ, (gridSquare σ 0 j k ∩ P).Nonempty →
      q ∈ gridSquare σ 0 j k ∩ P := by
    intro j k
    by_cases hne : (gridSquare σ 0 j k ∩ P).Nonempty
    · exact ⟨hne.some, fun _ ↦ hne.some_mem⟩
    · exact ⟨0, fun h ↦ absurd h hne⟩
  choose pts hpts using h
  exact ⟨pts, hpts⟩

/-! ## The two inequalities of a sampling measure -/

/-- The upper inequality of a sampling measure: it is a Carleson measure. -/
theorem IsSamplingMeasure.isCarlesonMeasure {φ : ℂ → ℝ} {p : ℝ} {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) : IsCarlesonMeasure φ p μ := by
  obtain ⟨K, -, hK⟩ := hμ
  exact ⟨K, fun f hf ↦ (hK f hf).2⟩

/-- The lower inequality of a sampling measure: it satisfies a reverse Carleson inequality. -/
theorem IsSamplingMeasure.isReverseCarlesonMeasure {φ : ℂ → ℝ} {p : ℝ} {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) : IsReverseCarlesonMeasure φ p μ := by
  obtain ⟨K, hK0, hK⟩ := hμ
  exact ⟨K, fun f hf ↦
    (ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hK0.ne') ENNReal.coe_ne_top).1 (hK f hf).1⟩

/-! ## Erasing the light squares -/

/-- **Erasing the light squares** (`reviews/rv0_counterexample.md`, §3(b) step 1).  If `μ`
satisfies a reverse Carleson inequality, then so does its restriction to the complement of the
union `lightUnion μ ε` of the light dyadic squares, for some `ε > 0` (with twice the constant).
No bound on `μ(D(z,1))` is needed: `μ(lightUnion μ ε ∩ D(z,1)) ≤ 18 ε` for every measure. -/
theorem exists_isReverseCarlesonMeasure_restrict_compl_lightUnion {φ : ℂ → ℝ} {ν : Measure ℂ}
    {m M : ℝ} (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsReverseCarlesonMeasure φ p μ) :
    ∃ ε : ℝ, 0 < ε ∧ IsReverseCarlesonMeasure φ p (μ.restrict (lightUnion μ ε)ᶜ) := by
  obtain ⟨K, hK⟩ := hμ
  obtain ⟨K₃, hK₃⟩ := weightedIntegral_restrict_le_of_inter_ball_le M p hφ.M_pos hp
  obtain ⟨ε, hε, -, hεK⟩ := exists_small_param (A := (K : ℝ) * K₃ * 18) (by positivity)
  refine ⟨ε, hε, 2 * K, fun f hf ↦ ?_⟩
  have hc : (K : ℝ≥0∞) * (K₃ * ENNReal.ofReal (18 * ε)) ≤ 2⁻¹ := by
    rw [← mul_assoc, ← ENNReal.coe_mul]
    exact coe_mul_ofReal_le_inv_two (by push_cast; linarith)
  have hL := hK₃ φ ν m hφ μ (lightUnion μ ε) _ (measure_lightUnion_inter_ball_le μ ε) f hf.1
  have h1 : weightedIntegral φ p volume f ≤
      K * (weightedIntegral φ p (μ.restrict (lightUnion μ ε)ᶜ) f +
        K₃ * ENNReal.ofReal (18 * ε) * weightedIntegral φ p volume f) := by
    refine (hK f hf).trans ?_
    rw [← weightedIntegral_restrict_add_compl φ p μ (measurableSet_lightUnion μ ε) f, add_comm]
    gcongr
  calc weightedIntegral φ p volume f
      ≤ 2 * (K * weightedIntegral φ p (μ.restrict (lightUnion μ ε)ᶜ) f) :=
        le_two_mul_of_le_mul_add' hf.2.ne hc h1
    _ = ((2 * K : ℝ≥0) : ℝ≥0∞) * weightedIntegral φ p (μ.restrict (lightUnion μ ε)ᶜ) f := by
        push_cast
        ring

/-! ## Discretization: a sampling sequence inside the support -/

/-- **A sampling sequence inside the support** (`reviews/rv0_counterexample.md`, §3(b) steps
3–5).  Let `μ(D(z,1)) ≤ C` for all `z`, let `μ` give no mass to the complement of a set `P`, and
let `μ` satisfy a reverse Carleson inequality.  Choosing one point of `P` in each square of side
`σ` that meets `P`, for `σ` small, gives a sampling sequence `Γ₀ ⊆ P`. -/
theorem exists_isSamplingSeq_subset {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ} {C : ℝ≥0}
    (hC : ∀ z : ℂ, μ (ball z 1) ≤ C) {P : Set ℂ} (hP : μ Pᶜ = 0)
    (hrev : IsReverseCarlesonMeasure φ p μ) :
    ∃ Γ₀ ⊆ P, IsSamplingSeq φ p Γ₀ := by
  obtain ⟨K, hK⟩ := hrev
  obtain ⟨K₄, hK₄⟩ := weightedIntegral_discretization M p hφ.M_pos hp
  obtain ⟨σ, hσ, hσ4, hσK⟩ := exists_small_param (A := (K : ℝ) * (K₄ * C) * √2) (by positivity)
  obtain ⟨pts, hpts⟩ := exists_pts σ P
  set I : Set (ℤ × ℤ) := {jk | (gridSquare σ 0 jk.1 jk.2 ∩ P).Nonempty}
  set Γ₀ := gridPoints pts I
  have hpts' : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare σ 0 jk.1 jk.2 := fun jk h ↦ (hpts _ _ h).1
  have hnull : ∀ j k, ¬(gridSquare σ 0 j k ∩ P).Nonempty → μ (gridSquare σ 0 j k) = 0 :=
    fun j k h ↦ measure_mono_null (t := Pᶜ) (fun z hz hzP ↦ h ⟨z, hz, hzP⟩) hP
  have hσ1 : σ ≤ 1 := by linarith
  have hρ : √2 * σ ≤ 1 / 2 := by
    have : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
    nlinarith
  have hd : ∀ j k, μ (gridSquare σ 0 j k) ≠ 0 → ∀ z ∈ gridSquare σ 0 j k,
      dist z (pts j k) ≤ √2 * σ := by
    intro j k h0 z hz
    by_cases hne : (gridSquare σ 0 j k ∩ P).Nonempty
    · exact dist_le_of_mem_gridSquare hz (hpts j k hne).1
    · exact absurd (hnull j k hne) h0
  have hc : (K : ℝ≥0∞) * (K₄ * C * ENNReal.ofReal (√2 * σ)) ≤ 2⁻¹ := by
    have e : (K : ℝ≥0∞) * (K₄ * C * ENNReal.ofReal (√2 * σ)) =
        ((K * (K₄ * C) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (√2 * σ) := by
      push_cast
      ring
    rw [e]
    exact coe_mul_ofReal_le_inv_two (by push_cast; linarith)
  have hrevΓ : IsReverseCarlesonMeasure φ p (countMeasure Γ₀) := by
    refine ⟨2 * (K * C), fun f hf ↦ ?_⟩
    have h1 := (hK₄ φ ν m hφ μ C hC σ 0 hσ (√2 * σ) hρ pts hd f hf.1).1
    have h2 := tsum_gridSquare_mul_le_weightedIntegral_countMeasure hpts'
      (fun jk h ↦ hnull jk.1 jk.2 h)
      (fun jk _ ↦ measure_gridSquare_le_of_ball_le hσ1 hC 0 jk.1 jk.2) φ p f
    have h3 : weightedIntegral φ p volume f ≤
        K * (C * weightedIntegral φ p (countMeasure Γ₀) f +
          K₄ * C * ENNReal.ofReal (√2 * σ) * weightedIntegral φ p volume f) := by
      refine (hK f hf).trans ?_
      gcongr
      exact h1.trans (by gcongr)
    calc weightedIntegral φ p volume f
        ≤ 2 * (K * (C * weightedIntegral φ p (countMeasure Γ₀) f)) :=
          le_two_mul_of_le_mul_add' hf.2.ne hc h3
      _ = ((2 * (K * C) : ℝ≥0) : ℝ≥0∞) * weightedIntegral φ p (countMeasure Γ₀) f := by
          push_cast
          ring
  have hcarΓ : IsCarlesonMeasure φ p (countMeasure Γ₀) :=
    (isCarlesonMeasure_iff hφ hp _).2
      ⟨Real.toNNReal (16 / σ ^ 2), fun w ↦ countMeasure_gridPoints_ball_one_le hσ1 hpts' w⟩
  refine ⟨Γ₀, ?_, hcarΓ.isSamplingMeasure hrevΓ⟩
  rintro _ ⟨jk, hjk, rfl⟩
  exact (hpts _ _ hjk).2

/-! ## The corrected Theorem, sequence form -/

/-- **Corrected Theorem, sequence form, "only if"** (NOTEBOOK N-02). -/
theorem exists_concentration_of_isSamplingMeasure {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) :
    ∃ Γ : Set ℂ, IsSeparated Γ ∧ criticalDensity < lowerDensity ν Γ ∧
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η) := by
  obtain ⟨C, hC⟩ := (isCarlesonMeasure_iff hφ hp μ).1 hμ.isCarlesonMeasure
  obtain ⟨ε, hε, hrev⟩ :=
    exists_isReverseCarlesonMeasure_restrict_compl_lightUnion hφ hp hμ.isReverseCarlesonMeasure
  have hL := measurableSet_lightUnion μ ε
  have hC' : ∀ z : ℂ, μ.restrict (lightUnion μ ε)ᶜ (ball z 1) ≤ C :=
    fun z ↦ (Measure.restrict_apply_le _ _).trans (hC z)
  have hP : μ.restrict (lightUnion μ ε)ᶜ (lightUnion μ ε)ᶜᶜ = 0 := by
    rw [compl_compl, Measure.restrict_apply hL, inter_compl_self, measure_empty]
  obtain ⟨Γ₀, hΓ₀P, hΓ₀⟩ := exists_isSamplingSeq_subset hφ hp hC' hP hrev
  obtain ⟨-, Γ, hΓΓ₀, hsep, hdens⟩ := (theoremA hφ hp Γ₀).1 hΓ₀
  refine ⟨Γ, hsep, hdens, fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := exists_le_measure_ball_of_notMem_lightUnion μ hε hη
  exact ⟨δ, hδ, fun γ hγ ↦ h γ (hΓ₀P (hΓΓ₀ hγ))⟩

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
  refine ⟨fun hμ ↦ ⟨(isCarlesonMeasure_iff hφ hp μ).1 hμ.isCarlesonMeasure,
    exists_concentration_of_isSamplingMeasure hφ hp hμ⟩, ?_⟩
  rintro ⟨⟨C, hC⟩, Γ, hsep, hdens, hconc⟩
  exact isSamplingMeasure_of_concentration hφ hp hC hsep hdens hconc

end SM
