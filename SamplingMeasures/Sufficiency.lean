/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.Carleson

/-!
# M05 — The corrected Theorem, sequence form: sufficiency

If `μ(D(z,1))` is bounded and `μ` has mass at every scale, uniformly, around the points of a
uniformly separated sequence of lower density `> 1/(2π)`, then `μ` is a sampling measure.

## Main statements

* `SM.IsCarlesonMeasure.isSamplingMeasure`: a Carleson measure that satisfies a reverse Carleson
  inequality is a sampling measure; conversely (`SM.IsSamplingMeasure.isCarlesonMeasure`,
  `SM.IsSamplingMeasure.isReverseCarlesonMeasure`).
* `SM.pairwise_disjoint_ball_of_separated`: discs of radius `≤ σ/2` centred at the points of a
  `σ`-separated set are pairwise disjoint.
* `SM.mul_tsum_le_weightedIntegral`: `δ ∑_Γ F(q_γ) ≤ ∫ F dμ` when the discs `D(γ, η)` are pairwise
  disjoint, have mass `≥ δ`, and `F(q_γ) ≤ F` on `D(γ, η)`.
* `SM.isReverseCarlesonMeasure_of_concentration`: the lower sampling inequality (it does not use
  the bound on `μ(D(z,1))`).
* `SM.isSamplingMeasure_of_concentration`: the corrected Theorem, sequence form, "if".

See `blueprint/M05_Sufficiency.md`.
-/

open MeasureTheory Metric Set Filter Function
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-! ## Carleson and reverse Carleson inequalities -/

/-- A Carleson measure that satisfies a reverse Carleson inequality is a sampling measure. -/
theorem IsCarlesonMeasure.isSamplingMeasure {φ : ℂ → ℝ} {p : ℝ} {μ : Measure ℂ}
    (h : IsCarlesonMeasure φ p μ) (h' : IsReverseCarlesonMeasure φ p μ) :
    IsSamplingMeasure φ p μ := by
  obtain ⟨K₁, h₁⟩ := h
  obtain ⟨K₂, h₂⟩ := h'
  have hK : ((K₁ + K₂ + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  refine ⟨K₁ + K₂ + 1, by positivity, fun f hf ↦ ⟨?_, (h₁ f hf).trans ?_⟩⟩
  · rw [ENNReal.inv_mul_le_iff hK ENNReal.coe_ne_top]
    refine (h₂ f hf).trans ?_
    gcongr
    exact le_add_self.trans le_self_add
  · gcongr
    exact le_self_add.trans le_self_add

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

/-! ## Discs centred at a separated sequence -/

/-- Discs of radius `η ≤ σ / 2` centred at the points of a `σ`-separated set are pairwise
disjoint. -/
theorem pairwise_disjoint_ball_of_separated {Γ : Set ℂ} {σ η : ℝ}
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → σ ≤ dist a b) (hη : 2 * η ≤ σ) :
    Pairwise (Disjoint on fun γ : Γ ↦ ball (γ : ℂ) η) := by
  intro a b hab
  refine ball_disjoint_ball ?_
  have h := hsep a a.property b b.property (Subtype.coe_injective.ne hab)
  linarith

/-- If the discs `D(γ, η)`, `γ ∈ Γ`, are pairwise disjoint and have `μ`-mass at least `δ`, and
`|f|^p e^{-pφ}` is at least its value at `q γ` on `D(γ, η)`, then
`δ ∑_{γ ∈ Γ} |f(q γ)|^p e^{-pφ(q γ)} ≤ ∫ |f|^p e^{-pφ} dμ`. -/
theorem mul_tsum_le_weightedIntegral {Γ : Set ℂ} (hΓ : Γ.Countable) {η : ℝ}
    (hdisj : Pairwise (Disjoint on fun γ : Γ ↦ ball (γ : ℂ) η)) {μ : Measure ℂ} {δ : ℝ≥0∞}
    (hδ : ∀ γ ∈ Γ, δ ≤ μ (ball γ η)) (φ : ℂ → ℝ) (p : ℝ) (f : ℂ → ℂ) {q : Γ → ℂ}
    (hq : ∀ γ : Γ, ∀ z ∈ ball (γ : ℂ) η,
      ‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ)) ≤ ‖f z‖ ^ p * Real.exp (-p * φ z)) :
    δ * ∑' γ : Γ, ENNReal.ofReal (‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ))) ≤
      weightedIntegral φ p μ f := by
  have : Countable Γ := hΓ.to_subtype
  calc δ * ∑' γ : Γ, ENNReal.ofReal (‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ)))
      = ∑' γ : Γ, δ * ENNReal.ofReal (‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ))) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' γ : Γ, ∫⁻ z in ball (γ : ℂ) η, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ∂μ :=
        tsum_le_tsum fun γ ↦ ?_
    _ = ∫⁻ z in ⋃ γ : Γ, ball (γ : ℂ) η, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ∂μ :=
        (lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj _).symm
    _ ≤ weightedIntegral φ p μ f := setLIntegral_le_lintegral _ _
  calc δ * ENNReal.ofReal (‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ)))
      ≤ ENNReal.ofReal (‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ))) * μ (ball (γ : ℂ) η) := by
        rw [mul_comm]
        gcongr
        exact hδ γ γ.property
    _ = ∫⁻ _ in ball (γ : ℂ) η, ENNReal.ofReal (‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ))) ∂μ :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in ball (γ : ℂ) η, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ∂μ :=
        setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal (hq γ z hz)

/-- Minimisers of `|f|^p e^{-pφ}` on the closed discs `D̄(γ, η)`, `γ ∈ Γ`. -/
private theorem exists_minimiser {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ} (hp : 0 ≤ p)
    {f : ℂ → ℂ} (hf : Continuous f) (Γ : Set ℂ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ q : Γ → ℂ, (∀ γ : Γ, dist (q γ) γ ≤ η) ∧ ∀ γ : Γ, ∀ z ∈ closedBall (γ : ℂ) η,
      ‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ)) ≤ ‖f z‖ ^ p * Real.exp (-p * φ z) := by
  have h : ∀ γ : Γ, ∃ w ∈ closedBall (γ : ℂ) η,
      IsMinOn (fun z ↦ ‖f z‖ ^ p * Real.exp (-p * φ z)) (closedBall (γ : ℂ) η) w := fun γ ↦
    (isCompact_closedBall _ _).exists_isMinOn (nonempty_closedBall.2 hη)
      (continuous_norm_rpow_mul_exp hφ hp hf).continuousOn
  choose q hq hmin using h
  exact ⟨q, fun γ ↦ mem_closedBall.1 (hq γ), fun γ z hz ↦ isMinOn_iff.1 (hmin γ) z hz⟩

/-! ## The lower inequality -/

/-- The choice of the radius `η₁`: small with respect to the separation `σ`, the sampling
constant `K` and the oscillation constant `C₀`. -/
private theorem exists_radius {σ C₀ : ℝ} (hσ : 0 < σ) (hC₀ : 0 < C₀) (K : ℝ≥0) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 2 * η ≤ σ ∧ (K : ℝ) * (C₀ * η) ≤ 1 / 2 := by
  have hpos : (0 : ℝ) < 2 * (K * C₀ + 1) := by positivity
  refine ⟨min (1 / 2) (min (σ / 2) (1 / (2 * (K * C₀ + 1)))), by positivity, min_le_left _ _,
    ?_, ?_⟩
  · have h : min (1 / 2) (min (σ / 2) (1 / (2 * (K * C₀ + 1)))) ≤ σ / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  · have h : min (1 / 2) (min (σ / 2) (1 / (2 * (K * C₀ + 1)))) ≤ 1 / (2 * (K * C₀ + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc (K : ℝ) * (C₀ * min (1 / 2) (min (σ / 2) (1 / (2 * (K * C₀ + 1)))))
        ≤ K * (C₀ * (1 / (2 * (K * C₀ + 1)))) := by gcongr
      _ = K * C₀ / (2 * (K * C₀ + 1)) := by ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hpos]
          linarith

/-- `∑ F(γ) ≤ ∑ F(q γ) + ∑ |F(q γ) - F(γ)|`. -/
private theorem tsum_le_tsum_perturbed_add (φ : ℂ → ℝ) (p : ℝ) (f : ℂ → ℂ) {Γ : Set ℂ}
    (q : Γ → ℂ) :
    ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ p * Real.exp (-p * φ γ)) ≤
      ∑' γ : Γ, ENNReal.ofReal (‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ))) +
        ∑' γ : Γ, ENNReal.ofReal |‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ)) -
          ‖f γ‖ ^ p * Real.exp (-p * φ γ)| := by
  rw [← tsum_add]
  refine tsum_le_tsum fun γ ↦ le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  linarith [neg_abs_le (‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ)) - ‖f γ‖ ^ p * Real.exp (-p * φ γ))]

/-- **The lower sampling inequality** (NOTEBOOK N-02): if `μ` has mass at every scale, uniformly,
around the points of a uniformly separated sequence of lower density `> 1/(2π)`, then
`‖f‖^p_{φ,p} ≤ K ∫ |f|^p e^{-pφ} dμ` for all `f ∈ 𝓕^p_φ`.  No bound on `μ(D(z,1))` is needed. -/
theorem isReverseCarlesonMeasure_of_concentration {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ} {Γ : Set ℂ}
    (hsep : IsSeparated Γ) (hdens : criticalDensity < lowerDensity ν Γ)
    (hconc : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η)) :
    IsReverseCarlesonMeasure φ p μ := by
  have hΓ := BOC.IsSeparated.countable hsep
  obtain ⟨K, hK, hsamp⟩ : IsSamplingSeq φ p Γ := (theoremA hφ hp Γ).2
    ⟨⟨1, fun _ ↦ Γ, fun _ ↦ hsep, (iUnion_const Γ).symm⟩, Γ, Subset.rfl, hsep, hdens⟩
  obtain ⟨σ, hσ, hσsep⟩ := hsep
  obtain ⟨C₀, hC₀, hosc⟩ := oscillation_sum hφ hp hσ hσsep
  obtain ⟨η, hη, hη2, hησ, hηK⟩ := exists_radius hσ hC₀ K
  obtain ⟨δ, hδ, hmass⟩ := hconc η hη
  have hδ' : 0 < Real.toNNReal δ := Real.toNNReal_pos.2 hδ
  have hKη : (K : ℝ≥0∞) * ENNReal.ofReal (C₀ * η) ≤ 2⁻¹ := coe_mul_ofReal_le_inv hηK
  refine ⟨2 * K * (Real.toNNReal δ)⁻¹, fun f hf ↦ ?_⟩
  obtain ⟨q, hqd, hqmin⟩ := exists_minimiser hφ.subharmonic.continuous (zero_le_one.trans hp)
    hf.1.continuous Γ hη.le
  have h1 : weightedIntegral φ p volume f ≤
      K * ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ p * Real.exp (-p * φ γ)) := by
    rw [← weightedIntegral_countMeasure,
      ← ENNReal.inv_mul_le_iff (by simpa using hK.ne') ENNReal.coe_ne_top]
    exact (hsamp f hf).1
  have h2 : weightedIntegral φ p volume f ≤
      2 * (K * ∑' γ : Γ, ENNReal.ofReal (‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ)))) := by
    refine le_two_mul_of_le_add_mul hf.2.ne hKη (h1.trans ?_)
    calc (K : ℝ≥0∞) * ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ p * Real.exp (-p * φ γ))
        ≤ K * (∑' γ : Γ, ENNReal.ofReal (‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ))) +
            ENNReal.ofReal (C₀ * η) * weightedIntegral φ p volume f) := by
          gcongr
          exact (tsum_le_tsum_perturbed_add φ p f q).trans
            (add_le_add_right (hosc η hη.le hη2 q hqd f hf) _)
      _ = _ := by ring
  have h3 : ∑' γ : Γ, ENNReal.ofReal (‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ))) ≤
      (ENNReal.ofReal δ)⁻¹ * weightedIntegral φ p μ f :=
    (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top).1
      (mul_tsum_le_weightedIntegral hΓ (pairwise_disjoint_ball_of_separated hσsep hησ) hmass φ p f
        fun γ z hz ↦ hqmin γ z (ball_subset_closedBall hz))
  calc weightedIntegral φ p volume f
      ≤ 2 * (K * ((ENNReal.ofReal δ)⁻¹ * weightedIntegral φ p μ f)) := by
        refine h2.trans ?_
        gcongr
    _ = ((2 * K * (Real.toNNReal δ)⁻¹ : ℝ≥0) : ℝ≥0∞) * weightedIntegral φ p μ f := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_inv hδ'.ne', ENNReal.coe_ofNat,
          ENNReal.ofReal]
        ring

/-! ## The corrected Theorem, sequence form, "if" -/

/-- **Corrected Theorem, sequence form, "if"** (NOTEBOOK N-02). -/
theorem isSamplingMeasure_of_concentration {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ} {C : ℝ≥0}
    (hC : ∀ z : ℂ, μ (ball z 1) ≤ C) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hdens : criticalDensity < lowerDensity ν Γ)
    (hconc : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η)) :
    IsSamplingMeasure φ p μ :=
  ((isCarlesonMeasure_iff hφ hp μ).2 ⟨C, hC⟩).isSamplingMeasure
    (isReverseCarlesonMeasure_of_concentration hφ hp hsep hdens hconc)

end SM
