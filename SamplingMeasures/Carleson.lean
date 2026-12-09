/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.LocalEstimates

/-!
# M03 — Carleson measures of `𝓕^p_φ` (p. 563)

* One more basic fact on `weightedIntegral` (splitting along an arbitrary set); the others are in
  `SamplingMeasures/Bridge.lean`.
* The Fubini bound `∫ (∫_{D(z,1)} G dm) dμ(z) ≤ sup_w μ(D(w,1)) ∫ G dm`
  (`lintegral_setLIntegral_ball_le`).
* Sufficiency: `∫ |f|^p e^{-pφ} dμ ≤ K sup_z μ(D(z,1)) ‖f‖^p` with `K = K(M, p)`
  (`weightedIntegral_le_of_ball_le`), and its form for restrictions `μ|_A`
  (`weightedIntegral_restrict_le_of_inter_ball_le`).
* Necessity: peak functions are `≥ 1/2` on a disc of fixed radius (`exists_peak_ge_half`), hence a
  Carleson measure with constant `K₀` has `μ(D(z,1)) ≤ K K₀` (`measure_ball_le_of_carleson`).
* `isCarlesonMeasure_iff`: `μ` is a Carleson measure iff `sup_z μ(D(z,1)) < ∞`.

See `blueprint/M03_Carleson.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-! ## Basic facts on `weightedIntegral`

The other elementary facts (measurability of the integrand, monotonicity in the measure,
restrictions, sums of measures) are in `SamplingMeasures/Bridge.lean`. -/

/-- Splitting `∫ |f|^p e^{-pφ} dμ` along an arbitrary set: only an inequality. -/
theorem weightedIntegral_le_restrict_add_compl (φ : ℂ → ℝ) (p : ℝ) (μ : Measure ℂ) (A : Set ℂ)
    (f : ℂ → ℂ) :
    weightedIntegral φ p μ f ≤
      weightedIntegral φ p (μ.restrict A) f + weightedIntegral φ p (μ.restrict Aᶜ) f := by
  have h := lintegral_union_le (μ := μ)
    (fun z ↦ ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z))) A Aᶜ
  rwa [union_compl_self, Measure.restrict_univ] at h

/-! ## The Fubini bound -/

/-- Fubini: `∫ (∫_{D(z,1)} G dm) dμ(z) ≤ sup_w μ(D(w,1)) ∫ G dm`.  (The inner integral is with
respect to the Lebesgue measure and the outer one with respect to `μ`; the parentheses are
needed, since `∫⁻ z, ∫⁻ w in ball z 1, G w ∂μ` would attach `∂μ` to the inner integral.) -/
theorem lintegral_setLIntegral_ball_le {μ : Measure ℂ} {C : ℝ≥0∞} (hC : ∀ z : ℂ, μ (ball z 1) ≤ C)
    {G : ℂ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, (∫⁻ w in ball z 1, G w) ∂μ ≤ C * ∫⁻ w, G w := by
  rcases eq_or_ne C ∞ with rfl | hCtop
  · rcases eq_or_ne (∫⁻ w, G w) 0 with h0 | h0
    · have h : ∀ z : ℂ, ∫⁻ w in ball z 1, G w = 0 := fun z ↦
        le_antisymm ((setLIntegral_le_lintegral _ _).trans h0.le) zero_le
      simp [h]
    · rw [ENNReal.top_mul h0]
      exact le_top
  · have : IsLocallyFiniteMeasure μ :=
      ⟨fun z ↦ ⟨ball z 1, ball_mem_nhds z one_pos, (hC z).trans_lt hCtop.lt_top⟩⟩
    have hSmeas : MeasurableSet {q : ℂ × ℂ | dist q.2 q.1 < 1} :=
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
    have hkernel : Measurable (Function.uncurry fun z w : ℂ ↦ (ball z 1).indicator G w) := by
      have h : (Function.uncurry fun z w : ℂ ↦ (ball z 1).indicator G w) =
          {q : ℂ × ℂ | dist q.2 q.1 < 1}.indicator fun q ↦ G q.2 := by
        ext ⟨z, w⟩
        simp [Set.indicator, mem_ball]
      rw [h]
      exact (hG.comp measurable_snd).indicator hSmeas
    calc ∫⁻ z, (∫⁻ w in ball z 1, G w) ∂μ
        = ∫⁻ z, (∫⁻ w, (ball z 1).indicator G w) ∂μ :=
          lintegral_congr fun z ↦ (lintegral_indicator measurableSet_ball G).symm
      _ = ∫⁻ w, (∫⁻ z, (ball z 1).indicator G w ∂μ) :=
          lintegral_lintegral_swap hkernel.aemeasurable
      _ = ∫⁻ w, G w * μ (ball w 1) := by
          refine lintegral_congr fun w ↦ ?_
          have h : (fun z ↦ (ball z 1).indicator G w) = (ball w 1).indicator fun _ ↦ G w := by
            ext z
            simp [Set.indicator, mem_ball, dist_comm z w]
          rw [h, lintegral_indicator measurableSet_ball, setLIntegral_const]
      _ ≤ ∫⁻ w, G w * C := lintegral_mono fun w ↦ by
          gcongr
          exact hC w
      _ = C * ∫⁻ w, G w := by rw [lintegral_mul_const _ hG, mul_comm]

/-! ## Sufficiency -/

/-- Carleson inequality with constant `≲ sup_z μ(D(z,1))` (p. 563): the constant is `K C` with
`K` depending only on `M` and `p`, so it tends to `0` with `C`. -/
theorem weightedIntegral_le_of_ball_le (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ (μ : Measure ℂ) (C : ℝ≥0∞), (∀ z : ℂ, μ (ball z 1) ≤ C) →
        ∀ f : ℂ → ℂ, Differentiable ℂ f →
          weightedIntegral φ p μ f ≤ K * C * weightedIntegral φ p volume f := by
  obtain ⟨K, hK⟩ := lemma_pointwise M p hM hp
  refine ⟨K, fun φ ν m hφ μ C hC f hf ↦ ?_⟩
  have hG := measurable_ofReal_norm_rpow_mul_exp hφ.subharmonic.continuous
    (zero_le_one.trans hp) hf.continuous
  calc weightedIntegral φ p μ f
      ≤ ∫⁻ z, K * (∫⁻ w in ball z 1, ENNReal.ofReal (‖f w‖ ^ p * Real.exp (-p * φ w))) ∂μ :=
        lintegral_mono fun z ↦ hK φ ν m hφ f hf z
    _ = K * ∫⁻ z, (∫⁻ w in ball z 1, ENNReal.ofReal (‖f w‖ ^ p * Real.exp (-p * φ w))) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ K * (C * ∫⁻ w, ENNReal.ofReal (‖f w‖ ^ p * Real.exp (-p * φ w))) := by
        gcongr
        exact lintegral_setLIntegral_ball_le hC hG
    _ = K * C * weightedIntegral φ p volume f := by
        rw [mul_assoc]
        rfl

/-- Carleson inequality for a restriction `μ|_A`: if `μ(A ∩ D(z,1)) ≤ ε` for all `z`, then
`∫_A |f|^p e^{-pφ} dμ ≤ K ε ‖f‖^p`, with `K` depending only on `M` and `p`.  The set `A` is
arbitrary (not necessarily measurable). -/
theorem weightedIntegral_restrict_le_of_inter_ball_le (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ (μ : Measure ℂ) (A : Set ℂ) (ε : ℝ≥0∞), (∀ z : ℂ, μ (A ∩ ball z 1) ≤ ε) →
        ∀ f : ℂ → ℂ, Differentiable ℂ f →
          weightedIntegral φ p (μ.restrict A) f ≤ K * ε * weightedIntegral φ p volume f := by
  obtain ⟨K, hK⟩ := weightedIntegral_le_of_ball_le M p hM hp
  refine ⟨K, fun φ ν m hφ μ A ε hε f hf ↦ hK φ ν m hφ (μ.restrict A) ε (fun z ↦ ?_) f hf⟩
  rw [Measure.restrict_apply measurableSet_ball, inter_comm]
  exact hε z

/-! ## Necessity -/

/-- A unit disc is covered by a fixed finite number of translated discs of radius `ρ`. -/
theorem exists_finset_ball_subset_biUnion {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T : Finset ℂ, ∀ z : ℂ, ball z 1 ⊆ ⋃ c ∈ T, ball (z + c) ρ := by
  obtain ⟨t, -, htfin, ht⟩ := (isCompact_closedBall (0 : ℂ) 1).finite_cover_balls hρ
  refine ⟨htfin.toFinset, fun z w hw ↦ ?_⟩
  have hw' : w - z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact (mem_ball.1 hw).le
  obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.1 (ht hw')
  refine mem_iUnion₂.2 ⟨c, htfin.mem_toFinset.2 hc, ?_⟩
  rw [mem_ball, dist_eq_norm] at hwc ⊢
  rwa [show w - (z + c) = w - z - c by ring]

/-- Peak functions are bounded below near the peak: there are `ρ > 0` and `K` such that for every
`z` some `f ∈ 𝓕^p_φ` with `‖f‖^p ≤ K` has `|f|^p e^{-pφ} ≥ 1/2` on `D(z, ρ)`. -/
theorem exists_peak_ge_half {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ∃ K : ℝ≥0, ∀ z : ℂ, ∃ f : ℂ → ℂ, MemFock φ p f ∧
      (∀ w ∈ ball z ρ, 1 / 2 ≤ ‖f w‖ ^ p * Real.exp (-p * φ w)) ∧
        weightedIntegral φ p volume f ≤ K := by
  obtain ⟨K₁, hK₁⟩ := exists_peak hφ hp
  obtain ⟨KL, hKL⟩ := lemma_lipschitz M p hφ.M_pos hp
  have hx : (0 : ℝ) ≤ KL * K₁ := by positivity
  have hpos : (0 : ℝ) < 2 * (KL * K₁ + 1) := by positivity
  have hρ2 : 1 / (2 * ((KL : ℝ) * K₁ + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by linarith)
  have hsmall : (KL : ℝ) * (1 / (2 * (KL * K₁ + 1))) * K₁ ≤ 1 / 2 := by
    have h : (KL : ℝ) * (1 / (2 * (KL * K₁ + 1))) * K₁ = KL * K₁ / (2 * (KL * K₁ + 1)) := by
      ring
    rw [h, div_le_iff₀ hpos]
    linarith
  refine ⟨1 / (2 * (KL * K₁ + 1)), one_div_pos.2 hpos, hρ2, K₁, fun z ↦ ?_⟩
  obtain ⟨f, hf, hfz, hnorm⟩ := hK₁ z
  refine ⟨f, hf, fun w hw ↦ ?_, hnorm⟩
  have hzw : dist z w ≤ 1 / (2 * ((KL : ℝ) * K₁ + 1)) := by
    rw [dist_comm]
    exact (mem_ball.1 hw).le
  have h1 := hKL φ ν m hφ f hf.1 z w (hzw.trans hρ2)
  have h2 : weightedIntegral φ p (volume.restrict (ball z 1)) f ≤ K₁ :=
    (weightedIntegral_restrict_le φ p volume (ball z 1) f).trans hnorm
  have h3 : ENNReal.ofReal
      |‖f z‖ ^ p * Real.exp (-p * φ z) - ‖f w‖ ^ p * Real.exp (-p * φ w)| ≤
      ENNReal.ofReal (KL * (1 / (2 * (KL * K₁ + 1))) * K₁) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    gcongr
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  rw [hfz] at h4
  have h5 := (abs_le.1 (h4.trans hsmall)).2
  linarith

/-- **Necessity, quantitative form** (p. 563): if `∫ |f|^p e^{-pφ} dμ ≤ K₀ ‖f‖^p` for all
`f ∈ 𝓕^p_φ`, then `μ(D(z,1)) ≤ K K₀` for all `z`, where `K` depends only on `φ` and `p`. -/
theorem measure_ball_le_of_carleson {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (μ : Measure ℂ) (K₀ : ℝ≥0∞),
      (∀ f : ℂ → ℂ, MemFock φ p f →
        weightedIntegral φ p μ f ≤ K₀ * weightedIntegral φ p volume f) →
      ∀ z : ℂ, μ (ball z 1) ≤ K * K₀ := by
  obtain ⟨ρ, hρ, -, K₁, hpeak⟩ := exists_peak_ge_half hφ hp
  obtain ⟨T, hT⟩ := exists_finset_ball_subset_biUnion hρ
  refine ⟨T.card * (2 * K₁), fun μ K₀ hμ z ↦ ?_⟩
  have hsmall : ∀ c : ℂ, μ (ball c ρ) ≤ 2 * K₁ * K₀ := by
    intro c
    obtain ⟨f, hf, hge, hnorm⟩ := hpeak c
    have h1 : ENNReal.ofReal (1 / 2) * μ (ball c ρ) ≤ K₀ * K₁ := by
      calc ENNReal.ofReal (1 / 2) * μ (ball c ρ)
          = ∫⁻ _ in ball c ρ, ENNReal.ofReal (1 / 2) ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ w in ball c ρ, ENNReal.ofReal (‖f w‖ ^ p * Real.exp (-p * φ w)) ∂μ :=
            setLIntegral_mono' measurableSet_ball fun w hw ↦ ENNReal.ofReal_le_ofReal (hge w hw)
        _ ≤ weightedIntegral φ p μ f := setLIntegral_le_lintegral _ _
        _ ≤ K₀ * weightedIntegral φ p volume f := hμ f hf
        _ ≤ K₀ * K₁ := by gcongr
    have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [h2] at h1
    calc μ (ball c ρ) = 2 * (2⁻¹ * μ (ball c ρ)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * (K₀ * K₁) := by gcongr
      _ = 2 * K₁ * K₀ := by ring
  calc μ (ball z 1) ≤ μ (⋃ c ∈ T, ball (z + c) ρ) := measure_mono (hT z)
    _ ≤ ∑ c ∈ T, μ (ball (z + c) ρ) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ T, 2 * K₁ * K₀ := Finset.sum_le_sum fun c _ ↦ hsmall _
    _ = ((T.card * (2 * K₁) : ℝ≥0) : ℝ≥0∞) * K₀ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring

/-- Carleson measures of `𝓕^p_φ` (p. 563): `μ` is a Carleson measure if and only if
`sup_z μ(D(z,1)) < ∞`. -/
theorem isCarlesonMeasure_iff {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℂ) :
    IsCarlesonMeasure φ p μ ↔ ∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C := by
  constructor
  · rintro ⟨K₀, hK₀⟩
    obtain ⟨K, hK⟩ := measure_ball_le_of_carleson hφ hp
    exact ⟨K * K₀, fun z ↦ by
      rw [ENNReal.coe_mul]
      exact hK μ K₀ hK₀ z⟩
  · rintro ⟨C, hC⟩
    obtain ⟨K, hK⟩ := weightedIntegral_le_of_ball_le M p hφ.M_pos hp
    exact ⟨K * C, fun f hf ↦ by
      rw [ENNReal.coe_mul]
      exact hK φ ν m hφ μ C hC f hf.1⟩

end SM
