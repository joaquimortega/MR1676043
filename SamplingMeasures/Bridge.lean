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

## Main statements

* `SM.IsBoundedLapWeight.toBD`: a weight `(φ, ν)` of this paper is the weight `(φ, ν / 4)` of
  [OS98].
* `SM.weightedIntegral_eq_eLpNorm_rpow`, `SM.weightedIntegral_volume_eq_fockNorm_rpow`,
  `SM.tsum_eq_seqNorm_rpow`: the integrals and sums of this paper are the `p`-th powers of the
  norms of [OS98].
* `SM.theoremA`: Theorem A (p. 561), from `BD.theorem1`.
* `SM.exists_peak`, `SM.oscillation_sum`: the two further tools quoted from [OS98].
* elementary properties of `SM.weightedIntegral` (monotonicity, additivity in the measure,
  measurability of the integrand), of `SM.countMeasure` (`SM.countMeasure_apply`) and of
  `SM.lowerDensity`.
* facts used throughout M05–M10: the mass of discs and of sets of finite or positive area for a
  bounded-Laplacian weight (`SM.IsBoundedLapWeight.measure_ne_top`, `…measure_ne_zero`,
  `…ofReal_mul_le_measure_ball`), and the absorption of small error terms in `ℝ≥0∞`
  (`SM.le_two_mul_of_le_add_mul`, `SM.coe_mul_ofReal_le_inv`).

See `blueprint/M01_Bridge.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-! ## The integrand `|f|^p e^{-pφ}` -/

/-- `|a|^p e^{-px} = (|a| e^{-x})^p`. -/
theorem norm_rpow_mul_exp_eq (p : ℝ) (a : ℂ) (x : ℝ) :
    ‖a‖ ^ p * Real.exp (-p * x) = (‖a‖ * Real.exp (-x)) ^ p := by
  rw [Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
  ring_nf

/-- The integrand of this paper is the `p`-th power of the integrand of [OS98]. -/
theorem ofReal_norm_rpow_mul_exp {p : ℝ} (hp : 0 ≤ p) (a : ℂ) (x : ℝ) :
    ENNReal.ofReal (‖a‖ ^ p * Real.exp (-p * x)) = ‖a * (Real.exp (-x) : ℂ)‖ₑ ^ p := by
  rw [norm_rpow_mul_exp_eq, ← ofReal_norm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp]

/-- `|f|^p e^{-pφ}` is continuous when `φ` and `f` are. -/
theorem continuous_norm_rpow_mul_exp {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ} (hp : 0 ≤ p)
    {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous fun z ↦ ‖f z‖ ^ p * Real.exp (-p * φ z) :=
  (hf.norm.rpow_const fun _ ↦ Or.inr hp).mul (continuous_const.mul hφ).rexp

/-- The `ℝ≥0∞`-valued integrand of `weightedIntegral` is continuous when `φ` and `f` are. -/
theorem continuous_ofReal_norm_rpow_mul_exp {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ}
    (hp : 0 ≤ p) {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous fun z ↦ ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) :=
  ENNReal.continuous_ofReal.comp (continuous_norm_rpow_mul_exp hφ hp hf)

/-- The `ℝ≥0∞`-valued integrand of `weightedIntegral` is measurable when `φ` and `f` are
continuous. -/
theorem measurable_ofReal_norm_rpow_mul_exp {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ}
    (hp : 0 ≤ p) {f : ℂ → ℂ} (hf : Continuous f) :
    Measurable fun z ↦ ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) :=
  (continuous_ofReal_norm_rpow_mul_exp hφ hp hf).measurable

/-! ## Elementary properties of `weightedIntegral` -/

/-- `weightedIntegral` is monotone in the measure. -/
theorem weightedIntegral_mono_measure {μ μ' : Measure ℂ} (h : μ ≤ μ') (φ : ℂ → ℝ) (p : ℝ)
    (f : ℂ → ℂ) : weightedIntegral φ p μ f ≤ weightedIntegral φ p μ' f :=
  lintegral_mono' h le_rfl

/-- Restricting the measure decreases `weightedIntegral`. -/
theorem weightedIntegral_restrict_le (φ : ℂ → ℝ) (p : ℝ) (μ : Measure ℂ) (s : Set ℂ)
    (f : ℂ → ℂ) : weightedIntegral φ p (μ.restrict s) f ≤ weightedIntegral φ p μ f :=
  weightedIntegral_mono_measure Measure.restrict_le_self φ p f

/-- `weightedIntegral` is monotone in the set of integration. -/
theorem weightedIntegral_restrict_mono {s t : Set ℂ} (h : s ⊆ t) (φ : ℂ → ℝ) (p : ℝ)
    (μ : Measure ℂ) (f : ℂ → ℂ) :
    weightedIntegral φ p (μ.restrict s) f ≤ weightedIntegral φ p (μ.restrict t) f :=
  weightedIntegral_mono_measure (Measure.restrict_mono h le_rfl) φ p f

/-- `weightedIntegral` is antitone in the weight. -/
theorem weightedIntegral_anti_weight {φ ψ : ℂ → ℝ} (h : ∀ z, φ z ≤ ψ z) {p : ℝ} (hp : 0 ≤ p)
    (μ : Measure ℂ) (f : ℂ → ℂ) : weightedIntegral ψ p μ f ≤ weightedIntegral φ p μ f := by
  refine lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (h z) (neg_nonpos.2 hp))) (by positivity)

/-- `weightedIntegral` is additive in the measure. -/
theorem weightedIntegral_add_measure (φ : ℂ → ℝ) (p : ℝ) (μ μ' : Measure ℂ) (f : ℂ → ℂ) :
    weightedIntegral φ p (μ + μ') f = weightedIntegral φ p μ f + weightedIntegral φ p μ' f :=
  lintegral_add_measure _ μ μ'

/-- `weightedIntegral` is homogeneous in the measure. -/
theorem weightedIntegral_smul_measure (φ : ℂ → ℝ) (p : ℝ) (c : ℝ≥0∞) (μ : Measure ℂ)
    (f : ℂ → ℂ) : weightedIntegral φ p (c • μ) f = c * weightedIntegral φ p μ f :=
  lintegral_smul_measure c _

/-- `weightedIntegral` of a sum of measures. -/
theorem weightedIntegral_sum_measure {ι : Type*} (φ : ℂ → ℝ) (p : ℝ) (μ : ι → Measure ℂ)
    (f : ℂ → ℂ) :
    weightedIntegral φ p (Measure.sum μ) f = ∑' i, weightedIntegral φ p (μ i) f :=
  lintegral_sum_measure _ μ

/-- Splitting `weightedIntegral` over a measurable set and its complement. -/
theorem weightedIntegral_restrict_add_compl (φ : ℂ → ℝ) (p : ℝ) (μ : Measure ℂ) {s : Set ℂ}
    (hs : MeasurableSet s) (f : ℂ → ℂ) :
    weightedIntegral φ p (μ.restrict s) f + weightedIntegral φ p (μ.restrict sᶜ) f =
      weightedIntegral φ p μ f :=
  lintegral_add_compl _ hs

/-- `weightedIntegral` with respect to a Dirac mass. -/
theorem weightedIntegral_dirac (φ : ℂ → ℝ) (p : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    weightedIntegral φ p (Measure.dirac a) f =
      ENNReal.ofReal (‖f a‖ ^ p * Real.exp (-p * φ a)) :=
  lintegral_dirac a _

/-- `∫ |f|^p e^{-pφ} d(∑_{γ ∈ Γ} δ_γ) = ∑_{γ ∈ Γ} |f(γ)|^p e^{-pφ(γ)}`. -/
theorem weightedIntegral_countMeasure (φ : ℂ → ℝ) (p : ℝ) (Γ : Set ℂ) (f : ℂ → ℂ) :
    weightedIntegral φ p (countMeasure Γ) f =
      ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ p * Real.exp (-p * φ γ)) := by
  rw [countMeasure, weightedIntegral_sum_measure]
  exact tsum_congr fun γ ↦ weightedIntegral_dirac φ p γ f

/-- The mass given by `∑_{γ ∈ Γ} δ_γ` to a measurable set `A` is the number of points of `Γ` in
`A`. -/
theorem countMeasure_apply (Γ : Set ℂ) {A : Set ℂ} (hA : MeasurableSet A) :
    countMeasure Γ A = (Γ ∩ A).encard := by
  rw [countMeasure, Measure.sum_apply _ hA]
  simp only [Measure.dirac_apply' _ hA]
  rw [tsum_subtype Γ (A.indicator (1 : ℂ → ℝ≥0∞)), Set.indicator_indicator, ← tsum_subtype,
    ← ENNReal.tsum_set_one]
  rfl

/-! ## Norms of [OS98] as `p`-th roots -/

/-- `∫ |f|^p e^{-pφ} dμ` is the `p`-th power of the `L^p(μ)` norm of `f e^{-φ}`. -/
theorem weightedIntegral_eq_eLpNorm_rpow {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ} (hp : 0 < p)
    {f : ℂ → ℂ} (hf : Continuous f) (μ : Measure ℂ) :
    weightedIntegral φ p μ f =
      eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) (ENNReal.ofReal p) μ ^ p := by
  have hmeas : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) μ :=
    (hf.mul (Complex.continuous_ofReal.comp hφ.neg.rexp)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    hmeas, ENNReal.toReal_ofReal hp.le, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one]
  exact lintegral_congr fun z ↦ ofReal_norm_rpow_mul_exp hp.le (f z) (φ z)

/-- `‖f‖^p_{φ,p}` of this paper is the `p`-th power of the norm `BD.fockNorm` of [OS98]. -/
theorem weightedIntegral_volume_eq_fockNorm_rpow {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ}
    (hp : 0 < p) {f : ℂ → ℂ} (hf : Continuous f) :
    weightedIntegral φ p volume f = BD.fockNorm φ (ENNReal.ofReal p) f ^ p := by
  simp only [weightedIntegral_eq_eLpNorm_rpow hφ hp hf, BD.fockNorm, ENNReal.ofReal_ne_top,
    ↓reduceIte]

/-- The norm `BD.fockNorm` of [OS98] is the `p`-th root of `‖f‖^p_{φ,p}`. -/
theorem fockNorm_eq_weightedIntegral_rpow {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ}
    (hp : 0 < p) {f : ℂ → ℂ} (hf : Continuous f) :
    BD.fockNorm φ (ENNReal.ofReal p) f = weightedIntegral φ p volume f ^ p⁻¹ := by
  rw [weightedIntegral_volume_eq_fockNorm_rpow hφ hp hf, ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

/-- `∑_{γ ∈ Γ} |f(γ)|^p e^{-pφ(γ)}` is the `p`-th power of the sequence norm `BD.seqNorm` of
[OS98]. -/
theorem tsum_eq_seqNorm_rpow (φ : ℂ → ℝ) {p : ℝ} (hp : 0 < p) (Γ : Set ℂ) (f : ℂ → ℂ) :
    ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ p * Real.exp (-p * φ γ)) =
      BD.seqNorm φ (ENNReal.ofReal p) Γ f ^ p := by
  simp only [BD.seqNorm, ENNReal.ofReal_ne_top, ↓reduceIte]
  rw [ENNReal.toReal_ofReal hp.le, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one]
  refine tsum_congr fun γ ↦ ?_
  rw [norm_rpow_mul_exp_eq, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]

/-- `∫ |f|^p e^{-pφ} d(∑_{γ ∈ Γ} δ_γ)` is the `p`-th power of the sequence norm of [OS98]. -/
theorem weightedIntegral_countMeasure_eq_seqNorm_rpow (φ : ℂ → ℝ) {p : ℝ} (hp : 0 < p)
    (Γ : Set ℂ) (f : ℂ → ℂ) :
    weightedIntegral φ p (countMeasure Γ) f = BD.seqNorm φ (ENNReal.ofReal p) Γ f ^ p := by
  rw [weightedIntegral_countMeasure, tsum_eq_seqNorm_rpow φ hp]

/-- `a^p ≤ C^p b^p ↔ a ≤ C b` in `ℝ≥0∞`, for `p > 0`. -/
theorem rpow_le_coe_rpow_mul_rpow_iff {p : ℝ} (hp : 0 < p) (C : ℝ≥0) (a b : ℝ≥0∞) :
    a ^ p ≤ ((C ^ p : ℝ≥0) : ℝ≥0∞) * b ^ p ↔ a ≤ C * b := by
  rw [ENNReal.coe_rpow_of_nonneg _ hp.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.rpow_le_rpow_iff hp]

/-! ## Absorption of small error terms in `ℝ≥0∞` -/

/-- Absorption in `ℝ≥0∞`: if `x ≤ a + e x` with `x < ∞` and `e ≤ 1/2`, then `x ≤ 2 a`. -/
theorem le_two_mul_of_le_add_mul {x a e : ℝ≥0∞} (hx : x ≠ ∞) (he : e ≤ 2⁻¹)
    (h : x ≤ a + e * x) : x ≤ 2 * a := by
  have h1 : x ≤ a + x / 2 := by
    refine h.trans (add_le_add le_rfl ?_)
    rw [ENNReal.div_eq_inv_mul]
    gcongr
  have h2 : x / 2 ≤ a := by
    rw [← ENNReal.sub_half hx]
    exact tsub_le_iff_right.2 h1
  calc x = 2 * (x / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * a := by gcongr

/-- `a x ≤ 1/n` in `ℝ` gives `a · ofReal x ≤ n⁻¹` in `ℝ≥0∞` (`n ≥ 2` a numeral): the form in
which the smallness conditions on the parameters are checked before an absorption. -/
theorem coe_mul_ofReal_le_inv {a : ℝ≥0} {x : ℝ} {n : ℕ} [n.AtLeastTwo]
    (h : (a : ℝ) * x ≤ 1 / ofNat(n)) : (a : ℝ≥0∞) * ENNReal.ofReal x ≤ (ofNat(n) : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul a.coe_nonneg]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [one_div, ENNReal.ofReal_inv_of_pos Nat.ofNat_pos, ENNReal.ofReal_ofNat]

/-! ## Weights and Fock spaces -/

/-- The upper bound `M` of a bounded-Laplacian weight is positive. -/
theorem IsBoundedLapWeight.M_pos {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) : 0 < M :=
  hφ.hm.trans_le hφ.hmM

/-- A bounded-Laplacian weight gives finite mass to the measurable sets of finite area. -/
theorem IsBoundedLapWeight.measure_ne_top {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {E : Set ℂ} (hE : MeasurableSet E) (h : volume E ≠ ∞) :
    ν E ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) (hφ.measure_le E hE)

/-- A bounded-Laplacian weight gives positive mass to the measurable sets of positive area. -/
theorem IsBoundedLapWeight.measure_ne_zero {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {E : Set ℂ} (hE : MeasurableSet E) (h : volume E ≠ 0) :
    ν E ≠ 0 :=
  (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hφ.hm).ne' h) (hφ.measure_ge E hE)).ne'

/-- `ν(D(z, R)) ≥ m π R²` for `R ≥ 0`. -/
theorem IsBoundedLapWeight.ofReal_mul_le_measure_ball {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ENNReal.ofReal (m * Real.pi * R ^ 2) ≤ ν (ball z R) := by
  refine le_trans (le_of_eq ?_) (hφ.measure_ge _ measurableSet_ball)
  rw [BOC.volume_ball_complex z hR, ← ENNReal.ofReal_mul hφ.hm.le, mul_assoc]

/-- `ν(D(z, R)) > 0` for `R > 0`. -/
theorem IsBoundedLapWeight.measure_ball_ne_zero {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) (z : ℂ) {R : ℝ} (hR : 0 < R) : ν (ball z R) ≠ 0 :=
  hφ.measure_ne_zero measurableSet_ball (measure_ball_pos volume z hR).ne'

/-- `ν(D(z, R)) < ∞`. -/
theorem IsBoundedLapWeight.measure_ball_ne_top {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) (z : ℂ) (R : ℝ) : ν (ball z R) ≠ ∞ :=
  hφ.measure_ne_top measurableSet_ball measure_ball_lt_top.ne

/-- A weight of this paper is a weight of [OS98] after dividing the Laplacian measure by `4`. -/
theorem IsBoundedLapWeight.toBD {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) :
    BD.IsBoundedLapWeight φ ((4 : ℝ≥0∞)⁻¹ • ν) (m / 4) (M / 4) := by
  have hloc := hφ.subharmonic.locallyFinite
  have h4 : ∀ x : ℝ, ENNReal.ofReal (x / 4) = (4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal x := fun x ↦ by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
  refine ⟨⟨hφ.subharmonic.continuous, ν.isLocallyFiniteMeasure_smul (by simp), ?_⟩,
    div_pos hφ.hm (by norm_num), div_le_div_of_nonneg_right hφ.hmM (by norm_num), ?_, ?_⟩
  · intro χ hχ hχc
    rw [integral_smul_measure, ← hφ.subharmonic.laplacian_eq χ hχ hχc, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [BD.paperLap, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  · intro E hE
    rw [smul_apply, smul_eq_mul, h4, mul_assoc]
    gcongr
    exact hφ.measure_ge E hE
  · intro E hE
    rw [smul_apply, smul_eq_mul, h4, mul_assoc]
    gcongr
    exact hφ.measure_le E hE

/-- Membership in `𝓕^p_φ` agrees with that of [OS98], for a continuous weight. -/
theorem memFock_iff_bd {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ} (hp : 0 < p)
    (f : ℂ → ℂ) : MemFock φ p f ↔ BD.MemFock φ (ENNReal.ofReal p) f := by
  refine and_congr_right fun hf ↦ ?_
  rw [weightedIntegral_volume_eq_fockNorm_rpow hφ hp hf.continuous,
    ENNReal.rpow_lt_top_iff_of_pos hp]

/-! ## Separation and densities -/

/-- Uniform separation is the same notion as in [OS98]. -/
theorem isSeparated_iff_bd (Γ : Set ℂ) : IsSeparated Γ ↔ BD.IsSeparated Γ :=
  Iff.rfl

/-- Finite unions of uniformly separated sequences are the same notion as in [OS98]. -/
theorem isFiniteUnionSeparated_iff_bd (Γ : Set ℂ) :
    IsFiniteUnionSeparated Γ ↔ BD.IsFiniteUnionSeparated Γ :=
  Iff.rfl

/-- The critical density `2/π` of [OS98] is `4` times the critical density `1/(2π)` of this
paper. -/
theorem bd_criticalDensity_eq : BD.criticalDensity = 4 * criticalDensity := by
  rw [BD.criticalDensity, criticalDensity, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  field_simp
  norm_num

/-- The density quotient of [OS98] for the measure `ν / 4` is `4` times the density quotient of
this paper.  It holds for all values of `ν (ball z r)`, including `0` and `∞`, and all `r`. -/
theorem bd_densityQuot_smul (ν : Measure ℂ) (Γ : Set ℂ) (r : ℝ) (z : ℂ) :
    BD.densityQuot ((4 : ℝ≥0∞)⁻¹ • ν) Γ r z =
      4 * (((Γ ∩ ball z r).encard : ℝ≥0∞) / ν (ball z r)) := by
  rw [BD.densityQuot, smul_apply, smul_eq_mul, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), inv_inv, div_eq_mul_inv]
  ring

/-- The lower density of [OS98] for the measure `ν / 4` is `4` times the lower density of this
paper. -/
theorem bd_lowerDensity_smul (ν : Measure ℂ) (Γ : Set ℂ) :
    BD.lowerDensity ((4 : ℝ≥0∞)⁻¹ • ν) Γ = 4 * lowerDensity ν Γ := by
  rw [BD.lowerDensity, lowerDensity, BD.ennreal_mul_liminf (by norm_num) (by norm_num)]
  congr 1
  funext r
  rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
  exact iInf_congr fun z ↦ bd_densityQuot_smul ν Γ r z

/-- The density condition of Theorem A is the density condition of Theorem 1 of [OS98]. -/
theorem criticalDensity_lt_lowerDensity_iff_bd (ν : Measure ℂ) (Γ : Set ℂ) :
    criticalDensity < lowerDensity ν Γ ↔
      BD.criticalDensity < BD.lowerDensity ((4 : ℝ≥0∞)⁻¹ • ν) Γ := by
  rw [bd_criticalDensity_eq, bd_lowerDensity_smul,
    ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)]

/-- The lower density is monotone in the sequence. -/
theorem lowerDensity_mono (ν : Measure ℂ) {Γ Γ' : Set ℂ} (h : Γ ⊆ Γ') :
    lowerDensity ν Γ ≤ lowerDensity ν Γ' := by
  refine liminf_le_liminf (.of_forall fun r ↦ iInf_mono fun z ↦ ?_)
  gcongr

/-! ## Sampling sequences and Theorem A -/

/-- Sampling sequences agree with those of [OS98]. -/
theorem isSamplingSeq_iff_bd {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (Γ : Set ℂ) :
    IsSamplingSeq φ p Γ ↔ BD.IsSampling φ (ENNReal.ofReal p) Γ := by
  have hp0 : 0 < p := by linarith
  have hc := hφ.subharmonic.continuous
  constructor
  · rintro ⟨K, hK, h⟩
    have hKp : (K ^ p⁻¹) ^ p = K := by
      rw [← NNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', NNReal.rpow_one]
    refine ⟨K ^ p⁻¹, NNReal.rpow_pos hK, fun f hf ↦ ?_⟩
    have hf' := (memFock_iff_bd hc hp0 f).2 hf
    obtain ⟨h1, h2⟩ := h f hf'
    rw [weightedIntegral_volume_eq_fockNorm_rpow hc hp0 hf.1.continuous,
      weightedIntegral_countMeasure_eq_seqNorm_rpow φ hp0,
      ENNReal.inv_mul_le_iff (by simpa using hK.ne') (by simp), ← hKp,
      rpow_le_coe_rpow_mul_rpow_iff hp0] at h1
    rw [weightedIntegral_volume_eq_fockNorm_rpow hc hp0 hf.1.continuous,
      weightedIntegral_countMeasure_eq_seqNorm_rpow φ hp0, ← hKp,
      rpow_le_coe_rpow_mul_rpow_iff hp0] at h2
    refine ⟨fun _ ↦ ?_, h1⟩
    rwa [ENNReal.inv_mul_le_iff (by simpa using (NNReal.rpow_pos hK).ne') (by simp)]
  · rintro ⟨C, hC, h⟩
    refine ⟨C ^ p, NNReal.rpow_pos hC, fun f hf ↦ ?_⟩
    obtain ⟨h1, h2⟩ := h f ((memFock_iff_bd hc hp0 f).1 hf)
    have h1' := h1 ENNReal.ofReal_ne_top
    rw [ENNReal.inv_mul_le_iff (by simpa using hC.ne') (by simp)] at h1'
    rw [weightedIntegral_volume_eq_fockNorm_rpow hc hp0 hf.1.continuous,
      weightedIntegral_countMeasure_eq_seqNorm_rpow φ hp0,
      ENNReal.inv_mul_le_iff (by simpa using (NNReal.rpow_pos hC).ne') (by simp),
      rpow_le_coe_rpow_mul_rpow_iff hp0, rpow_le_coe_rpow_mul_rpow_iff hp0]
    exact ⟨h2, h1'⟩

/-- **Theorem A** (p. 561; Theorem 1 of [OS98]).  A sequence `Γ` is a sampling sequence for
`𝓕^p_φ` (`1 ≤ p < ∞`) if and only if it is a finite union of uniformly separated sequences and
contains a uniformly separated subsequence `Γ'` with
`liminf_{r → ∞} inf_z #(D(z, r) ∩ Γ') / ∫_{D(z, r)} Δφ > 1 / (2π)`. -/
theorem theoremA {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (Γ : Set ℂ) :
    IsSamplingSeq φ p Γ ↔
      IsFiniteUnionSeparated Γ ∧
        ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity ν Γ' := by
  rw [isSamplingSeq_iff_bd hφ hp,
    BD.theorem1 hφ.toBD (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top]
  exact and_congr Iff.rfl (exists_congr fun Γ' ↦ and_congr Iff.rfl (and_congr Iff.rfl
    (criticalDensity_lt_lowerDensity_iff_bd ν Γ').symm))

/-! ## Peak functions and stability of sampling sums -/

/-- Uniform peak functions (p. 563: "any single point is an interpolating sequence by itself"):
there is `K` such that for every `z` some `f ∈ 𝓕^p_φ` has `|f(z)|^p e^{-pφ(z)} = 1` and
`‖f‖^p_{φ,p} ≤ K`. -/
theorem exists_peak {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ z : ℂ, ∃ f : ℂ → ℂ, MemFock φ p f ∧
      ‖f z‖ ^ p * Real.exp (-p * φ z) = 1 ∧ weightedIntegral φ p volume f ≤ K := by
  have hp0 : 0 < p := by linarith
  have hc := hφ.subharmonic.continuous
  obtain ⟨C, -, h⟩ := BD.exists_uniform_peak hφ.toBD (ENNReal.one_le_ofReal.2 hp)
  refine ⟨C ^ p, fun z ↦ ?_⟩
  obtain ⟨f, hf, hfz, hfC⟩ := h z
  refine ⟨f, (memFock_iff_bd hc hp0 f).2 hf, ?_, ?_⟩
  · rw [norm_rpow_mul_exp_eq, hfz, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, Real.one_rpow]
  · rw [weightedIntegral_volume_eq_fockNorm_rpow hc hp0 hf.1.continuous,
      ENNReal.coe_rpow_of_nonneg _ hp0.le]
    exact ENNReal.rpow_le_rpow hfC hp0.le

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
  have hp0 : 0 < p := by linarith
  have hc := hφ.subharmonic.continuous
  obtain ⟨C, hC, h⟩ := BD.local_oscillation_sum hφ.toBD hσ hsep
    (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top
  refine ⟨C, hC, fun η hη0 hη1 q hq f hf ↦ ?_⟩
  have := h η hη0 hη1 q hq f ((memFock_iff_bd hc hp0 f).1 hf)
  rwa [ENNReal.toReal_ofReal hp0.le,
    ← weightedIntegral_volume_eq_fockNorm_rpow hc hp0 hf.1.continuous] at this

end SM
