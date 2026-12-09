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

* `exists_isSamplingSeq_heavyCentres` (pp. 564–565): for every grid of side `r ≤ r₀` and the
  threshold `δ = r² / (64 K K₃ + 1)`, the centres of the heavy squares (mass `≥ δ`) form a
  sampling sequence (heavy/light splitting and discretization at the centres).
* `exists_densityCondition_of_lowerDensity` (the step left implicit on p. 565): if the centres of
  the heavy squares have lower density `> 1/(2π)`, then (1) holds for some `N`. The disc density
  is transferred to big squares by averaging over the centres of the discs
  (`mul_measure_axisSquare_le_countMeasure`, `exists_forall_mul_measure_axisSquare_le`).
* `densityCondition_of_isSamplingMeasure`: the combination, with Theorem A in between.

See `blueprint/M08_GridNecessity.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-! ## Axis-parallel squares -/

/-- The half-open square `[a, a + A) × [b, b + A)`, of side `A` and lower left corner `a + b i`. -/
def axisSquare (a b A : ℝ) : Set ℂ :=
  {z | a ≤ z.re ∧ z.re < a + A ∧ b ≤ z.im ∧ z.im < b + A}

/-- An axis-parallel square is measurable. -/
theorem measurableSet_axisSquare (a b A : ℝ) : MeasurableSet (axisSquare a b A) :=
  (measurableSet_le measurable_const Complex.measurable_re).inter
    ((measurableSet_lt Complex.measurable_re measurable_const).inter
      ((measurableSet_le measurable_const Complex.measurable_im).inter
        (measurableSet_lt Complex.measurable_im measurable_const)))

/-- The area of `axisSquare a b A` (`0` if `A ≤ 0`). -/
theorem volume_axisSquare (a b A : ℝ) :
    volume (axisSquare a b A) = ENNReal.ofReal A * ENNReal.ofReal A := by
  rw [axisSquare, volume_rect, add_sub_cancel_left, add_sub_cancel_left]

/-- Shrinking a square by `t ≥ 0` on each side gives a subset. -/
theorem axisSquare_shrink_subset (a b A : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    axisSquare (a + t) (b + t) (A - 2 * t) ⊆ axisSquare a b A := by
  rintro z ⟨h1, h2, h3, h4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The disc of radius `R` centred at a point of the square shrunk by `R` lies in the square. -/
theorem ball_subset_axisSquare {a b A R : ℝ} {z : ℂ}
    (hz : z ∈ axisSquare (a + R) (b + R) (A - 2 * R)) : ball z R ⊆ axisSquare a b A := by
  intro w hw
  rw [mem_ball, Complex.dist_eq] at hw
  obtain ⟨hre1, hre2⟩ := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)
  obtain ⟨him1, him2⟩ := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hw)
  obtain ⟨h1, h2, h3, h4⟩ := hz
  simp only [Complex.sub_re, Complex.sub_im] at hre1 hre2 him1 him2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The big squares of the grid are axis-parallel squares of side `N r`. -/
theorem bigSquare_eq_axisSquare (r : ℝ) (z₀ : ℂ) (N : ℕ) (j k : ℤ) :
    bigSquare r z₀ N j k = axisSquare (z₀.re + r * j) (z₀.im + r * k) (N * r) := by
  rw [bigSquare_eq]
  ext z
  simp only [axisSquare, mem_ofPred_eq, Complex.sub_re, Complex.sub_im]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## From discs to squares: averaging over the centres of the discs -/

/-- Tonelli: `∫_E κ(D(z,R)) dm(z) = ∫ |E ∩ D(w,R)| dκ(w)` for every s-finite measure `κ` and
every set `E`. -/
theorem setLIntegral_measure_ball_eq (κ : Measure ℂ) [SFinite κ] (E : Set ℂ) (R : ℝ) :
    ∫⁻ z in E, κ (ball z R) = ∫⁻ w, volume (E ∩ ball w R) ∂κ := by
  have hU : MeasurableSet {q : ℂ × ℂ | dist q.2 q.1 < R} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hkernel :
      Measurable (Function.uncurry fun z w : ℂ ↦ (ball z R).indicator (1 : ℂ → ℝ≥0∞) w) := by
    have h : (Function.uncurry fun z w : ℂ ↦ (ball z R).indicator (1 : ℂ → ℝ≥0∞) w) =
        {q : ℂ × ℂ | dist q.2 q.1 < R}.indicator 1 := by
      ext ⟨z, w⟩
      simp [Set.indicator, mem_ball]
    rw [h]
    exact measurable_one.indicator hU
  calc ∫⁻ z in E, κ (ball z R)
      = ∫⁻ z in E, (∫⁻ w, (ball z R).indicator (1 : ℂ → ℝ≥0∞) w ∂κ) :=
        lintegral_congr fun z ↦ (lintegral_indicator_one measurableSet_ball).symm
    _ = ∫⁻ w, (∫⁻ z in E, (ball z R).indicator (1 : ℂ → ℝ≥0∞) w) ∂κ :=
        lintegral_lintegral_swap hkernel.aemeasurable
    _ = ∫⁻ w, volume (E ∩ ball w R) ∂κ := by
        refine lintegral_congr fun w ↦ ?_
        have h : (fun z ↦ (ball z R).indicator (1 : ℂ → ℝ≥0∞) w) =
            (ball w R).indicator 1 := by
          ext z
          simp [Set.indicator, mem_ball, dist_comm z w]
        rw [h, lintegral_indicator_one measurableSet_ball,
          Measure.restrict_apply measurableSet_ball, inter_comm]

/-- **Averaging over the centres of the discs.** If `c ν(D(z,R)) ≤ #(Γ ∩ D(z,R))` for every disc
of radius `R`, then `c ν(S⁻⁻) ≤ #(Γ ∩ S)` for every square `S`, where `S⁻⁻` is `S` shrunk by
`2R` on each side.  (Integrate the hypothesis over the centres `z ∈ S⁻`, the square shrunk by
`R`, and use Tonelli on both sides.) -/
theorem mul_measure_axisSquare_le_countMeasure {ν : Measure ℂ} [SFinite ν] {Γ : Set ℂ}
    (hΓ : Γ.Countable) {R : ℝ} (hR : 0 < R) {c : ℝ≥0∞}
    (h : ∀ z : ℂ, c * ν (ball z R) ≤ countMeasure Γ (ball z R)) (a b A : ℝ) :
    c * ν (axisSquare (a + 2 * R) (b + 2 * R) (A - 4 * R)) ≤
      countMeasure Γ (axisSquare a b A) := by
  have : Countable Γ := hΓ.to_subtype
  have : SFinite (countMeasure Γ) := by
    unfold countMeasure
    infer_instance
  set S := axisSquare a b A
  set S₁ := axisSquare (a + R) (b + R) (A - 2 * R)
  set S₂ := axisSquare (a + 2 * R) (b + 2 * R) (A - 4 * R) with hS₂def
  have hS₂ : MeasurableSet S₂ := measurableSet_axisSquare _ _ _
  have h₁ : ∀ z ∈ S₁, ball z R ⊆ S := fun z hz ↦ ball_subset_axisSquare hz
  have h₂ : ∀ w ∈ S₂, ball w R ⊆ S₁ := by
    intro w hw
    refine ball_subset_axisSquare ?_
    have e : axisSquare (a + R + R) (b + R + R) (A - 2 * R - 2 * R) = S₂ := by
      rw [hS₂def]
      congr 1 <;> ring
    rwa [e]
  set V := volume (ball (0 : ℂ) R)
  have hV : ∀ w : ℂ, volume (ball w R) = V := fun w ↦ Measure.addHaar_ball_center volume w R
  have hV0 : V ≠ 0 := (measure_ball_pos volume 0 hR).ne'
  have hVtop : V ≠ ∞ := measure_ball_lt_top.ne
  have hν : V * ν S₂ ≤ ∫⁻ z in S₁, ν (ball z R) := by
    rw [setLIntegral_measure_ball_eq ν S₁ R, ← setLIntegral_const]
    refine (setLIntegral_mono' hS₂ fun w hw ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    rw [inter_eq_right.2 (h₂ w hw), hV]
  have hΓS : ∫⁻ z in S₁, countMeasure Γ (ball z R) ≤ V * countMeasure Γ S := by
    rw [setLIntegral_measure_ball_eq _ S₁ R,
      ← lintegral_indicator_const (measurableSet_axisSquare a b A)]
    refine lintegral_mono fun γ ↦ ?_
    by_cases hγ : γ ∈ S
    · rw [indicator_of_mem hγ, ← hV γ]
      exact measure_mono inter_subset_right
    · have he : S₁ ∩ ball γ R = ∅ :=
        eq_empty_of_forall_notMem fun z hz ↦ hγ (h₁ z hz.1 (mem_ball_comm.1 hz.2))
      rw [he, measure_empty]
      exact zero_le
  have key : c * ν S₂ * V ≤ countMeasure Γ S * V := by
    calc c * ν S₂ * V = c * (V * ν S₂) := by ring
      _ ≤ c * ∫⁻ z in S₁, ν (ball z R) := by gcongr
      _ ≤ ∫⁻ z in S₁, c * ν (ball z R) := lintegral_const_mul_le _ _
      _ ≤ ∫⁻ z in S₁, countMeasure Γ (ball z R) := lintegral_mono fun z ↦ h z
      _ ≤ V * countMeasure Γ S := hΓS
      _ = countMeasure Γ S * V := mul_comm _ _
  exact (ENNReal.mul_le_mul_iff_left hV0 hVtop).1 key

/-- **The boundary layer of a big square is negligible.** If `m ≤ ν ≤ M`, `0 ≤ c₁ ≤ c₂` and the
side `A` is large with respect to `R` (`8 c₂ M R ≤ (c₂ - c₁) m A`), then
`c₁ ν(S) ≤ c₂ ν(S⁻⁻)`, where `S⁻⁻` is the square `S` of side `A` shrunk by `2R`. -/
theorem ofReal_mul_measure_axisSquare_le {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {c₁ c₂ R A : ℝ} (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂)
    (hR : 0 ≤ R) (hRA : 4 * R ≤ A) (hA : 8 * c₂ * M * R ≤ (c₂ - c₁) * m * A) (a b : ℝ) :
    ENNReal.ofReal c₁ * ν (axisSquare a b A) ≤
      ENNReal.ofReal c₂ * ν (axisSquare (a + 2 * R) (b + 2 * R) (A - 4 * R)) := by
  set S := axisSquare a b A
  set S' := axisSquare (a + 2 * R) (b + 2 * R) (A - 4 * R)
  have hM0 : 0 ≤ M := hφ.hm.le.trans hφ.hmM
  have hA0 : 0 ≤ A := by linarith
  have hS : MeasurableSet S := measurableSet_axisSquare a b A
  have hS' : MeasurableSet S' := measurableSet_axisSquare _ _ _
  have hsub : S' ⊆ S := by
    have h := axisSquare_shrink_subset a b A (t := 2 * R) (by positivity)
    rwa [show A - 2 * (2 * R) = A - 4 * R by ring] at h
  have hvS : volume S = ENNReal.ofReal A * ENNReal.ofReal A := volume_axisSquare a b A
  have hvS' : volume S' = ENNReal.ofReal (A - 4 * R) * ENNReal.ofReal (A - 4 * R) :=
    volume_axisSquare _ _ _
  have hvSfin : volume S ≠ ∞ := by
    rw [hvS]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hνSfin : ν S ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvSfin) (hφ.measure_le S hS)
  have hνS'fin : ν S' ≠ ∞ := ne_top_of_le_ne_top hνSfin (measure_mono hsub)
  have hνDfin : ν (S \ S') ≠ ∞ := ne_top_of_le_ne_top hνSfin (measure_mono sdiff_subset)
  have hvS'fin : volume S' ≠ ∞ := ne_top_of_le_ne_top hvSfin (measure_mono hsub)
  have hvDfin : volume (S \ S') ≠ ∞ := ne_top_of_le_ne_top hvSfin (measure_mono sdiff_subset)
  have e1 := measure_sdiff_add_inter (μ := ν) S hS'
  have e2 := measure_sdiff_add_inter (μ := volume) S hS'
  rw [inter_eq_right.2 hsub] at e1 e2
  -- the real numbers `x = ν(S)`, `y = ν(S')`, `v = ν(S \ S')`, `u = |S \ S'|`
  have hx : (ν (S \ S')).toReal + (ν S').toReal = (ν S).toReal := by
    rw [← ENNReal.toReal_add hνDfin hνS'fin, e1]
  have hu : (volume (S \ S')).toReal + (A - 4 * R) * (A - 4 * R) = A * A := by
    have h := congrArg ENNReal.toReal e2
    rwa [ENNReal.toReal_add hvDfin hvS'fin, hvS', hvS, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hA0] at h
  have hv : (ν (S \ S')).toReal ≤ M * (volume (S \ S')).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvDfin)
      (hφ.measure_le _ (hS.diff hS'))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at h
  have hxm : m * (A * A) ≤ (ν S).toReal := by
    have h := ENNReal.toReal_mono hνSfin (hφ.measure_ge S hS)
    rwa [ENNReal.toReal_mul, hvS, ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ.hm.le,
      ENNReal.toReal_ofReal hA0] at h
  have hu' : (volume (S \ S')).toReal = 8 * R * A - 16 * R * R := by linarith
  rw [hu'] at hv
  have key : c₁ * (ν S).toReal ≤ c₂ * (ν S').toReal := by
    have h1 := mul_le_mul_of_nonneg_left hA hA0
    have h2 := mul_le_mul_of_nonneg_left hxm (sub_nonneg.2 hc₁₂)
    have h3 := mul_le_mul_of_nonneg_left hv (hc₁.trans hc₁₂)
    have h4 : 0 ≤ c₂ * M * R * R := by have := hc₁.trans hc₁₂; positivity
    nlinarith
  rw [← ENNReal.ofReal_toReal hνSfin, ← ENNReal.ofReal_toReal hνS'fin,
    ← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul (hc₁.trans hc₁₂)]
  exact ENNReal.ofReal_le_ofReal key

/-- Unfolding the lower density: if `c < D⁻(Γ)` there is a radius `R > 0` such that
`c ν(D(z,R)) ≤ #(Γ ∩ D(z,R))` for every `z`. -/
theorem exists_forall_mul_measure_ball_le {ν : Measure ℂ} {Γ : Set ℂ} {c : ℝ≥0∞}
    (hc : c < lowerDensity ν Γ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, c * ν (ball z R) ≤ countMeasure Γ (ball z R) := by
  unfold lowerDensity at hc
  obtain ⟨R, hR, hR0⟩ := ((eventually_lt_of_lt_liminf hc).and (eventually_gt_atTop 0)).exists
  refine ⟨R, hR0, fun z ↦ ?_⟩
  rw [countMeasure_apply _ measurableSet_ball]
  exact ENNReal.mul_le_of_le_div (hR.le.trans (iInf_le _ z))

/-- **From discs to squares.** If a countable `Γ` has lower density `> 1/(2π)`, then there are
`c > 1/(2π)` and `A₀` such that every square `S` of side `A ≥ A₀` satisfies
`c ν(S) ≤ #(Γ ∩ S)`. -/
theorem exists_forall_mul_measure_axisSquare_le {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {Γ : Set ℂ} (hΓ : Γ.Countable)
    (h : criticalDensity < lowerDensity ν Γ) :
    ∃ c : ℝ≥0∞, criticalDensity < c ∧ ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ a b : ℝ,
      c * ν (axisSquare a b A) ≤ countMeasure Γ (axisSquare a b A) := by
  have : IsLocallyFiniteMeasure ν := hφ.subharmonic.locallyFinite
  obtain ⟨c₁, hc₁, hcrit, h1⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨c₂, -, h12, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 h1
  have hc₁₂ : c₁ < c₂ := (ENNReal.ofReal_lt_ofReal_iff'.1 h12).1
  obtain ⟨R, hR, hball⟩ := exists_forall_mul_measure_ball_le h2
  have hpos : 0 < (c₂ - c₁) * m := mul_pos (sub_pos.2 hc₁₂) hφ.hm
  refine ⟨ENNReal.ofReal c₁, hcrit, max (4 * R) (8 * c₂ * M * R / ((c₂ - c₁) * m)),
    fun A hA a b ↦ ?_⟩
  have hRA : 4 * R ≤ A := (le_max_left _ _).trans hA
  have hmargin : 8 * c₂ * M * R ≤ (c₂ - c₁) * m * A := by
    have h := (le_max_right _ _).trans hA
    rw [div_le_iff₀ hpos] at h
    linarith
  calc ENNReal.ofReal c₁ * ν (axisSquare a b A)
      ≤ ENNReal.ofReal c₂ * ν (axisSquare (a + 2 * R) (b + 2 * R) (A - 4 * R)) :=
        ofReal_mul_measure_axisSquare_le hφ hc₁ hc₁₂.le hR.le hRA hmargin a b
    _ ≤ countMeasure Γ (axisSquare a b A) :=
        mul_measure_axisSquare_le_countMeasure hΓ hR hball a b A

/-- Disc density implies the density condition (1) for the heavy squares: if the centres of the
squares of mass `≥ δ` of the grid `(r, z₀)` have lower density `> 1/(2π)`, then (1) holds for some
`N`. -/
theorem exists_densityCondition_of_lowerDensity {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) (μ : Measure ℂ) {r : ℝ} (hr : 0 < r) (z₀ : ℂ) (δ : ℝ)
    (h : criticalDensity < lowerDensity ν
      (gridPoints (gridCenter r z₀) (heavySet μ r z₀ δ))) :
    ∃ N : ℕ, 0 < N ∧ DensityCondition ν μ r z₀ N δ := by
  have hpts : ∀ jk ∈ heavySet μ r z₀ δ, gridCenter r z₀ jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2 :=
    fun jk _ ↦ gridCenter_mem_gridSquare hr z₀ jk.1 jk.2
  have hΓ : (gridPoints (gridCenter r z₀) (heavySet μ r z₀ δ)).Countable :=
    (heavySet μ r z₀ δ).to_countable.image _
  obtain ⟨c, hc, A₀, hA₀⟩ := exists_forall_mul_measure_axisSquare_le hφ hΓ h
  refine ⟨⌈A₀ / r⌉₊ + 1, Nat.succ_pos _, hc.trans_le (le_iInf fun j ↦ le_iInf fun k ↦ ?_)⟩
  set N : ℕ := ⌈A₀ / r⌉₊ + 1
  have hNr : A₀ ≤ N * r := by
    have h1 : A₀ / r ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_succ _))
    rwa [div_le_iff₀ hr] at h1
  have hS := hA₀ (N * r) hNr (z₀.re + r * j) (z₀.im + r * k)
  rw [← bigSquare_eq_axisSquare, countMeasure_apply _ (measurableSet_bigSquare r z₀ N j k),
    encard_gridPoints_inter_bigSquare hpts, ENat.toENNReal_coe] at hS
  have hvol : volume (bigSquare r z₀ N j k) = ENNReal.ofReal ((N * r) ^ 2) :=
    volume_bigSquare hr.le z₀ N j k
  have hne0 : ν (bigSquare r z₀ N j k) ≠ 0 := by
    refine (lt_of_lt_of_le ?_ (hφ.measure_ge _ (measurableSet_bigSquare r z₀ N j k))).ne'
    rw [hvol]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hφ.hm).ne'
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hnetop : ν (bigSquare r z₀ N j k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (hφ.measure_le _ (measurableSet_bigSquare r z₀ N j k))
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)).2 hS

/-! ## The centres of the heavy squares form a sampling sequence -/

/-- Absorption in `ℝ≥0∞`: if `x ≤ a + e x` with `x < ∞` and `e ≤ 1/2`, then `x ≤ 2 a`. -/
private theorem le_two_mul_of_le_add_mul {x a e : ℝ≥0∞} (hx : x ≠ ∞) (he : e ≤ 2⁻¹)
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

/-- The first smallness condition: `X r ≤ 1/4` for `r ≤ 1 / (4 X + 2)` (`X = K K₄ C`). -/
private theorem coe_mul_ofReal_le_quarter (X : ℝ≥0) {r : ℝ} (hr : r ≤ 1 / (4 * X + 2)) :
    (X : ℝ≥0∞) * ENNReal.ofReal r ≤ 4⁻¹ := by
  have hX : (0 : ℝ) ≤ X := X.2
  have h : (X : ℝ) * r ≤ 1 / 4 := by
    calc (X : ℝ) * r ≤ X * (1 / (4 * X + 2)) := mul_le_mul_of_nonneg_left hr hX
      _ ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
  calc (X : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal (X * r) := by
        rw [ENNReal.ofReal_mul hX, ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal h
    _ = 4⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- The second smallness condition: `Y (16 / r²) δ ≤ 1/4` for `δ = r² / (64 Y + 1)`
(`Y = K K₃`). -/
private theorem coe_mul_ofReal_div_le_quarter (Y : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    (Y : ℝ≥0∞) * (ENNReal.ofReal (16 / r ^ 2) * ENNReal.ofReal (r ^ 2 / (64 * Y + 1))) ≤ 4⁻¹ := by
  have hY : (0 : ℝ) ≤ Y := Y.2
  have h : (Y : ℝ) * (16 / r ^ 2 * (r ^ 2 / (64 * Y + 1))) ≤ 1 / 4 := by
    have e : 16 / r ^ 2 * (r ^ 2 / (64 * Y + 1)) = 16 / (64 * (Y : ℝ) + 1) := by
      field_simp
    rw [e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc (Y : ℝ≥0∞) * (ENNReal.ofReal (16 / r ^ 2) * ENNReal.ofReal (r ^ 2 / (64 * Y + 1)))
      = ENNReal.ofReal (Y * (16 / r ^ 2 * (r ^ 2 / (64 * Y + 1)))) := by
        rw [ENNReal.ofReal_mul hY, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal h
    _ = 4⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- **The centres of the heavy squares form a sampling sequence** (pp. 564–565).  Let `μ` be a
sampling measure with constant `K`, and `μ(D(z,1)) ≤ C`.  There is `r₀ > 0` (depending on `K`, `C`,
`M`, `p`) such that for every grid of side `r ≤ r₀` and the threshold `δ = r² / (64 K K₃ + 1)`
(`K₃ = K₃(M, p)`, independent of the position `z₀` of the grid), the centres of the squares of
mass `≥ δ` form a sampling sequence. -/
theorem exists_isSamplingSeq_heavyCentres {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ z₀ : ℂ,
      IsSamplingSeq φ p (gridPoints (gridCenter r z₀) (heavySet μ r z₀ δ)) := by
  obtain ⟨K, hK0, hK⟩ := hμ
  have hM := hφ.M_pos
  obtain ⟨Kc, hKc⟩ := measure_ball_le_of_carleson hφ hp
  obtain ⟨K₃, hK₃⟩ := weightedIntegral_restrict_gridUnion_le M p hM hp
  obtain ⟨K₄, hK₄⟩ := weightedIntegral_discretization M p hM hp
  obtain ⟨K₅, hK₅⟩ := weightedIntegral_le_of_ball_le M p hM hp
  set C : ℝ≥0 := Kc * K with hCdef
  have hC : ∀ z : ℂ, μ (ball z 1) ≤ C := fun z ↦ by
    rw [hCdef, ENNReal.coe_mul]
    exact hKc μ K (fun f hf ↦ (hK f hf).2) z
  refine ⟨1 / (4 * ((K * K₄ * C : ℝ≥0) : ℝ) + 2), by positivity, fun r hr hr₀ ↦ ?_⟩
  have hr_half : r ≤ 1 / 2 :=
    hr₀.trans (one_div_le_one_div_of_le two_pos (le_add_of_nonneg_left (by positivity)))
  have hr1 : r ≤ 1 := by linarith
  refine ⟨r ^ 2 / (64 * ((K * K₃ : ℝ≥0) : ℝ) + 1), by positivity, fun z₀ ↦ ?_⟩
  set δ := r ^ 2 / (64 * ((K * K₃ : ℝ≥0) : ℝ) + 1)
  set H := heavySet μ r z₀ δ
  set Γ := gridPoints (gridCenter r z₀) H
  have hpts : ∀ jk ∈ H, gridCenter r z₀ jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2 :=
    fun jk _ ↦ gridCenter_mem_gridSquare hr z₀ jk.1 jk.2
  have hsqrt : √2 / 2 * r ≤ r := by
    have h2 : √2 < 2 := by
      rw [Real.sqrt_lt' two_pos]
      norm_num
    nlinarith
  have he : (K : ℝ≥0∞) * K₄ * C * ENNReal.ofReal r +
      K * (K₃ * (ENNReal.ofReal (16 / r ^ 2) * ENNReal.ofReal δ)) ≤ 2⁻¹ := by
    have h1 := coe_mul_ofReal_le_quarter (K * K₄ * C) hr₀
    have h2 := coe_mul_ofReal_div_le_quarter (K * K₃) hr
    push_cast at h1 h2
    calc _ ≤ (4 : ℝ≥0∞)⁻¹ + 4⁻¹ := add_le_add h1 (by rwa [← mul_assoc])
      _ = 2⁻¹ := by
        rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  -- the lower inequality for `Γ`
  have hlow : ∀ f : ℂ → ℂ, MemFock φ p f →
      weightedIntegral φ p volume f ≤ 2 * (K * C) * weightedIntegral φ p (countMeasure Γ) f := by
    intro f hf
    set W := weightedIntegral φ p volume f
    have h1 : W ≤ K * weightedIntegral φ p μ f :=
      (ENNReal.inv_mul_le_iff (by simpa using hK0.ne') (by simp)).1 (hK f hf).1
    rw [← weightedIntegral_restrict_gridUnion_add_compl hr φ p μ z₀ H f] at h1
    have h2 := (hK₄ φ ν m hφ (μ.restrict (gridUnion r z₀ H)) C
      (fun z ↦ (Measure.restrict_apply_le _ _).trans (hC z)) r z₀ hr r hr_half (gridCenter r z₀)
      (fun j k _ z hz ↦ (dist_gridCenter_le hz).trans hsqrt) f hf.1).1
    have h3 := tsum_gridSquare_mul_le_weightedIntegral_countMeasure
      (μ := μ.restrict (gridUnion r z₀ H)) hpts
      (fun jk hjk ↦ restrict_gridUnion_gridSquare_of_notMem μ hjk)
      (fun jk hjk ↦ (heavy_weight_bounds hr1 hC z₀ δ hjk).2) φ p f
    have h4 := hK₃ φ ν m hφ μ r z₀ hr1 Hᶜ (ENNReal.ofReal δ) (fun jk hjk ↦ (not_le.1 hjk).le)
      f hf.1
    rw [mul_assoc]
    refine le_two_mul_of_le_add_mul hf.2.ne he ?_
    calc W ≤ K * (weightedIntegral φ p (μ.restrict (gridUnion r z₀ H)) f +
          weightedIntegral φ p (μ.restrict (gridUnion r z₀ Hᶜ)) f) := h1
      _ ≤ K * ((C * weightedIntegral φ p (countMeasure Γ) f + K₄ * C * ENNReal.ofReal r * W) +
          K₃ * (ENNReal.ofReal (16 / r ^ 2) * ENNReal.ofReal δ) * W) := by
        gcongr
        exact h2.trans (add_le_add_left h3 _)
      _ = K * C * weightedIntegral φ p (countMeasure Γ) f + (K * K₄ * C * ENNReal.ofReal r +
          K * (K₃ * (ENNReal.ofReal (16 / r ^ 2) * ENNReal.ofReal δ))) * W := by ring
  -- the upper inequality for `Γ`
  have hup : ∀ f : ℂ → ℂ, MemFock φ p f → weightedIntegral φ p (countMeasure Γ) f ≤
      K₅ * ENNReal.ofReal (16 / r ^ 2) * weightedIntegral φ p volume f := fun f hf ↦
    hK₅ φ ν m hφ _ _ (countMeasure_gridPoints_ball_one_le hr1 hpts) f hf.1
  -- the sampling constant of `Γ`
  set K' : ℝ≥0 := 2 * (K * C) + K₅ * (16 / r ^ 2).toNNReal + 1
  have hK' : 0 < K' := by positivity
  have hK'1 : 2 * ((K : ℝ≥0∞) * C) ≤ K' := by
    have h : 2 * (K * C) ≤ K' := le_add_right (le_add_right le_rfl)
    exact_mod_cast h
  have hK'2 : (K₅ : ℝ≥0∞) * ENNReal.ofReal (16 / r ^ 2) ≤ K' := by
    have h : K₅ * (16 / r ^ 2).toNNReal ≤ K' := le_add_right (le_add_left le_rfl)
    calc (K₅ : ℝ≥0∞) * ENNReal.ofReal (16 / r ^ 2)
        = ((K₅ * (16 / r ^ 2).toNNReal : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_mul]
          rfl
      _ ≤ K' := ENNReal.coe_le_coe.2 h
  refine ⟨_, hK', fun f hf ↦ ⟨?_, ?_⟩⟩
  · rw [ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hK'.ne') ENNReal.coe_ne_top]
    exact (hlow f hf).trans (mul_le_mul_left hK'1 _)
  · exact (hup f hf).trans (mul_le_mul_left hK'2 _)

/-! ## The Theorem, "only if" -/

/-- **Theorem (p. 561), "only if"**: if `μ` is a sampling measure then the density condition (1)
holds for every grid of small side `r`, with a threshold `δ` that does not depend on the
position of the grid. -/
theorem densityCondition_of_isSamplingMeasure {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ z₀ : ℂ,
      ∃ N : ℕ, 0 < N ∧ DensityCondition ν μ r z₀ N δ := by
  obtain ⟨r₀, hr₀, h⟩ := exists_isSamplingSeq_heavyCentres hφ hp hμ
  refine ⟨r₀, hr₀, fun r hr hrr₀ ↦ ?_⟩
  obtain ⟨δ, hδ, hΓ⟩ := h r hr hrr₀
  refine ⟨δ, hδ, fun z₀ ↦ exists_densityCondition_of_lowerDensity hφ μ hr z₀ δ ?_⟩
  obtain ⟨-, Γ', hΓ'Γ, -, hdens⟩ := (theoremA hφ hp _).1 (hΓ z₀)
  exact hdens.trans_le (lowerDensity_mono ν hΓ'Γ)

end SM
