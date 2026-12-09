/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.Carleson
import SamplingMeasures.Grid

/-!
# M04 — Discretization of a measure on a grid (pp. 564–565)

For a measure `μ` with `μ(D(z,1)) ≤ C`, a grid of side `r` and points `p_s` close to the squares
`s` of the grid, the measure `μ* = ∑_s μ(s) δ_{p_s}` satisfies
`|∫ |f|^p e^{-pφ} dμ - ∫ |f|^p e^{-pφ} dμ*| ≤ K C ρ ‖f‖^p`, where `ρ ≤ 1/2` bounds the distance
from `p_s` to the points of `s` (`weightedIntegral_discretization`, and its pinned special case
`abs_weightedIntegral_sub_tsum_le`).

The two companions of this estimate in the paper:

* the *light* squares (mass `≤ δ`) carry a Carleson measure of constant `≲ δ / r²`
  (`measure_gridUnion_inter_ball_le`, `weightedIntegral_restrict_gridUnion_le`);
* on the *heavy* squares the weights `μ(s)` lie in `[δ, C]`, so `∫ |f|^p e^{-pφ} dμ*` is
  comparable to the sum of `|f|^p e^{-pφ}` over the points `p_s`
  (`heavy_weight_bounds`, `tsum_gridSquare_mul_le_weightedIntegral_countMeasure`,
  `le_tsum_gridSquare_mul_weightedIntegral_countMeasure`), and the set of these points has at most
  `16 / r²` points in every unit disc (`countMeasure_gridPoints_ball_one_le`).

See `blueprint/M04_Grid.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

variable {r : ℝ} {z₀ : ℂ}

/-! ## The discretization inequality -/

/-- `a ≤ b + |a - b|` in `ℝ≥0∞`: if `ofReal |a - b| ≤ E` then `ofReal a ≤ ofReal b + E`. -/
theorem ofReal_le_add_of_abs_sub_le {a b : ℝ} {E : ℝ≥0∞} (h : ENNReal.ofReal |a - b| ≤ E) :
    ENNReal.ofReal a ≤ ENNReal.ofReal b + E := by
  calc ENNReal.ofReal a ≤ ENNReal.ofReal (b + |a - b|) :=
        ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (a - b)])
    _ ≤ ENNReal.ofReal b + ENNReal.ofReal |a - b| := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal b + E := by gcongr

/-- **Abstract discretization.** Let `G` be measurable and suppose that on every square `s` of
the grid with `μ(s) ≠ 0` the function `G` differs from its value at the point `p_s` by at most
`c H`.  Then `∫ G dμ` and `∑_s μ(s) G(p_s)` differ by at most `c ∫ H dμ`. -/
theorem lintegral_discretization {μ : Measure ℂ} (hr : 0 < r) {pts : ℤ → ℤ → ℂ}
    {G H : ℂ → ℝ≥0∞} (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ j k, μ (gridSquare r z₀ j k) ≠ 0 → ∀ z ∈ gridSquare r z₀ j k,
      G z ≤ G (pts j k) + c * H z ∧ G (pts j k) ≤ G z + c * H z) :
    (∫⁻ z, G z ∂μ ≤
        (∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2)) + c * ∫⁻ z, H z ∂μ) ∧
      ((∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2)) ≤
        (∫⁻ z, G z ∂μ) + c * ∫⁻ z, H z ∂μ) := by
  have hs : ∀ jk : ℤ × ℤ, MeasurableSet (gridSquare r z₀ jk.1 jk.2) := fun jk ↦
    measurableSet_gridSquare r z₀ jk.1 jk.2
  have hterm1 : ∀ jk : ℤ × ℤ, ∫⁻ z in gridSquare r z₀ jk.1 jk.2, G z ∂μ ≤
      μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2) +
        c * ∫⁻ z in gridSquare r z₀ jk.1 jk.2, H z ∂μ := by
    intro jk
    rcases eq_or_ne (μ (gridSquare r z₀ jk.1 jk.2)) 0 with h0 | h0
    · rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]
      exact zero_le
    · calc ∫⁻ z in gridSquare r z₀ jk.1 jk.2, G z ∂μ
          ≤ ∫⁻ z in gridSquare r z₀ jk.1 jk.2, (G (pts jk.1 jk.2) + c * H z) ∂μ :=
            setLIntegral_mono' (hs jk) fun z hz ↦ (h jk.1 jk.2 h0 z hz).1
        _ = μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2) +
              c * ∫⁻ z in gridSquare r z₀ jk.1 jk.2, H z ∂μ := by
            rw [lintegral_add_left measurable_const, setLIntegral_const,
              lintegral_const_mul' _ _ hc, mul_comm]
  have hterm2 : ∀ jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2) ≤
      (∫⁻ z in gridSquare r z₀ jk.1 jk.2, G z ∂μ) +
        c * ∫⁻ z in gridSquare r z₀ jk.1 jk.2, H z ∂μ := by
    intro jk
    rcases eq_or_ne (μ (gridSquare r z₀ jk.1 jk.2)) 0 with h0 | h0
    · rw [h0, zero_mul]
      exact zero_le
    · calc μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2)
          = ∫⁻ _ in gridSquare r z₀ jk.1 jk.2, G (pts jk.1 jk.2) ∂μ := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ z in gridSquare r z₀ jk.1 jk.2, (G z + c * H z) ∂μ :=
            setLIntegral_mono' (hs jk) fun z hz ↦ (h jk.1 jk.2 h0 z hz).2
        _ = (∫⁻ z in gridSquare r z₀ jk.1 jk.2, G z ∂μ) +
              c * ∫⁻ z in gridSquare r z₀ jk.1 jk.2, H z ∂μ := by
            rw [lintegral_add_left hG, lintegral_const_mul' _ _ hc]
  have hH : ∑' jk : ℤ × ℤ, c * ∫⁻ z in gridSquare r z₀ jk.1 jk.2, H z ∂μ = c * ∫⁻ z, H z ∂μ := by
    rw [ENNReal.tsum_mul_left, ← lintegral_eq_tsum_gridSquare hr z₀ μ H]
  constructor
  · calc ∫⁻ z, G z ∂μ
        = ∑' jk : ℤ × ℤ, ∫⁻ z in gridSquare r z₀ jk.1 jk.2, G z ∂μ :=
          lintegral_eq_tsum_gridSquare hr z₀ μ G
      _ ≤ ∑' jk : ℤ × ℤ, (μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2) +
            c * ∫⁻ z in gridSquare r z₀ jk.1 jk.2, H z ∂μ) := tsum_le_tsum hterm1
      _ = (∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2)) +
            c * ∫⁻ z, H z ∂μ := by rw [tsum_add, hH]
  · calc ∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2)
        ≤ ∑' jk : ℤ × ℤ, ((∫⁻ z in gridSquare r z₀ jk.1 jk.2, G z ∂μ) +
            c * ∫⁻ z in gridSquare r z₀ jk.1 jk.2, H z ∂μ) := tsum_le_tsum hterm2
      _ = (∫⁻ z, G z ∂μ) + c * ∫⁻ z, H z ∂μ := by
          rw [tsum_add, hH, ← lintegral_eq_tsum_gridSquare hr z₀ μ G]

/-- **Discretization on a grid** (pp. 564–565), general form.  Let `μ(D(z,1)) ≤ C` for all `z`
(`C = ∞` allowed), `r > 0`, `ρ ≤ 1/2`, and let `pts j k` be a point at distance `≤ ρ` from every
point of the square of index `(j, k)`, for every square of positive mass (for the other squares
`pts j k` is arbitrary).  Then, for every entire `f`,
`∫ |f|^p e^{-pφ} dμ` and `∑_s μ(s) |f(p_s)|^p e^{-pφ(p_s)}` differ by at most `K C ρ ‖f‖^p`, with
`K` depending only on `M` and `p`. -/
theorem weightedIntegral_discretization (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ (μ : Measure ℂ) (C : ℝ≥0∞), (∀ z : ℂ, μ (ball z 1) ≤ C) →
      ∀ (r : ℝ) (z₀ : ℂ), 0 < r → ∀ (ρ : ℝ), ρ ≤ 1 / 2 → ∀ pts : ℤ → ℤ → ℂ,
        (∀ j k, μ (gridSquare r z₀ j k) ≠ 0 →
          ∀ z ∈ gridSquare r z₀ j k, dist z (pts j k) ≤ ρ) →
        ∀ f : ℂ → ℂ, Differentiable ℂ f →
          (weightedIntegral φ p μ f ≤
              (∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) *
                ENNReal.ofReal (‖f (pts jk.1 jk.2)‖ ^ p * Real.exp (-p * φ (pts jk.1 jk.2)))) +
              K * C * ENNReal.ofReal ρ * weightedIntegral φ p volume f) ∧
          ((∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) *
                ENNReal.ofReal (‖f (pts jk.1 jk.2)‖ ^ p * Real.exp (-p * φ (pts jk.1 jk.2)))) ≤
              weightedIntegral φ p μ f +
                K * C * ENNReal.ofReal ρ * weightedIntegral φ p volume f) := by
  obtain ⟨K, hK⟩ := lemma_lipschitz M p hM hp
  refine ⟨K, fun φ ν m hφ μ C hC r z₀ hr ρ hρ pts hpts f hf ↦ ?_⟩
  have hG := measurable_ofReal_norm_rpow_mul_exp hφ.subharmonic.continuous
    (zero_le_one.trans hp) hf.continuous
  have hc : (K : ℝ≥0∞) * ENNReal.ofReal ρ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hpt : ∀ j k, μ (gridSquare r z₀ j k) ≠ 0 → ∀ z ∈ gridSquare r z₀ j k,
      ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ≤
          ENNReal.ofReal (‖f (pts j k)‖ ^ p * Real.exp (-p * φ (pts j k))) +
            K * ENNReal.ofReal ρ * weightedIntegral φ p (volume.restrict (ball z 1)) f ∧
        ENNReal.ofReal (‖f (pts j k)‖ ^ p * Real.exp (-p * φ (pts j k))) ≤
          ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) +
            K * ENNReal.ofReal ρ * weightedIntegral φ p (volume.restrict (ball z 1)) f := by
    intro j k h0 z hz
    have hd := hpts j k h0 z hz
    have hlip : ENNReal.ofReal |‖f z‖ ^ p * Real.exp (-p * φ z) -
        ‖f (pts j k)‖ ^ p * Real.exp (-p * φ (pts j k))| ≤
        K * ENNReal.ofReal ρ * weightedIntegral φ p (volume.restrict (ball z 1)) f :=
      (hK φ ν m hφ f hf z (pts j k) (hd.trans hρ)).trans (by gcongr)
    exact ⟨ofReal_le_add_of_abs_sub_le hlip,
      ofReal_le_add_of_abs_sub_le (by rwa [abs_sub_comm])⟩
  obtain ⟨h1, h2⟩ := lintegral_discretization (μ := μ) hr
    (H := fun z ↦ weightedIntegral φ p (volume.restrict (ball z 1)) f) hG hc hpt
  have hF : (K : ℝ≥0∞) * ENNReal.ofReal ρ *
      ∫⁻ z, weightedIntegral φ p (volume.restrict (ball z 1)) f ∂μ ≤
      K * C * ENNReal.ofReal ρ * weightedIntegral φ p volume f := by
    calc (K : ℝ≥0∞) * ENNReal.ofReal ρ *
          ∫⁻ z, weightedIntegral φ p (volume.restrict (ball z 1)) f ∂μ
        ≤ K * ENNReal.ofReal ρ * (C * weightedIntegral φ p volume f) := by
          gcongr
          exact lintegral_setLIntegral_ball_le hC hG
      _ = K * C * ENNReal.ofReal ρ * weightedIntegral φ p volume f := by ring
  exact ⟨h1.trans (add_le_add le_rfl hF), h2.trans (add_le_add le_rfl hF)⟩

/-- Discretization on a grid (pp. 564–565): replacing `μ` on each little square by its mass at a
point within distance `1/2` of the square changes `∫ F dμ` by at most `K r' sup μ(D(z,1)) ‖f‖^p`,
where `r'` bounds the distance from the point to the points of the square.  (The special case
of `weightedIntegral_discretization` pinned in `blueprint/README.md`.) -/
theorem abs_weightedIntegral_sub_tsum_le (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ (μ : Measure ℂ) (C : ℝ≥0), (∀ z : ℂ, μ (ball z 1) ≤ C) →
      ∀ (r : ℝ) (z₀ : ℂ), 0 < r → ∀ (ρ : ℝ), ρ ≤ 1 / 2 → ∀ pts : ℤ → ℤ → ℂ,
        (∀ j k, ∀ z ∈ gridSquare r z₀ j k, dist z (pts j k) ≤ ρ) →
        ∀ f : ℂ → ℂ, MemFock φ p f →
          (weightedIntegral φ p μ f ≤
              (∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) *
                ENNReal.ofReal (‖f (pts jk.1 jk.2)‖ ^ p * Real.exp (-p * φ (pts jk.1 jk.2)))) +
              K * C * ENNReal.ofReal ρ * weightedIntegral φ p volume f) ∧
          ((∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) *
                ENNReal.ofReal (‖f (pts jk.1 jk.2)‖ ^ p * Real.exp (-p * φ (pts jk.1 jk.2)))) ≤
              weightedIntegral φ p μ f +
                K * C * ENNReal.ofReal ρ * weightedIntegral φ p volume f) := by
  obtain ⟨K, hK⟩ := weightedIntegral_discretization M p hM hp
  exact ⟨K, fun φ ν m hφ μ C hC r z₀ hr ρ hρ pts hpts f hf ↦
    hK φ ν m hφ μ C hC r z₀ hr ρ hρ pts (fun j k _ ↦ hpts j k) f hf.1⟩

/-! ## Light squares -/

/-- **Light squares, masses, general form.**  If the squares of side `r` with index in `I` have
mass `≤ δ`, then their union meets `closedBall w ρ` in a set of mass at most `δ` times the number
of elements of `gridCover r z₀ w ρ`. -/
theorem measure_gridUnion_inter_closedBall_le {μ : Measure ℂ} {I : Set (ℤ × ℤ)}
    {δ : ℝ≥0∞} (hI : ∀ jk ∈ I, μ (gridSquare r z₀ jk.1 jk.2) ≤ δ) (w : ℂ) (ρ : ℝ) :
    μ (gridUnion r z₀ I ∩ closedBall w ρ) ≤ (gridCover r z₀ w ρ).card * δ := by
  rcases le_or_gt r 0 with hr | hr
  · rw [gridUnion_eq_empty_of_nonpos hr, empty_inter, measure_empty]
    exact zero_le
  have h : ∀ j k, μ.restrict (gridUnion r z₀ I) (gridSquare r z₀ j k) ≤ δ := by
    intro j k
    by_cases hjk : (j, k) ∈ I
    · rw [restrict_gridUnion_gridSquare_of_mem μ hjk]
      exact hI (j, k) hjk
    · rw [restrict_gridUnion_gridSquare_of_notMem μ hjk]
      exact zero_le
  have h' := measure_closedBall_le_card_mul hr h w ρ
  rwa [Measure.restrict_apply measurableSet_closedBall, inter_comm] at h'

/-- **Light squares, masses** (p. 564).  If the squares of side `r ≤ 1` with index in `I` have
mass `≤ δ`, then their union meets every unit disc in a set of mass `≤ (16 / r²) δ`. -/
theorem measure_gridUnion_inter_ball_le {μ : Measure ℂ} (hr1 : r ≤ 1)
    {I : Set (ℤ × ℤ)} {δ : ℝ≥0∞} (hI : ∀ jk ∈ I, μ (gridSquare r z₀ jk.1 jk.2) ≤ δ) (z : ℂ) :
    μ (gridUnion r z₀ I ∩ ball z 1) ≤ ENNReal.ofReal (16 / r ^ 2) * δ := by
  rcases le_or_gt r 0 with hr | hr
  · rw [gridUnion_eq_empty_of_nonpos hr, empty_inter, measure_empty]
    exact zero_le
  refine (measure_mono (inter_subset_inter_right _ ball_subset_closedBall)).trans
    ((measure_gridUnion_inter_closedBall_le hI z 1).trans ?_)
  gcongr
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (card_gridCover_one_le hr hr1 z₀ z)

/-- **Light squares, Carleson inequality** (p. 564): the restriction of `μ` to a union of squares
of side `r ≤ 1` and mass `≤ δ` is a Carleson measure with constant `K (16 / r²) δ`, where `K`
depends only on `M` and `p`. -/
theorem weightedIntegral_restrict_gridUnion_le (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ), r ≤ 1 → ∀ (I : Set (ℤ × ℤ)) (δ : ℝ≥0∞),
        (∀ jk ∈ I, μ (gridSquare r z₀ jk.1 jk.2) ≤ δ) →
        ∀ f : ℂ → ℂ, Differentiable ℂ f →
          weightedIntegral φ p (μ.restrict (gridUnion r z₀ I)) f ≤
            K * (ENNReal.ofReal (16 / r ^ 2) * δ) * weightedIntegral φ p volume f := by
  obtain ⟨K, hK⟩ := weightedIntegral_restrict_le_of_inter_ball_le M p hM hp
  exact ⟨K, fun φ ν m hφ μ r z₀ hr1 I δ hI f hf ↦
    hK φ ν m hφ μ (gridUnion r z₀ I) _ (measure_gridUnion_inter_ball_le hr1 hI) f hf⟩

/-- Splitting `∫ |f|^p e^{-pφ} dμ` into the parts over a union of squares and over the union of
the other squares (`μ = μ₁ + μ₂`, p. 564). -/
theorem weightedIntegral_restrict_gridUnion_add_compl (hr : 0 < r) (φ : ℂ → ℝ) (p : ℝ)
    (μ : Measure ℂ) (z₀ : ℂ) (I : Set (ℤ × ℤ)) (f : ℂ → ℂ) :
    weightedIntegral φ p (μ.restrict (gridUnion r z₀ I)) f +
        weightedIntegral φ p (μ.restrict (gridUnion r z₀ Iᶜ)) f =
      weightedIntegral φ p μ f := by
  rw [← compl_gridUnion hr]
  exact weightedIntegral_restrict_add_compl φ p μ (measurableSet_gridUnion r z₀ I) f

/-! ## Heavy squares and the sequence of the chosen points -/

/-- **Weights on the heavy squares** (p. 565).  Let `μ(D(z,1)) ≤ C` and `r ≤ 1`.  For the
restriction `μ₁` of `μ` to the union of the heavy squares (mass `≥ δ`) of the grid, every heavy
square `s` has `δ ≤ μ₁(s) ≤ C`. -/
theorem heavy_weight_bounds {μ : Measure ℂ} (hr1 : r ≤ 1) {C : ℝ≥0∞}
    (hC : ∀ z : ℂ, μ (ball z 1) ≤ C) (z₀ : ℂ) (δ : ℝ) {j k : ℤ}
    (h : (j, k) ∈ heavySet μ r z₀ δ) :
    ENNReal.ofReal δ ≤ μ.restrict (gridUnion r z₀ (heavySet μ r z₀ δ)) (gridSquare r z₀ j k) ∧
      μ.restrict (gridUnion r z₀ (heavySet μ r z₀ δ)) (gridSquare r z₀ j k) ≤ C := by
  rw [restrict_gridUnion_gridSquare_of_mem μ h]
  exact ⟨h, measure_gridSquare_le_of_ball_le hr1 hC z₀ j k⟩

/-- The mass given by `∑_{γ ∈ Γ} δ_γ` to a measurable set `A` is the number of points of `Γ` in
`A`. -/
theorem countMeasure_apply (Γ : Set ℂ) {A : Set ℂ} (hA : MeasurableSet A) :
    countMeasure Γ A = (Γ ∩ A).encard := by
  rw [countMeasure, Measure.sum_apply _ hA]
  simp only [Measure.dirac_apply' _ hA]
  rw [tsum_subtype Γ (A.indicator (1 : ℂ → ℝ≥0∞)), Set.indicator_indicator, ← tsum_subtype,
    ← ENNReal.tsum_set_one]
  rfl

/-- A set of points chosen one in each square of side `r` (for the squares with index in `I`)
has at most `#(gridCover r z₀ w ρ)` points in `closedBall w ρ`. -/
theorem countMeasure_gridPoints_closedBall_le {I : Set (ℤ × ℤ)} {pts : ℤ → ℤ → ℂ}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) (w : ℂ) (ρ : ℝ) :
    countMeasure (gridPoints pts I) (closedBall w ρ) ≤ (gridCover r z₀ w ρ).card := by
  rw [countMeasure_apply _ measurableSet_closedBall]
  rcases I.eq_empty_or_nonempty with rfl | ⟨jk, hjk⟩
  · simp [gridPoints]
  · have hr := pos_of_mem_gridSquare (hpts jk hjk)
    exact_mod_cast
      encard_inter_closedBall_le hr (gridPoints_inter_gridSquare_subsingleton hpts) w ρ

/-- A set of points chosen one in each square of side `r ≤ 1` has at most `16 / r²` points in
every unit disc. -/
theorem countMeasure_gridPoints_ball_one_le (hr1 : r ≤ 1) {I : Set (ℤ × ℤ)}
    {pts : ℤ → ℤ → ℂ} (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) (w : ℂ) :
    countMeasure (gridPoints pts I) (ball w 1) ≤ ENNReal.ofReal (16 / r ^ 2) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨jk, hjk⟩
  · simp [gridPoints, countMeasure_apply _ measurableSet_ball]
  · have hr := pos_of_mem_gridSquare (hpts jk hjk)
    refine (measure_mono ball_subset_closedBall).trans
      ((countMeasure_gridPoints_closedBall_le hpts w 1).trans ?_)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (card_gridCover_one_le hr hr1 z₀ w)

/-- **The discretized measure and the sequence of the chosen points, upper bound** (p. 565).
If the squares outside `I` have no `μ`-mass, those of `I` have mass `≤ C`, and `pts j k` lies in
the square of index `(j, k)` for `(j, k) ∈ I`, then
`∑_s μ(s) |f(p_s)|^p e^{-pφ(p_s)} ≤ C ∑_{γ ∈ Γ} |f(γ)|^p e^{-pφ(γ)}`, `Γ = {p_s : s ∈ I}`. -/
theorem tsum_gridSquare_mul_le_weightedIntegral_countMeasure {μ : Measure ℂ}
    {I : Set (ℤ × ℤ)} {pts : ℤ → ℤ → ℂ}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2)
    (hI : ∀ jk ∉ I, μ (gridSquare r z₀ jk.1 jk.2) = 0) {C : ℝ≥0∞}
    (hC : ∀ jk ∈ I, μ (gridSquare r z₀ jk.1 jk.2) ≤ C) (φ : ℂ → ℝ) (p : ℝ) (f : ℂ → ℂ) :
    ∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) *
        ENNReal.ofReal (‖f (pts jk.1 jk.2)‖ ^ p * Real.exp (-p * φ (pts jk.1 jk.2))) ≤
      C * weightedIntegral φ p (countMeasure (gridPoints pts I)) f := by
  rw [weightedIntegral_countMeasure]
  exact tsum_gridSquare_mul_le hpts hI hC
    fun z ↦ ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z))

/-- **The discretized measure and the sequence of the chosen points, lower bound** (p. 565).
If the squares of `I` have mass `≥ δ` and `pts j k` lies in the square of index `(j, k)` for
`(j, k) ∈ I`, then `δ ∑_{γ ∈ Γ} |f(γ)|^p e^{-pφ(γ)} ≤ ∑_s μ(s) |f(p_s)|^p e^{-pφ(p_s)}`,
`Γ = {p_s : s ∈ I}`. -/
theorem le_tsum_gridSquare_mul_weightedIntegral_countMeasure {μ : Measure ℂ}
    {I : Set (ℤ × ℤ)} {pts : ℤ → ℤ → ℂ}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) {δ : ℝ≥0∞}
    (hδ : ∀ jk ∈ I, δ ≤ μ (gridSquare r z₀ jk.1 jk.2)) (φ : ℂ → ℝ) (p : ℝ) (f : ℂ → ℂ) :
    δ * weightedIntegral φ p (countMeasure (gridPoints pts I)) f ≤
      ∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) *
        ENNReal.ofReal (‖f (pts jk.1 jk.2)‖ ^ p * Real.exp (-p * φ (pts jk.1 jk.2))) := by
  rw [weightedIntegral_countMeasure]
  exact le_tsum_gridSquare_mul hpts hδ fun z ↦ ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z))

end SM
