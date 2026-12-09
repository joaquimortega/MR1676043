/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.Bridge

/-!
# M02 — The Lemma of p. 563

Local pointwise and Lipschitz (gradient) estimates for `|f|^p e^{-pφ}`, with the integral over
`D(z, 1)` on the right-hand side.

## Main statements

* `SM.lemma_pointwise`: `|f(z)|^p e^{-pφ(z)} ≲ ∫_{D(z,1)} |f|^p e^{-pφ} dm`.
* `SM.lemma_lipschitz`: for `|z - w| ≤ 1/2`,
  `||f(z)|^p e^{-pφ(z)} - |f(w)|^p e^{-pφ(w)}| ≲ |z - w| ∫_{D(z,1)} |f|^p e^{-pφ} dm`.
* `SM.lemma_grad`: `|∇(|f|^p e^{-pφ})(z)| ≲ ∫_{D(z,1)} |f|^p e^{-pφ} dm`.

The constants depend only on `M` and `p`.  The Lipschitz estimate is first proved for smooth
weights (`SM.exists_local_lipschitz_of_contDiff`, adapted from the private
`BD.local_contDiff_lipschitz` of the vendored library, with all the radii inside `D(z, 1)`), then
for `p`-th powers (`SM.exists_rpow_lipschitz_of_contDiff`), and finally for general weights by
mollification.

See `blueprint/M02_LocalEstimates.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-! ## Real-variable inequalities -/

/-- `|e^a - e^b| ≤ e^U |a - b|` for `a, b ≤ U`. -/
theorem abs_exp_sub_exp_le {a b U : ℝ} (ha : a ≤ U) (hb : b ≤ U) :
    |Real.exp a - Real.exp b| ≤ Real.exp U * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hab)), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hab)]
  have h1 : Real.exp a = Real.exp b * Real.exp (a - b) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 := Real.add_one_le_exp (a - b)
  calc Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by rw [h1]; ring
    _ ≤ Real.exp b * (b - a) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp U * (b - a) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hb) (sub_nonneg.2 hab)

/-- `|x^r - y^r| ≤ r max(x, y)^{r-1} |x - y|` for `x, y ≥ 0` and `r ≥ 1`. -/
theorem abs_rpow_sub_rpow_le {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 1 ≤ r) :
    |x ^ r - y ^ r| ≤ r * max x y ^ (r - 1) * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (x ^ r) (y ^ r), max_comm x y, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  rw [max_eq_right hxy, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hr0 : 0 ≤ r := by linarith
  rw [abs_sub_comm (x ^ r) (y ^ r), abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy hr0))]
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  rcases eq_or_lt_of_le hx with rfl | _
  · rw [Real.zero_rpow (by linarith), sub_zero, sub_zero]
    have h1 : y ^ r = y ^ (r - 1) * y := by
      rw [← Real.rpow_add_one hlt.ne', sub_add_cancel]
    calc y ^ r = 1 * (y ^ (r - 1) * y) := by rw [h1, one_mul]
      _ ≤ r * (y ^ (r - 1) * y) := by gcongr
      _ = r * y ^ (r - 1) * y := by ring
  have hmv := (convex_Icc x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun t : ℝ ↦ t ^ r) (f' := fun t ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (r * t ^ (r - 1)))
    (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hr)).hasFDerivAt.hasFDerivWithinAt)
    (fun t ht ↦ by
      have h2 : ‖(1 : ℝ →L[ℝ] ℝ).smulRight (r * t ^ (r - 1))‖ = r * t ^ (r - 1) := by
        simp [abs_of_nonneg hr0, abs_of_nonneg (Real.rpow_nonneg (hx.trans ht.1) _)]
      rw [h2]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hx.trans ht.1) ht.2 (sub_nonneg.mpr hr)) hr0)
    (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy hr0)),
    abs_of_nonneg (sub_nonneg.mpr hlt.le)] using hmv

/-- `|a^q - b^q| ≤ q C^{q-1} L B^q` from `0 ≤ a, b ≤ C B` and `|a - b| ≤ L B` (`q ≥ 1`). -/
theorem abs_rpow_sub_rpow_le_of_le {a b B C L q : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (haC : a ≤ C * B) (hbC : b ≤ C * B) (hab : |a - b| ≤ L * B) :
    |a ^ q - b ^ q| ≤ q * C ^ (q - 1) * L * B ^ q := by
  have hq0 : 0 < q := by linarith
  have hBq : B ^ (q - 1) * B = B ^ q := by
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · simp [Real.zero_rpow hq0.ne']
    · rw [← Real.rpow_add_one hBpos.ne', sub_add_cancel]
  calc |a ^ q - b ^ q|
      ≤ q * max a b ^ (q - 1) * |a - b| := abs_rpow_sub_rpow_le ha hb hq
    _ ≤ q * (C * B) ^ (q - 1) * (L * B) := by
        gcongr
        exact max_le haC hbC
    _ = q * C ^ (q - 1) * L * (B ^ (q - 1) * B) := by
        rw [Real.mul_rpow hC hB]
        ring
    _ = q * C ^ (q - 1) * L * B ^ q := by rw [hBq]

/-- Passing from an `ℝ≥0∞` inequality `ofReal x ≤ ofReal C * N'` with `N' ≤ N < ∞` to the real
inequality `x ≤ C * N.toReal`. -/
theorem le_mul_toReal_of_ofReal_le {x C : ℝ} {N N' : ℝ≥0∞} (hC : 0 ≤ C)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal C * N') (hN' : N' ≤ N) (hN : N ≠ ∞) :
    x ≤ C * N.toReal := by
  have h1 : ENNReal.ofReal x ≤ ENNReal.ofReal (C * N.toReal) := by
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hN]
    exact h.trans (by gcongr)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- Lipschitz bound for `‖F‖ e^{-α}` from Lipschitz bounds on `F` and `α`. -/
theorem abs_norm_mul_exp_sub_le {F : ℂ → ℂ} {α : ℂ → ℝ} {z w : ℂ} {B L A U d : ℝ}
    (hFz : ‖F z‖ ≤ B) (hF : ‖F z - F w‖ ≤ L * d) (hα : |α z - α w| ≤ A * d)
    (hUz : -α z ≤ U) (hUw : -α w ≤ U) :
    |‖F z‖ * Real.exp (-α z) - ‖F w‖ * Real.exp (-α w)| ≤ (L + B * A) * Real.exp U * d := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hFz
  have hLd : 0 ≤ L * d := (norm_nonneg _).trans hF
  have h1 : ‖F z‖ * Real.exp (-α z) - ‖F w‖ * Real.exp (-α w) =
      (‖F z‖ - ‖F w‖) * Real.exp (-α w) + ‖F z‖ * (Real.exp (-α z) - Real.exp (-α w)) := by
    ring
  have h2 : |(‖F z‖ - ‖F w‖) * Real.exp (-α w)| ≤ L * d * Real.exp U := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul ((abs_norm_sub_norm_le _ _).trans hF) (Real.exp_le_exp.2 hUw)
      (Real.exp_pos _).le hLd
  have h3 : |‖F z‖ * (Real.exp (-α z) - Real.exp (-α w))| ≤ B * (Real.exp U * (A * d)) := by
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    refine mul_le_mul hFz ((abs_exp_sub_exp_le hUz hUw).trans ?_) (abs_nonneg _) hB
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [neg_sub_neg, abs_sub_comm]
    exact hα
  rw [h1]
  calc |(‖F z‖ - ‖F w‖) * Real.exp (-α w) + ‖F z‖ * (Real.exp (-α z) - Real.exp (-α w))|
      ≤ L * d * Real.exp U + B * (Real.exp U * (A * d)) :=
        (abs_add_le _ _).trans (add_le_add h2 h3)
    _ = (L + B * A) * Real.exp U * d := by ring

/-- `|f e^{-h}| ≤ P e^{D + ψ(z)}` at a point `ζ` where `|f| e^{-ψ} ≤ P` and
`|ψ(ζ) - ψ(z) - Re h(ζ)| ≤ D`. -/
theorem norm_mul_cexp_neg_le {f h : ℂ → ℂ} {ψ : ℂ → ℝ} {z ζ : ℂ} {P D : ℝ}
    (hP : ‖f ζ‖ * Real.exp (-ψ ζ) ≤ P) (hD : |ψ ζ - ψ z - (h ζ).re| ≤ D) :
    ‖f ζ * Complex.exp (-h ζ)‖ ≤ P * Real.exp (D + ψ z) := by
  have hP0 : 0 ≤ P := le_trans (by positivity) hP
  have h1 : ‖f ζ * Complex.exp (-h ζ)‖ =
      ‖f ζ‖ * Real.exp (-ψ ζ) * Real.exp (ψ ζ - (h ζ).re) := by
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, mul_assoc, ← Real.exp_add]
    ring_nf
  rw [h1]
  exact mul_le_mul hP (Real.exp_le_exp.2 (by linarith [(abs_le.1 hD).2])) (Real.exp_pos _).le hP0

/-! ## Complex-variable tools -/

/-- Cauchy's estimate and the mean value inequality: a holomorphic function on `ball a R₃` bounded
by `B` on `closedBall a R₂` (`R₁ < R₂ < R₃`) is `B / (R₂ - R₁)`-Lipschitz on `closedBall a R₁`.
(Adapted from the private `BD.diff_le_of_norm_le_closedBall`.) -/
theorem norm_sub_le_of_norm_le_closedBall {F : ℂ → ℂ} {a : ℂ} {R₁ R₂ R₃ B : ℝ}
    (hr : 0 < R₂ - R₁) (hR₂₃ : R₂ < R₃) (hF : DifferentiableOn ℂ F (ball a R₃))
    (hB : ∀ ζ ∈ closedBall a R₂, ‖F ζ‖ ≤ B)
    {w z : ℂ} (hw : w ∈ closedBall a R₁) (hz : z ∈ closedBall a R₁) :
    ‖F w - F z‖ ≤ B / (R₂ - R₁) * dist w z := by
  have hderiv : ∀ u ∈ closedBall a R₁, ‖deriv F u‖ ≤ B / (R₂ - R₁) := fun u hu ↦ by
    have hcl : closedBall u (R₂ - R₁) ⊆ closedBall a R₂ := fun ζ hζ ↦ by
      rw [mem_closedBall] at hu hζ ⊢
      linarith [dist_triangle ζ u a]
    have hball : closedBall u (R₂ - R₁) ⊆ ball a R₃ := hcl.trans (closedBall_subset_ball hR₂₃)
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hF.diffContOnCl_ball hball) ?_
    exact fun ζ hζ ↦ hB ζ (hcl (sphere_subset_closedBall hζ))
  have hmv := (convex_closedBall a R₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u hu ↦
      (hF.differentiableAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball (by linarith) hu))).hasDerivAt.hasFDerivAt.hasFDerivWithinAt)
    (fun u hu ↦ by simpa using hderiv u hu) hz hw
  simpa [dist_eq_norm] using hmv

/-- The deterministic core of the local Lipschitz estimate.  Let `h` be holomorphic on
`D(z, 7/8)` with `|ψ - ψ(z) - Re h| ≤ D` and `|∇(ψ - Re h)| ≤ A` there, let `f` be holomorphic on
`D(z, 7/8)` with `|f| e^{-ψ} ≤ P` on the closed disc of radius `3/4`.  Then, for `|w - z| ≤ 1/2`,
`||f(z)| e^{-ψ(z)} - |f(w)| e^{-ψ(w)}| ≤ (4 + A) e^{2D} P |z - w|`. -/
theorem abs_sub_le_of_holo_approx {ψ : ℂ → ℝ} {f h : ℂ → ℂ} {z : ℂ} {P D A : ℝ}
    (hψ : Differentiable ℝ ψ) (hf : DifferentiableOn ℂ f (ball z (7 / 8)))
    (hh : DifferentiableOn ℂ h (ball z (7 / 8)))
    (hD : ∀ u ∈ ball z (7 / 8), |ψ u - ψ z - (h u).re| ≤ D)
    (hA : ∀ u ∈ ball z (7 / 8), ‖fderiv ℝ (fun v ↦ ψ v - (h v).re) u‖ ≤ A)
    (hP : ∀ ζ ∈ closedBall z (3 / 4), ‖f ζ‖ * Real.exp (-ψ ζ) ≤ P)
    {w : ℂ} (hw : w ∈ closedBall z (1 / 2)) :
    |‖f z‖ * Real.exp (-ψ z) - ‖f w‖ * Real.exp (-ψ w)| ≤
      (4 + A) * Real.exp (2 * D) * P * dist z w := by
  set F : ℂ → ℂ := fun u ↦ f u * Complex.exp (-h u)
  set α : ℂ → ℝ := fun u ↦ ψ u - (h u).re
  have hF : DifferentiableOn ℂ F (ball z (7 / 8)) := hf.mul hh.neg.cexp
  have hsub34 : closedBall z (3 / 4) ⊆ ball z (7 / 8) := closedBall_subset_ball (by norm_num)
  have hsub12 : closedBall z (1 / 2) ⊆ ball z (7 / 8) := closedBall_subset_ball (by norm_num)
  have hz : z ∈ closedBall z (1 / 2) := mem_closedBall_self (by norm_num)
  have hFB : ∀ ζ ∈ closedBall z (3 / 4), ‖F ζ‖ ≤ P * Real.exp (D + ψ z) := fun ζ hζ ↦
    norm_mul_cexp_neg_le (hP ζ hζ) (hD ζ (hsub34 hζ))
  have hFdiff : ‖F z - F w‖ ≤ 4 * (P * Real.exp (D + ψ z)) * dist z w := by
    have h1 := norm_sub_le_of_norm_le_closedBall (R₁ := 1 / 2) (R₂ := 3 / 4) (R₃ := 7 / 8)
      (by norm_num) (by norm_num) hF hFB hz hw
    have h2 : P * Real.exp (D + ψ z) / (3 / 4 - 1 / 2) = 4 * (P * Real.exp (D + ψ z)) := by ring
    rwa [h2] at h1
  have hαdiff : |α z - α w| ≤ A * dist z w := by
    have hd : ∀ u ∈ closedBall z (1 / 2),
        HasFDerivWithinAt α (fderiv ℝ α u) (closedBall z (1 / 2)) u := fun u hu ↦
      ((hψ u).sub (Complex.reCLM.differentiableAt.comp u
        ((hh.differentiableAt (isOpen_ball.mem_nhds (hsub12 hu))).restrictScalars
          ℝ))).hasFDerivAt.hasFDerivWithinAt
    simpa [Real.norm_eq_abs, dist_eq_norm] using
      (convex_closedBall z (1 / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
        (fun u hu ↦ hA u (hsub12 hu)) hw hz
  have hU : ∀ u ∈ ball z (7 / 8), -α u ≤ D - ψ z := fun u hu ↦ by
    have := (abs_le.1 (hD u hu)).1
    simp only [α]
    linarith
  have heq : ∀ u, ‖f u‖ * Real.exp (-ψ u) = ‖F u‖ * Real.exp (-α u) := fun u ↦ by
    simp only [F, α, norm_mul, Complex.norm_exp, Complex.neg_re, mul_assoc, ← Real.exp_add]
    ring_nf
  have hexp : Real.exp (D + ψ z) * Real.exp (D - ψ z) = Real.exp (2 * D) := by
    rw [← Real.exp_add]
    ring_nf
  rw [heq z, heq w]
  refine (abs_norm_mul_exp_sub_le (hFB z (closedBall_subset_closedBall (by norm_num) hz)) hFdiff
    hαdiff (hU z (mem_ball_self (by norm_num))) (hU w (hsub12 hw))).trans_eq ?_
  rw [← hexp]
  ring

/-! ## The local Lipschitz estimate for smooth weights

In this section `M` is an upper bound for `BD.paperLap ψ = Δψ / 4`. -/

/-- **Local Lipschitz estimate for smooth weights.**  For `ψ ∈ C²` with
`0 < m ≤ Δψ/4 ≤ M`, `f` holomorphic on `D(z, 1)`, `1 ≤ q < ∞` and `|w - z| ≤ 1/2`,
`||f(z)| e^{-ψ(z)} - |f(w)| e^{-ψ(w)}| ≤ C₁ |z - w| ‖f e^{-ψ}‖_{L^q(D(z,1))}` with `C₁ = C₁(M)`.
(Adapted from the private `BD.local_contDiff_lipschitz`, with all radii inside `D(z, 1)`.) -/
theorem exists_local_lipschitz_of_contDiff (M : ℝ) (hM : 0 < M) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (ψ : ℂ → ℝ) (m : ℝ), ContDiff ℝ 2 ψ → 0 < m →
      (∀ u, m ≤ BD.paperLap ψ u ∧ BD.paperLap ψ u ≤ M) →
      ∀ (q : ℝ≥0∞), 1 ≤ q → q ≠ ∞ → ∀ (z : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball z 1) →
        ∀ w ∈ closedBall z (1 / 2),
          ENNReal.ofReal |‖f z‖ * Real.exp (-ψ z) - ‖f w‖ * Real.exp (-ψ w)| ≤
            ENNReal.ofReal (C₁ * dist z w) *
              eLpNorm (fun u ↦ f u * (Real.exp (-ψ u) : ℂ)) q (volume.restrict (ball z 1)) := by
  obtain ⟨C, hC, hpt⟩ := BD.exists_local_pointwise_bound M (1 / 8) hM (by norm_num) (by norm_num)
  refine ⟨(4 + 16 * M) * Real.exp (56 * M) * C, by positivity,
    fun ψ m hψ hm hb q hq hq' z f hf w hw ↦ ?_⟩
  have hbw := BD.isBoundedLapWeight_of_contDiff hψ hm ((hb 0).1.trans (hb 0).2) hb
  have hlap : ∀ u, |BD.paperLap ψ u| ≤ M := fun u ↦
    abs_le.2 ⟨by linarith [(hb u).1], (hb u).2⟩
  obtain ⟨h, hh, -, hhD, hhA⟩ := BD.exists_local_holo_approx_deriv (φ := ψ) (a := z)
    (R := 7 / 8) (R' := 1) (M := M) (by norm_num) (by norm_num) hψ.contDiffOn
    (fun u _ ↦ hlap u)
  rcases eq_or_ne w z with rfl | hwz
  · simp
  set N := eLpNorm (fun u ↦ f u * (Real.exp (-ψ u) : ℂ)) q (volume.restrict (ball z 1))
  by_cases hNtop : N = ∞
  · rw [hNtop, ENNReal.mul_top (ENNReal.ofReal_pos.2
      (mul_pos (by positivity) (dist_pos.2 hwz.symm))).ne']
    exact le_top
  have hP : ∀ ζ ∈ closedBall z (3 / 4), ‖f ζ‖ * Real.exp (-ψ ζ) ≤ C * N.toReal := fun ζ hζ ↦ by
    have hsub : ball ζ (1 / 8) ⊆ ball z 1 := fun u hu ↦ by
      rw [mem_closedBall] at hζ
      rw [mem_ball] at hu ⊢
      linarith [dist_triangle u ζ z]
    exact le_mul_toReal_of_ofReal_le hC.le (hpt ψ _ m hbw q hq hq' ζ f (hf.mono hsub))
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)) hNtop
  have hmain := abs_sub_le_of_holo_approx (hψ.differentiable (by norm_num))
    (hf.mono (ball_subset_ball (by norm_num))) hh hhD hhA hP hw
  have h56 : 2 * (32 * M * (7 / 8) * 1) = 56 * M := by ring
  rw [h56] at hmain
  calc ENNReal.ofReal |‖f z‖ * Real.exp (-ψ z) - ‖f w‖ * Real.exp (-ψ w)|
      ≤ ENNReal.ofReal ((4 + 16 * M) * Real.exp (56 * M) * C * dist z w * N.toReal) :=
        ENNReal.ofReal_le_ofReal (hmain.trans_eq (by ring))
    _ = ENNReal.ofReal ((4 + 16 * M) * Real.exp (56 * M) * C * dist z w) * N := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hNtop]

/-- **Local Lipschitz estimate for `p`-th powers and smooth weights.**  For `ψ ∈ C²` with
`0 < m ≤ Δψ/4 ≤ M`, `f` entire and `|z - w| ≤ 1/2`,
`||f(z)|^p e^{-pψ(z)} - |f(w)|^p e^{-pψ(w)}| ≤ K |z - w| ∫_{D(z,1)} |f|^p e^{-pψ} dm` with
`K = K(M, p)`. -/
theorem exists_rpow_lipschitz_of_contDiff (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ψ : ℂ → ℝ) (m : ℝ), ContDiff ℝ 2 ψ → 0 < m →
      (∀ u, m ≤ BD.paperLap ψ u ∧ BD.paperLap ψ u ≤ M) →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z w : ℂ, dist z w ≤ 1 / 2 →
        ENNReal.ofReal |‖f z‖ ^ p * Real.exp (-p * ψ z) - ‖f w‖ ^ p * Real.exp (-p * ψ w)| ≤
          ENNReal.ofReal (K * dist z w) *
            weightedIntegral ψ p (volume.restrict (ball z 1)) f := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀, hpt⟩ := BD.exists_local_pointwise_bound M (1 / 8) hM (by norm_num)
    (by norm_num)
  obtain ⟨C₁, hC₁, hlip⟩ := exists_local_lipschitz_of_contDiff M hM
  refine ⟨p * C₀ ^ (p - 1) * C₁, by positivity, fun ψ m hψ hm hb f hf z w hzw ↦ ?_⟩
  have hbw := BD.isBoundedLapWeight_of_contDiff hψ hm ((hb 0).1.trans (hb 0).2) hb
  have hq : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hq' : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rcases eq_or_ne z w with rfl | hne
  · simp
  have hKd : ENNReal.ofReal (p * C₀ ^ (p - 1) * C₁ * dist z w) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos (by positivity) (dist_pos.2 hne))).ne'
  rw [weightedIntegral_eq_eLpNorm_rpow hψ.continuous hp0 hf.continuous]
  set N := eLpNorm (fun u ↦ f u * (Real.exp (-ψ u) : ℂ)) (ENNReal.ofReal p)
    (volume.restrict (ball z 1))
  by_cases hNtop : N = ∞
  · rw [hNtop, ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top hKd]
    exact le_top
  have hptu : ∀ u, dist u z ≤ 1 / 2 → ‖f u‖ * Real.exp (-ψ u) ≤ C₀ * N.toReal := fun u hu ↦ by
    have hsub : ball u (1 / 8) ⊆ ball z 1 := fun v hv ↦ by
      rw [mem_ball] at hv ⊢
      linarith [dist_triangle v u z]
    exact le_mul_toReal_of_ofReal_le hC₀.le
      (hpt ψ _ m hbw _ hq hq' u f hf.differentiableOn)
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)) hNtop
  have hlipzw : |‖f z‖ * Real.exp (-ψ z) - ‖f w‖ * Real.exp (-ψ w)| ≤
      C₁ * dist z w * N.toReal :=
    le_mul_toReal_of_ofReal_le (by positivity)
      (hlip ψ m hψ hm hb _ hq hq' z f hf.differentiableOn w
        (by rw [mem_closedBall, dist_comm]; exact hzw)) le_rfl hNtop
  have hreal := abs_rpow_sub_rpow_le_of_le hp (by positivity) (by positivity)
    ENNReal.toReal_nonneg hC₀.le (hptu z (by simp)) (hptu w (by rw [dist_comm]; exact hzw))
    hlipzw
  rw [norm_rpow_mul_exp_eq, norm_rpow_mul_exp_eq]
  calc ENNReal.ofReal |(‖f z‖ * Real.exp (-ψ z)) ^ p - (‖f w‖ * Real.exp (-ψ w)) ^ p|
      ≤ ENNReal.ofReal (p * C₀ ^ (p - 1) * (C₁ * dist z w) * N.toReal ^ p) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (p * C₀ ^ (p - 1) * C₁ * dist z w) * N ^ p := by
        rw [ENNReal.toReal_rpow, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hp0.le hNtop)]

/-! ## Mollification -/

/-- A weight of [OS98] is the pointwise limit of smooth weights `ψ_n ≥ φ` with the same bounds
on the Laplacian.  (Adapted from the private `BD.exists_mollify_seq`.) -/
theorem exists_mollify_seq {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : BD.IsBoundedLapWeight φ μ m M) :
    ∃ ψ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ 2 (ψ n)) ∧
      (∀ n u, m ≤ BD.paperLap (ψ n) u ∧ BD.paperLap (ψ n) u ≤ M) ∧
      (∀ n u, φ u ≤ ψ n u) ∧ ∀ u, Tendsto (fun n ↦ ψ n u) atTop (𝓝 (φ u)) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hex : ∀ n, ∃ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ ∧
      (∀ u, m ≤ BD.paperLap ψ u ∧ BD.paperLap ψ u ≤ M) ∧
      (∀ u, 0 ≤ ψ u - φ u ∧ ψ u - φ u ≤ M * δ n ^ 2) := fun n ↦ by
    obtain ⟨ψ, h1, h2, -, h3, -, -⟩ :=
      BD.exists_smooth_mollification hφ (by positivity : 0 < δ n)
    exact ⟨ψ, h1.of_le (by norm_num), h2, h3⟩
  choose ψ hψ_cd hψ_lap hψ_sub using hex
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨ψ, hψ_cd, hψ_lap, fun n u ↦ by linarith [(hψ_sub n u).1], fun u ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ M * δ n ^ 2) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (hψ_sub n u).1]
    exact (hψ_sub n u).2
  · simpa using tendsto_const_nhds.mul (hδ0.pow 2)

/-! ## The Lemma of p. 563 -/

/-- **Lemma, first inequality** (p. 563): `|f(z)|^p e^{-pφ(z)} ≲ ∫_{D(z,1)} |f|^p e^{-pφ} dm`,
with a constant depending only on `M` and `p`. -/
theorem lemma_pointwise (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ≤
          K * weightedIntegral φ p (volume.restrict (ball z 1)) f := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, -, hpt⟩ := BD.exists_local_pointwise_bound (M / 4) 1 (by positivity) one_pos le_rfl
  refine ⟨C.toNNReal ^ p, fun φ ν m hφ f hf z ↦ ?_⟩
  have hC : ((C.toNNReal ^ p : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal C ^ p := by
    rw [ENNReal.coe_rpow_of_nonneg _ hp0.le]
    rfl
  have h := ENNReal.rpow_le_rpow (hpt φ _ _ hφ.toBD (ENNReal.ofReal p)
    (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top z f hf.differentiableOn) hp0.le
  rwa [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← norm_rpow_mul_exp_eq,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← hC,
    ← weightedIntegral_eq_eLpNorm_rpow hφ.subharmonic.continuous hp0 hf.continuous] at h

/-- **Lemma, second inequality, in Lipschitz form** (pp. 563–564): for `|z - w| ≤ 1/2`,
`||f(z)|^p e^{-pφ(z)} - |f(w)|^p e^{-pφ(w)}| ≲ |z - w| ∫_{D(z,1)} |f|^p e^{-pφ} dm`, with a
constant depending only on `M` and `p`. -/
theorem lemma_lipschitz (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z w : ℂ, dist z w ≤ 1 / 2 →
        ENNReal.ofReal |‖f z‖ ^ p * Real.exp (-p * φ z) - ‖f w‖ ^ p * Real.exp (-p * φ w)| ≤
          K * ENNReal.ofReal (dist z w) * weightedIntegral φ p (volume.restrict (ball z 1)) f := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K', hK', hstep⟩ := exists_rpow_lipschitz_of_contDiff (M / 4) p (by positivity) hp
  refine ⟨K'.toNNReal, fun φ ν m hφ f hf z w hzw ↦ ?_⟩
  have hbd := hφ.toBD
  obtain ⟨ψ, hψ, hψb, hψge, hψlim⟩ := exists_mollify_seq hbd
  have hKeq : (K'.toNNReal : ℝ≥0∞) * ENNReal.ofReal (dist z w) =
      ENNReal.ofReal (K' * dist z w) := by
    rw [ENNReal.ofReal_mul hK'.le]
    rfl
  rw [hKeq]
  have hn : ∀ n, ENNReal.ofReal
      |‖f z‖ ^ p * Real.exp (-p * ψ n z) - ‖f w‖ ^ p * Real.exp (-p * ψ n w)| ≤
      ENNReal.ofReal (K' * dist z w) * weightedIntegral φ p (volume.restrict (ball z 1)) f :=
    fun n ↦ (hstep (ψ n) (m / 4) (hψ n) hbd.hm (hψb n) f hf z w hzw).trans
      (mul_le_mul_right (weightedIntegral_anti_weight (hψge n) hp0.le _ f) _)
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal
      |‖f z‖ ^ p * Real.exp (-p * ψ n z) - ‖f w‖ ^ p * Real.exp (-p * ψ n w)|) atTop
      (𝓝 (ENNReal.ofReal
        |‖f z‖ ^ p * Real.exp (-p * φ z) - ‖f w‖ ^ p * Real.exp (-p * φ w)|)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (((tendsto_const_nhds.mul (tendsto_const_nhds.mul (hψlim z)).rexp).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hψlim w)).rexp)).abs)
  exact le_of_tendsto hlim (Eventually.of_forall hn)

/-- **Lemma, second inequality** (p. 563):
`|∇(|f|^p e^{-pφ})(z)| ≲ ∫_{D(z,1)} |f|^p e^{-pφ} dm`.  The paper assumes `f(z) ≠ 0`, which makes
`|f|^p e^{-pφ}` differentiable at `z` when `φ` is; where the function is not differentiable,
`fderiv` is `0` and the inequality is trivial, so no hypothesis is needed. -/
theorem lemma_grad (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal ‖fderiv ℝ (fun w ↦ ‖f w‖ ^ p * Real.exp (-p * φ w)) z‖ ≤
          K * weightedIntegral φ p (volume.restrict (ball z 1)) f := by
  obtain ⟨K, hK⟩ := lemma_lipschitz M p hM hp
  refine ⟨K + 1, fun φ ν m hφ f hf z ↦ ?_⟩
  set I := weightedIntegral φ p (volume.restrict (ball z 1)) f
  set G : ℂ → ℝ := fun w ↦ ‖f w‖ ^ p * Real.exp (-p * φ w)
  by_cases hItop : I = ∞
  · rw [hItop, ENNReal.mul_top (by simp)]
    exact le_top
  by_cases hd : DifferentiableAt ℝ G z
  swap
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp
  have hlip : ∀ᶠ w in 𝓝 z, ‖G w - G z‖ ≤ K * I.toReal * ‖w - z‖ := by
    filter_upwards [ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    have h := hK φ ν m hφ f hf z w (by rw [dist_comm]; exact (mem_ball.1 hw).le)
    have h2 : ENNReal.ofReal |G z - G w| ≤ ENNReal.ofReal (K * dist z w * I.toReal) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal hItop, ENNReal.ofReal_coe_nnreal]
      exact h
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    rw [Real.norm_eq_abs, abs_sub_comm, ← dist_eq_norm, dist_comm w z]
    linarith
  have hle := hd.hasFDerivAt.le_of_lip' (by positivity) hlip
  calc ENNReal.ofReal ‖fderiv ℝ G z‖ ≤ ENNReal.ofReal (K * I.toReal) :=
        ENNReal.ofReal_le_ofReal hle
    _ = K * I := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_toReal hItop]
    _ ≤ ((K + 1 : ℝ≥0) : ℝ≥0∞) * I := by
        gcongr
        exact le_self_add

end SM
