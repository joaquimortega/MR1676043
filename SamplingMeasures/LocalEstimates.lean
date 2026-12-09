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

See `blueprint/M02_LocalEstimates.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-- **Lemma, first inequality** (p. 563): `|f(z)|^p e^{-pφ(z)} ≲ ∫_{D(z,1)} |f|^p e^{-pφ} dm`,
with a constant depending only on `M` and `p`. -/
theorem lemma_pointwise (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ≤
          K * weightedIntegral φ p (volume.restrict (ball z 1)) f := by
  sorry

/-- **Lemma, second inequality, in Lipschitz form** (pp. 563–564): for `|z - w| ≤ 1/2`,
`||f(z)|^p e^{-pφ(z)} - |f(w)|^p e^{-pφ(w)}| ≲ |z - w| ∫_{D(z,1)} |f|^p e^{-pφ} dm`, with a
constant depending only on `M` and `p`. -/
theorem lemma_lipschitz (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z w : ℂ, dist z w ≤ 1 / 2 →
        ENNReal.ofReal |‖f z‖ ^ p * Real.exp (-p * φ z) - ‖f w‖ ^ p * Real.exp (-p * φ w)| ≤
          K * ENNReal.ofReal (dist z w) * weightedIntegral φ p (volume.restrict (ball z 1)) f := by
  sorry

/-- **Lemma, second inequality** (p. 563):
`|∇(|f|^p e^{-pφ})(z)| ≲ ∫_{D(z,1)} |f|^p e^{-pφ} dm`.  The paper assumes `f(z) ≠ 0`, which makes
`|f|^p e^{-pφ}` differentiable at `z` when `φ` is; where the function is not differentiable,
`fderiv` is `0` and the inequality is trivial, so no hypothesis is needed. -/
theorem lemma_grad (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal ‖fderiv ℝ (fun w ↦ ‖f w‖ ^ p * Real.exp (-p * φ w)) z‖ ≤
          K * weightedIntegral φ p (volume.restrict (ball z 1)) f := by
  sorry

end SM
