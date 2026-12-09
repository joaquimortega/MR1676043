# M02 — `LocalEstimates.lean`: the Lemma of p. 563

**Paper pages.** p. 562 (last paragraph: "…the following lemma … which is proved in [OS98]"),
p. 563 (the Lemma), p. 564 (the estimate "if `|z − w| ≤ r < 1/2` then …" used in the
discretization).

**Depends on.**

* M00 `Defs.lean`: `SM.weightedIntegral`, `SM.IsBoundedLapWeight`.
* M01 `Bridge.lean`: `SM.IsBoundedLapWeight.toBD`, `SM.norm_rpow_mul_exp_eq`,
  `SM.weightedIntegral_eq_eLpNorm_rpow`, `SM.weightedIntegral_anti_weight`.
* `BD` (vendored, public declarations only): `BD.exists_local_pointwise_bound`
  (`BeurlingDensity/LocalEstimates.lean`), `BD.exists_local_holo_approx_deriv`
  (`BeurlingDensity/LocalEstimates/HoloApproxAux.lean`), `BD.exists_smooth_mollification`,
  `BD.isBoundedLapWeight_of_contDiff` (`BeurlingDensity/Regularization.lean`), `BD.paperLap`.

**Provides.** `SM.lemma_pointwise`, `SM.lemma_lipschitz`, `SM.lemma_grad` (pinned, README §4).
The helpers are internal to the module; `SM.abs_rpow_sub_rpow_le`, `SM.abs_exp_sub_exp_le` and
`SM.le_mul_toReal_of_ofReal_le` are general and may be reused.

**Status.** Every declaration of the file is fully proved (no `sorry`). The proofs below are
therefore summaries; the full details are in the Lean file.

## 0. Overview

`F = |f|^p e^{-pφ}`, `1 ≤ p < ∞`, `f` entire, `(φ, ν)` a weight with `m·dm ≤ ν ≤ M·dm`
(`ν = Δφ`, standard Laplacian). Three statements, with constants depending only on `M` and `p`
(not on `m`, `φ`, `f`, `z`, `w`):

1. `lemma_pointwise`: `F(z) ≤ K ∫_{D(z,1)} F dm`.
2. `lemma_lipschitz`: `|F(z) − F(w)| ≤ K |z − w| ∫_{D(z,1)} F dm` for `|z − w| ≤ 1/2`.
3. `lemma_grad`: `‖fderiv ℝ F z‖ ≤ K ∫_{D(z,1)} F dm` (Lean's `fderiv`, which is `0` where `F`
   is not differentiable).

The right-hand sides are `ℝ≥0∞`-valued (`weightedIntegral φ p (volume.restrict (ball z 1)) f`);
for `f` entire and `φ` continuous they are finite, but this is not needed: the case `∞` is
handled inside the proofs.

Differences with the paper (NOTEBOOK candidates, §16):

* The paper quotes the Lemma from [OS98]. There (Lemma 1; `BD.lemma1_pointwise`,
  `BD.lemma1_grad`) the right-hand sides are the global norms. The local form is what this paper
  needs (it integrates the right-hand side against `μ`), and it requires a proof with all the
  auxiliary discs inside `D(z,1)`.
* The paper deduces the Lipschitz estimate of p. 564 from the gradient estimate. Here the
  Lipschitz estimate is the primary statement (it needs neither `f ≠ 0` nor the differentiability
  of `φ`) and the gradient estimate is its corollary.

**Route.** `BD` works with `paperLap ψ = Δψ/4`, norms (not `p`-th powers) and exponents in
`ℝ≥0∞`. Write `M' = M/4`.

* (a) Smooth weight `ψ ∈ C²`, `0 < m' ≤ paperLap ψ ≤ M'` on `ℂ`, first powers:
  `exists_local_lipschitz_of_contDiff` (§9). Adapted from the private
  `BD.local_contDiff_lipschitz`, whose discs are `D̄(a,1) ⊂ D̄(a,3/2) ⊂ D(a,2) ⊂ D(a,3)`; here
  they are `D̄(z,1/2) ⊂ D̄(z,3/4) ⊂ D(z,7/8) ⊂ D(z,1)`. The private mean-value lemma of `BD` for
  `f e^{-h}` is not available, so the bound of `f e^{-h}` is obtained from the public
  `BD.exists_local_pointwise_bound` applied to the weight `ψ` itself (a smooth `ψ` with two-sided
  bounds on `paperLap ψ` is a `BD` weight by `BD.isBoundedLapWeight_of_contDiff`), written as
  `|f e^{-h}| = |f| e^{-ψ} · e^{ψ − Re h}`.
* (b) `p`-th powers for smooth weights: `exists_rpow_lipschitz_of_contDiff` (§10), with
  `|a^p − b^p| ≤ p max(a,b)^{p−1} |a − b|`.
* (c) General weights: mollify, `ψ_n → φ` pointwise with `ψ_n ≥ φ` (§11). Since `ψ_n ≥ φ`, the
  right-hand side for `ψ_n` is at most the right-hand side for `φ`, so only the left-hand side
  needs a limit (§13).

**Radii.** Holomorphic approximation on `D(z, R)`, `R = 7/8 < R' = 1`; Cauchy estimate with radius
`ρ = 1/4` at the points of `D̄(z, 1/2)`: `1/2 + 1/4 = 3/4 < 7/8`; pointwise bound with radius
`1/8` at the points of `D̄(z, 3/4)`: `3/4 + 1/8 = 7/8 ≤ 1`.

Throughout, `ofReal` is `ENNReal.ofReal`.

## 1. `SM.abs_exp_sub_exp_le` — proved

`|e^a − e^b| ≤ e^U |a − b|` for `a, b ≤ U`: for `a ≤ b`,
`e^b − e^a = e^b (1 − e^{a−b}) ≤ e^b (b − a)` by `Real.add_one_le_exp`.

## 2. `SM.abs_rpow_sub_rpow_le` — proved

`|x^r − y^r| ≤ r max(x,y)^{r−1} |x − y|` for `x, y ≥ 0`, `r ≥ 1`: mean value inequality for
`t ↦ t^r` on `[x, y]` (`Real.hasDerivAt_rpow_const`). Adapted from the private
`BD.abs_rpow_sub_rpow_le`.

## 3. `SM.abs_rpow_sub_rpow_le_of_le` — proved

If `0 ≤ a, b ≤ C B`, `|a − b| ≤ L B`, `q ≥ 1`:
`|a^q − b^q| ≤ q max(a,b)^{q−1} |a − b| ≤ q (C B)^{q−1} L B = q C^{q−1} L B^q`.

## 4. `SM.le_mul_toReal_of_ofReal_le` — proved

`ofReal x ≤ ofReal C * N'`, `N' ≤ N < ∞`, `C ≥ 0` ⟹ `x ≤ C * N.toReal`.

## 5. `SM.abs_norm_mul_exp_sub_le` — proved

If `‖F z‖ ≤ B`, `‖F z − F w‖ ≤ L d`, `|α z − α w| ≤ A d`, `−α z ≤ U`, `−α w ≤ U`, then
`|‖F z‖ e^{-α z} − ‖F w‖ e^{-α w}| ≤ (L + B A) e^U d`. Proof:
`‖F z‖ e^{-αz} − ‖F w‖ e^{-αw} = (‖F z‖ − ‖F w‖) e^{-αw} + ‖F z‖ (e^{-αz} − e^{-αw})`; the first
term is at most `‖F z − F w‖ e^U ≤ L d e^U` (`abs_norm_sub_norm_le`), the second at most
`B e^U |αz − αw| ≤ B e^U A d` (§1).

## 6. `SM.norm_mul_cexp_neg_le` — proved

`‖f ζ e^{-h ζ}‖ = ‖f ζ‖ e^{-ψ ζ} · e^{ψ ζ − Re h ζ} ≤ P e^{D + ψ z}` when `‖f ζ‖ e^{-ψ ζ} ≤ P` and
`|ψ ζ − ψ z − Re h ζ| ≤ D`.

## 7. `SM.norm_sub_le_of_norm_le_closedBall` — proved

Cauchy estimate (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) on the discs
`D̄(u, R₂ − R₁) ⊆ D̄(a, R₂)`, `u ∈ D̄(a, R₁)`, then the mean value inequality on the convex set
`D̄(a, R₁)` (`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`). Adapted from the private
`BD.diff_le_of_norm_le_closedBall`.

## 8. `SM.abs_sub_le_of_holo_approx` — proved

The deterministic core. Data: `ψ` real-differentiable; `f, h` holomorphic on `D(z, 7/8)`;
`|ψ u − ψ z − Re h u| ≤ D` and `‖fderiv ℝ (ψ − Re h) u‖ ≤ A` for `u ∈ D(z, 7/8)`;
`‖f ζ‖ e^{-ψ ζ} ≤ P` for `ζ ∈ D̄(z, 3/4)`; `w ∈ D̄(z, 1/2)`. Claim:
`|‖f z‖ e^{-ψ z} − ‖f w‖ e^{-ψ w}| ≤ (4 + A) e^{2D} P |z − w|`.

Proof. Put `F = f e^{-h}` (holomorphic on `D(z, 7/8)`) and `α = ψ − Re h`, so that
`‖f u‖ e^{-ψ u} = ‖F u‖ e^{-α u}` for all `u`.

1. For `ζ ∈ D̄(z, 3/4)`: `‖F ζ‖ ≤ B_F := P e^{D + ψ z}` (§6).
2. §7 with `R₁ = 1/2`, `R₂ = 3/4`, `R₃ = 7/8`: `‖F z − F w‖ ≤ B_F/(1/4) · |z − w| = 4 B_F |z − w|`.
3. `α` is real-differentiable at each point of `D̄(z, 1/2)` with `‖fderiv ℝ α u‖ ≤ A`; the mean
   value inequality on the convex set `D̄(z, 1/2)` gives `|α z − α w| ≤ A |z − w|`.
4. For `u ∈ D(z, 7/8)`: `−α u ≤ U := D − ψ z`.
5. §5 with `B = B_F`, `L = 4 B_F`, `d = |z − w|`:
   `… ≤ (4 B_F + B_F A) e^{D − ψ z} d = (4 + A) e^{2D} P d`.

## 9. `SM.exists_local_lipschitz_of_contDiff` — proved

Statement: for `M > 0` there is `C₁ > 0` such that for all `ψ ∈ C²` with
`0 < m ≤ paperLap ψ ≤ M` on `ℂ`, all `1 ≤ q < ∞`, `z`, `f` holomorphic on `D(z, 1)`,
`w ∈ D̄(z, 1/2)`:
`ofReal |‖f z‖ e^{-ψ z} − ‖f w‖ e^{-ψ w}| ≤ ofReal (C₁ |z − w|) · ‖f e^{-ψ}‖_{L^q(D(z,1))}`.

Proof. `C_pt` := the constant of `BD.exists_local_pointwise_bound M (1/8)`;
`C₁ := (4 + 16 M) e^{56 M} C_pt`.

1. `ψ` is a `BD` weight: `BD.isBoundedLapWeight_of_contDiff hψ hm _ hb`; and `|paperLap ψ| ≤ M`.
2. `BD.exists_local_holo_approx_deriv` with `a = z`, `R = 7/8`, `R' = 1` gives `h` holomorphic on
   `D(z, 7/8)` with `|ψ u − ψ z − Re h u| ≤ 32·M·(7/8)·1 = 28 M` and
   `‖fderiv ℝ (ψ − Re h) u‖ ≤ 16·M·1` on `D(z, 7/8)`.
3. `N := ‖f e^{-ψ}‖_{L^q(D(z,1))}`. If `w = z` the left side is `0`. If `N = ∞` the right side is
   `∞` (`ofReal (C₁ |z − w|) ≠ 0`). Otherwise `B := N.toReal`.
4. For `ζ ∈ D̄(z, 3/4)`: `D(ζ, 1/8) ⊆ D(z, 1)`, so the pointwise bound at `ζ` (radius `1/8`),
   monotonicity of `eLpNorm` in the measure (`eLpNorm_mono_measure`, `Measure.restrict_mono`) and
   §4 give `‖f ζ‖ e^{-ψ ζ} ≤ C_pt B`.
5. §8 with `P = C_pt B`, `D = 28 M`, `A = 16 M`:
   `|…| ≤ (4 + 16 M) e^{56 M} C_pt B |z − w| = C₁ |z − w| B`; convert with
   `ENNReal.ofReal_mul`, `ENNReal.ofReal_toReal`.

## 10. `SM.exists_rpow_lipschitz_of_contDiff` — proved

Statement: for `M > 0`, `p ≥ 1` there is `K > 0` such that for all `ψ ∈ C²` with
`0 < m ≤ paperLap ψ ≤ M`, `f` entire, `|z − w| ≤ 1/2`:
`ofReal |‖f z‖^p e^{-pψ z} − ‖f w‖^p e^{-pψ w}| ≤ ofReal (K |z − w|) ·
weightedIntegral ψ p (volume.restrict (ball z 1)) f`.

Proof. `C₀` := the constant of `BD.exists_local_pointwise_bound M (1/8)`, `C₁` from §9,
`K := p C₀^{p−1} C₁`. Let `q = ofReal p`, `W` the weighted integral,
`N = ‖f e^{-ψ}‖_{L^q(D(z,1))}`, so `W = N^p` (`SM.weightedIntegral_eq_eLpNorm_rpow`).

1. If `z = w`: left side `0`. If `N = ∞`: `W = ∞` and the right side is `∞`. Otherwise
   `B := N.toReal`, and `B^p = (N^p).toReal` (`ENNReal.toReal_rpow`).
2. `a := ‖f z‖ e^{-ψ z} ≤ C₀ B` and `b := ‖f w‖ e^{-ψ w} ≤ C₀ B`: pointwise bound with radius
   `1/8` at `z` and at `w` (`D(w, 1/8) ⊆ D(z, 1)` because `|z − w| ≤ 1/2`), and §4.
3. `|a − b| ≤ C₁ |z − w| B`: §9 and §4.
4. §3 with `L = C₁ |z − w|`: `|a^p − b^p| ≤ p C₀^{p−1} C₁ |z − w| B^p`; and
   `‖f u‖^p e^{-pψ u} = (‖f u‖ e^{-ψ u})^p` (`SM.norm_rpow_mul_exp_eq`).

## 11. `SM.exists_mollify_seq` — proved

`δ_n = 1/(n+1)`; `BD.exists_smooth_mollification hφ (δ := δ_n)` gives `ψ_n ∈ C^∞` with
`m ≤ paperLap ψ_n ≤ M` and `0 ≤ ψ_n − φ ≤ M δ_n²`; `choose`; `ψ_n u → φ u` by `squeeze_zero`.
Adapted from the private `BD.exists_mollify_seq`.

## 12. `SM.lemma_pointwise` (pinned) — proved

`C` := the constant of `BD.exists_local_pointwise_bound (M/4) 1`; `K := (C.toNNReal)^p`. For a
weight `(φ, ν, m, M)`: `hφ.toBD` is a `BD` weight with upper bound `M/4`, so
`ofReal (‖f z‖ e^{-φ z}) ≤ ofReal C · ‖f e^{-φ}‖_{L^{ofReal p}(D(z,1))}`. Raise to the power `p`
(`ENNReal.rpow_le_rpow`) and use `ofReal (a)^p = ofReal (a^p)`, `SM.norm_rpow_mul_exp_eq`,
`ENNReal.mul_rpow_of_nonneg`, `SM.weightedIntegral_eq_eLpNorm_rpow`.

## 13. `SM.lemma_lipschitz` (pinned) — proved

`K'` := the constant of §10 for `(M/4, p)`; `K := K'.toNNReal`. Given the weight `(φ, ν, m, M)`,
`f`, `z`, `w`: let `ψ_n` be the mollifications (§11) of the `BD` weight `hφ.toBD`. For each `n`,
§10 for `ψ_n` (lower bound `m/4`) and `SM.weightedIntegral_anti_weight` (`ψ_n ≥ φ`) give
`ofReal |‖f z‖^p e^{-pψ_n z} − ‖f w‖^p e^{-pψ_n w}| ≤ ofReal (K' |z − w|) · W_φ`.
The left side tends to `ofReal |F(z) − F(w)|` (`ψ_n z → φ z`, `ψ_n w → φ w`, continuity of `exp`
and of `ENNReal.ofReal`); `le_of_tendsto`. Finally `ofReal (K' d) = K · ofReal d`
(`ENNReal.ofReal_mul`).

## 14. `SM.lemma_grad` (pinned) — proved

`K_L` := the constant of §13; `K := K_L + 1`. Let `I` be the right-hand integral and
`G = fun w ↦ ‖f w‖^p e^{-pφ w}`.

* If `I = ∞`: the right side is `(K_L + 1) · ∞ = ∞`.
* If `G` is not differentiable at `z`: `fderiv ℝ G z = 0` (`fderiv_zero_of_not_differentiableAt`).
* Otherwise, for `w ∈ D(z, 1/2)`, §13 gives `|G w − G z| ≤ K_L I.toReal ‖w − z‖`, hence
  `‖fderiv ℝ G z‖ ≤ K_L I.toReal` by `HasFDerivAt.le_of_lip'`.

## 15. Lean statements

Verbatim from `SamplingMeasures/LocalEstimates.lean` (`namespace SM`;
`open MeasureTheory Metric Set Filter`; `open scoped ENNReal NNReal Topology`).

```lean
/-! ## Real-variable inequalities -/

/-- `|e^a - e^b| ≤ e^U |a - b|` for `a, b ≤ U`. -/
theorem abs_exp_sub_exp_le {a b U : ℝ} (ha : a ≤ U) (hb : b ≤ U) :
    |Real.exp a - Real.exp b| ≤ Real.exp U * |a - b|

/-- `|x^r - y^r| ≤ r max(x, y)^{r-1} |x - y|` for `x, y ≥ 0` and `r ≥ 1`. -/
theorem abs_rpow_sub_rpow_le {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 1 ≤ r) :
    |x ^ r - y ^ r| ≤ r * max x y ^ (r - 1) * |x - y|

/-- `|a^q - b^q| ≤ q C^{q-1} L B^q` from `0 ≤ a, b ≤ C B` and `|a - b| ≤ L B` (`q ≥ 1`). -/
theorem abs_rpow_sub_rpow_le_of_le {a b B C L q : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (haC : a ≤ C * B) (hbC : b ≤ C * B) (hab : |a - b| ≤ L * B) :
    |a ^ q - b ^ q| ≤ q * C ^ (q - 1) * L * B ^ q

/-- Passing from an `ℝ≥0∞` inequality `ofReal x ≤ ofReal C * N'` with `N' ≤ N < ∞` to the real
inequality `x ≤ C * N.toReal`. -/
theorem le_mul_toReal_of_ofReal_le {x C : ℝ} {N N' : ℝ≥0∞} (hC : 0 ≤ C)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal C * N') (hN' : N' ≤ N) (hN : N ≠ ∞) :
    x ≤ C * N.toReal

/-- Lipschitz bound for `‖F‖ e^{-α}` from Lipschitz bounds on `F` and `α`. -/
theorem abs_norm_mul_exp_sub_le {F : ℂ → ℂ} {α : ℂ → ℝ} {z w : ℂ} {B L A U d : ℝ}
    (hFz : ‖F z‖ ≤ B) (hF : ‖F z - F w‖ ≤ L * d) (hα : |α z - α w| ≤ A * d)
    (hUz : -α z ≤ U) (hUw : -α w ≤ U) :
    |‖F z‖ * Real.exp (-α z) - ‖F w‖ * Real.exp (-α w)| ≤ (L + B * A) * Real.exp U * d

/-- `|f e^{-h}| ≤ P e^{D + ψ(z)}` at a point `ζ` where `|f| e^{-ψ} ≤ P` and
`|ψ(ζ) - ψ(z) - Re h(ζ)| ≤ D`. -/
theorem norm_mul_cexp_neg_le {f h : ℂ → ℂ} {ψ : ℂ → ℝ} {z ζ : ℂ} {P D : ℝ}
    (hP : ‖f ζ‖ * Real.exp (-ψ ζ) ≤ P) (hD : |ψ ζ - ψ z - (h ζ).re| ≤ D) :
    ‖f ζ * Complex.exp (-h ζ)‖ ≤ P * Real.exp (D + ψ z)

/-! ## Complex-variable tools -/

/-- Cauchy's estimate and the mean value inequality: a holomorphic function on `ball a R₃` bounded
by `B` on `closedBall a R₂` (`R₁ < R₂ < R₃`) is `B / (R₂ - R₁)`-Lipschitz on `closedBall a R₁`.
(Adapted from the private `BD.diff_le_of_norm_le_closedBall`.) -/
theorem norm_sub_le_of_norm_le_closedBall {F : ℂ → ℂ} {a : ℂ} {R₁ R₂ R₃ B : ℝ}
    (hr : 0 < R₂ - R₁) (hR₂₃ : R₂ < R₃) (hF : DifferentiableOn ℂ F (ball a R₃))
    (hB : ∀ ζ ∈ closedBall a R₂, ‖F ζ‖ ≤ B)
    {w z : ℂ} (hw : w ∈ closedBall a R₁) (hz : z ∈ closedBall a R₁) :
    ‖F w - F z‖ ≤ B / (R₂ - R₁) * dist w z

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
      (4 + A) * Real.exp (2 * D) * P * dist z w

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
              eLpNorm (fun u ↦ f u * (Real.exp (-ψ u) : ℂ)) q (volume.restrict (ball z 1))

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
            weightedIntegral ψ p (volume.restrict (ball z 1)) f

/-! ## Mollification -/

/-- A weight of [OS98] is the pointwise limit of smooth weights `ψ_n ≥ φ` with the same bounds
on the Laplacian.  (Adapted from the private `BD.exists_mollify_seq`.) -/
theorem exists_mollify_seq {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : BD.IsBoundedLapWeight φ μ m M) :
    ∃ ψ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ 2 (ψ n)) ∧
      (∀ n u, m ≤ BD.paperLap (ψ n) u ∧ BD.paperLap (ψ n) u ≤ M) ∧
      (∀ n u, φ u ≤ ψ n u) ∧ ∀ u, Tendsto (fun n ↦ ψ n u) atTop (𝓝 (φ u))

/-! ## The Lemma of p. 563 -/

/-- **Lemma, first inequality** (p. 563): `|f(z)|^p e^{-pφ(z)} ≲ ∫_{D(z,1)} |f|^p e^{-pφ} dm`,
with a constant depending only on `M` and `p`. -/
theorem lemma_pointwise (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ≤
          K * weightedIntegral φ p (volume.restrict (ball z 1)) f

/-- **Lemma, second inequality, in Lipschitz form** (pp. 563–564): for `|z - w| ≤ 1/2`,
`||f(z)|^p e^{-pφ(z)} - |f(w)|^p e^{-pφ(w)}| ≲ |z - w| ∫_{D(z,1)} |f|^p e^{-pφ} dm`, with a
constant depending only on `M` and `p`. -/
theorem lemma_lipschitz (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z w : ℂ, dist z w ≤ 1 / 2 →
        ENNReal.ofReal |‖f z‖ ^ p * Real.exp (-p * φ z) - ‖f w‖ ^ p * Real.exp (-p * φ w)| ≤
          K * ENNReal.ofReal (dist z w) * weightedIntegral φ p (volume.restrict (ball z 1)) f

/-- **Lemma, second inequality** (p. 563):
`|∇(|f|^p e^{-pφ})(z)| ≲ ∫_{D(z,1)} |f|^p e^{-pφ} dm`.  The paper assumes `f(z) ≠ 0`, which makes
`|f|^p e^{-pφ}` differentiable at `z` when `φ` is; where the function is not differentiable,
`fderiv` is `0` and the inequality is trivial, so no hypothesis is needed. -/
theorem lemma_grad (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal ‖fderiv ℝ (fun w ↦ ‖f w‖ ^ p * Real.exp (-p * φ w)) z‖ ≤
          K * weightedIntegral φ p (volume.restrict (ball z 1)) f
```

## 16. NOTEBOOK candidates

All checked against the printed PDF (journal pp. 562–564).

1. **(pp. 562–563, the Lemma "which is proved in [OS98]"; refines N-03.)** Printed (p. 563):
   "If `f` belongs to `𝓕^p_φ`, then `|f(z)|^p e^{-pφ(z)} ≲ ∫_{D(z,1)} |f(w)|^p e^{-pφ(w)} dm(w)`,
   `|∇(|f|^p e^{-pφ})(z)| ≲ ∫_{D(z,1)} |f(w)|^p e^{-pφ(w)} dm(w)` provided `f(z) ≠ 0`." Lemma 1 of
   [OS98] (formalized as `BD.lemma1_pointwise`, `BD.lemma1_grad`) has the *global* norms on the
   right: `|f(z)| e^{-φ(z)} ≲ ‖f‖_{φ,p}` and `|∇(|f|^r e^{-rφ})(z)| ≲ ‖f‖^r_{φ,p}`. The local
   statement is not in [OS98]; it follows from the *proof* given there once the radii are
   rearranged. According to the NOTEBOOK of the formalization of [OS98]
   (`MR1655834/NOTEBOOK.md`, entry N-04, items 3 and 6), the printed proof approximates
   `φ − φ(z)` by `Re h` on a disc around `z` and applies Cauchy's inequality to `f e^{-h}` on the
   circle `|w − z| = 1`, bounding `|f(w)| e^{-φ(w)}` there by the global norm; a pointwise bound
   at a point `w` of that circle by a local integral involves a disc around `w`, which is not
   inside `D(z,1)`. To have `D(z,1)` on the right one must nest
   `D̄(z,1/2) ⊂ D̄(z,3/4) ⊂ D(z,7/8) ⊂ D(z,1)` (pointwise bounds on discs of radius `1/8`, Cauchy
   estimates on circles of radius `1/4`). Correction: "which follows from the proof of Lemma 1 of
   [OS98]". Formal proof: §§8–13.
2. **(p. 563, the Lemma: constants and hypotheses.)** (a) The implicit constants depend only on
   `M` and `p` (not on `m`, `φ`, `f`, `z`); this uniformity is what is used when the estimates
   are integrated against `μ` (pp. 563–565), and is recorded in the quantifier order of the Lean
   statements. (b) "`f` belongs to `𝓕^p_φ`" is not needed: the estimates are local and hold for
   every `f` holomorphic near `D̄(z,1)` (Lean: `f` entire). (c) The gradient estimate
   presupposes that `φ` is differentiable at `z`. This is true under `m ≤ Δφ ≤ M` (then
   `φ ∈ C^{1,α}`), but it is not said; the Lean statement uses `fderiv`, which is `0` at points
   of non-differentiability, so no hypothesis is needed. (d) For `p > 1` the proviso `f(z) ≠ 0`
   is superfluous: at a zero `z` of `f`, `F(w) = O(|w − z|^p) = o(|w − z|)`, so `F` is
   differentiable at `z` with `∇F(z) = 0`. For `p = 1` it is needed exactly at the simple zeros
   of `f`, where `|f|` has a conical point and `F` is not differentiable.
3. **(p. 564, "We know that if `|z − w| ≤ r < 1/2` then
   `||f(z)|^p e^{-pφ(z)} − |f(w)|^p e^{-pφ(w)}| ≲ r ∫_{D(z,1)} |f(x)|^p e^{-pφ(x)} dm(x)`, because
   of the inequality for the gradient in the lemma"; this is N-04.)** The stated reason does not
   give the stated inequality: (a) integrating the gradient estimate along the segment `[z,w]`
   gives `|F(z) − F(w)| ≤ |z − w| sup_{ζ ∈ [z,w]} |∇F(ζ)| ≲ r sup_ζ ∫_{D(ζ,1)} F`, and the discs
   `D(ζ,1)` are not contained in `D(z,1)`, only in `D(z, 1 + r) ⊂ D(z, 3/2)`; (b) the gradient
   estimate is only available where `f ≠ 0`, and for `p = 1` the function `F` is not
   differentiable at the zeros of `f` on the segment, so the integration needs an extra argument
   (finitely many zeros on the segment unless `f ≡ 0`, and `F` continuous). The printed
   inequality is nevertheless *true*: `lemma_lipschitz` proves it directly (with `|z − w|` in
   place of `r`, for `|z − w| ≤ 1/2`), without passing through the gradient. (The weaker form
   with `D(z,3/2)` would also suffice for pp. 564–565, since `sup_z μ(D(z,3/2)) ≲ C`.)
4. **(p. 563, "Because of the inequality on the gradient in the lemma, the function
   `|f_n|^p e^{-pφ}` is close to 1 in an ε neighborhood of `z_n`".)** Same remark: what is used
   is the Lipschitz form, `|F(w) − F(z_n)| ≤ K |w − z_n| ‖f_n‖^p_{φ,p}` for `|w − z_n| ≤ ε ≤ 1/2`
   (`lemma_lipschitz` and `weightedIntegral_restrict_le`), which gives `F ≥ 1/2` on
   `D(z_n, ε)` as soon as `K ε sup_n ‖f_n‖^p_{φ,p} ≤ 1/2`; so `ε` is a fixed small number in the
   argument. (Page of M03; recorded here because the tool is `lemma_lipschitz`.)

## 17. Requests

None. (README §4, notes to M02: accurate. The only issue found in README §4 concerns M01's
`memFock_iff_bd`; see `blueprint/M01_Bridge.md`, Requests.)
