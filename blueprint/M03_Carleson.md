# M03 — `Carleson.lean`: the Fubini bound and the Carleson measures of `𝓕^p_φ`

**Paper pages.** p. 563, from "The first condition `μ(D) ≤ C` for all disks of radius 1 is
equivalent to the Carleson inequality" to "From now on, we will assume that the measure `μ` that
we are considering satisfies `μ(D(z,1)) ≤ C`"; and the use of the Carleson constant on p. 564
("`μ₂` is a Carleson measure with a Carleson constant that goes to `0` as `δ → 0`").

**Depends on.**

* M00 `Defs.lean`: `weightedIntegral`, `MemFock`, `IsCarlesonMeasure`, `IsBoundedLapWeight`.
* M01 `Bridge.lean`: `exists_peak`, `measurable_ofReal_norm_rpow_mul_exp`,
  `weightedIntegral_restrict_le`, `IsBoundedLapWeight.M_pos`.
* M02 `LocalEstimates.lean`: `lemma_pointwise`, `lemma_lipschitz`.

**Provides** (everything is in `namespace SM`).

* Pinned (README §4): `lintegral_setLIntegral_ball_le`, `weightedIntegral_le_of_ball_le`,
  `isCarlesonMeasure_iff`.
* `weightedIntegral_restrict_le_of_inter_ball_le` — the Carleson inequality for a restriction
  `μ|_A` with constant `K · sup_z μ(A ∩ D(z,1))` (used by M04–M06, M08 for the light squares).
* `measure_ball_le_of_carleson` — quantitative necessity: Carleson constant `K₀` ⟹
  `μ(D(z,1)) ≤ K K₀`.
* `exists_peak_ge_half` — peak functions are `≥ 1/2` on a disc of fixed radius.
* `exists_finset_ball_subset_biUnion` — a unit disc is covered by a fixed finite number of
  translated discs of radius `ρ`.
* `weightedIntegral_le_restrict_add_compl` — splitting `∫ F dμ` along an arbitrary set
  (inequality; the equality for measurable sets is `weightedIntegral_restrict_add_compl` of M01).

**Status.** Every declaration of the file is **fully proved** (no `sorry`); the file builds with
no warning.

## 0. Overview

Throughout, `F = |f|^p e^{-pφ}`, written `fun z ↦ ‖f z‖ ^ p * Real.exp (-p * φ z)`, and
`‖f‖^p = weightedIntegral φ p volume f = ∫ F dm`.

The paper proves on p. 563 that `sup_z μ(D(z,1)) < ∞` is equivalent to the Carleson inequality
`∫ F dμ ≲ ‖f‖^p`:

* *sufficiency*: the first inequality of the Lemma and Fubini give
  `∫ F dμ ≤ K ∫ (∫_{D(z,1)} F dm) dμ(z) ≤ K C ‖f‖^p`, `C = sup_z μ(D(z,1))`;
* *necessity*: by contradiction, with peak functions and the gradient inequality of the Lemma.

The formalization follows this route. Differences:

1. **Sufficiency** is the paper's computation; the Fubini step is isolated as
   `lintegral_setLIntegral_ball_le`, which holds for an arbitrary measure `μ` and for `C = ∞`
   (no `σ`-finiteness hypothesis: it is derived when `C < ∞`). The constant is `K C` with `K`
   depending only on `M` and `p`, and the statement is for every entire `f`.
2. **Necessity** is written directly and quantitatively instead of by contradiction: a
   Carleson measure with constant `K₀` has `μ(D(z,1)) ≤ K K₀`, with `K` depending only on the
   weight and `p` (`measure_ball_le_of_carleson`). The "`ε`-neighbourhood where
   `|f_n|^p e^{-pφ}` is close to `1`" of the paper is a disc `D(z, ρ)` on which the peak function is
   `≥ 1/2`, with `ρ` depending only on the constants of the Lemma and of the peak functions; it is
   obtained from the Lipschitz form `lemma_lipschitz` of the Lemma (not from the gradient, see
   NOTEBOOK candidate C1). The covering of a unit disc by discs of radius `ρ`, implicit in the
   paper ("for any `ε > 0` … there would be disks `D(z_n, ε)` with `μ(D(z_n, ε)) > n`"), is made
   explicit: it uses the translates of a fixed finite cover of the compact disc `D̄(0,1)`, so the
   constant `K` is not explicit (it does not need to be; an explicit cover by `(2/ρ + 2)²`
   squares is available in M04, `gridCover`, but M03 precedes M04 in the plan of README §3).

### 0.1. The pinned statement of the Fubini bound (README defect, already fixed on `main`)

README §4 originally pinned

```lean
    ∫⁻ z, ∫⁻ w in ball z 1, G w ∂μ ≤ C * ∫⁻ w, G w
```

Lean parses `∫⁻ z, ∫⁻ w in ball z 1, G w ∂μ` as `∫⁻ z, (∫⁻ w in ball z 1, G w ∂μ) ∂volume`: the
`∂μ` binds to the *inner* integral. With this reading the statement is **false**:

```lean
import Mathlib
open MeasureTheory Metric Set
open scoped ENNReal

example (μ : Measure ℂ) (G : ℂ → ℝ≥0∞) :
    (∫⁻ z, ∫⁻ w in ball z 1, G w ∂μ) = ∫⁻ z, (∫⁻ w in ball z 1, G w ∂μ) ∂volume := rfl

-- μ = δ₀, C = 1, G = 1_{{0}}: the left-hand side is π, the right-hand side is 0
example : ¬ ∀ (μ : Measure ℂ) (C : ℝ≥0∞), (∀ z : ℂ, μ (ball z 1) ≤ C) →
    ∀ G : ℂ → ℝ≥0∞, Measurable G → ∫⁻ z, ∫⁻ w in ball z 1, G w ∂μ ≤ C * ∫⁻ w, G w := by
  classical
  intro h
  have h1 := h (Measure.dirac 0) 1 (fun z ↦ prob_le_one) (({0} : Set ℂ).indicator 1)
    (measurable_one.indicator (measurableSet_singleton 0))
  have h2 : ∫⁻ w : ℂ, ({0} : Set ℂ).indicator 1 w = 0 := by
    rw [lintegral_indicator (measurableSet_singleton 0)]
    simp
  rw [h2, mul_zero, nonpos_iff_eq_zero] at h1
  have h3 : ∀ z : ℂ, ∫⁻ w in ball z 1, ({0} : Set ℂ).indicator 1 w ∂(Measure.dirac (0 : ℂ)) =
      (ball (0 : ℂ) 1).indicator 1 z := by
    intro z
    rw [setLIntegral_dirac]
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · have : (0 : ℂ) ∈ ball z 1 := by rwa [mem_ball, dist_comm, ← mem_ball]
      simp [this, hz]
    · have : (0 : ℂ) ∉ ball z 1 := by rwa [mem_ball, dist_comm, ← mem_ball]
      simp [this, hz]
  simp_rw [h3] at h1
  rw [lintegral_indicator measurableSet_ball] at h1
  simp at h1
  exact NNReal.pi_ne_zero h1
```

(both examples compile with the project's toolchain). The intended statement — the one of the
README docstring and of the display of p. 563 — has the inner integral with respect to `dm` and
the outer one with respect to `dμ(z)`; it is the one in the scaffold:

```lean
    ∫⁻ z, (∫⁻ w in ball z 1, G w) ∂μ ≤ C * ∫⁻ w, G w
```

The coordinator accepted this form and updated README §4 on `main` (commit `6cdaae4`). After that
update, the three pinned statements of M03 and the pinned statement of M04 are identical to the
README (checked mechanically, whitespace-normalised).

**Warning for all modules.** In `∫⁻ z, … ∫⁻ w, … ∂μ` the `∂μ` always belongs to the innermost
integral. Parenthesise the inner integral, `∫⁻ z, (∫⁻ w in s z, G w) ∂μ`, or write both measures.

## 1. `SM.weightedIntegral_le_restrict_add_compl` — proved

**Statement.** For every measure `μ`, every set `A ⊆ ℂ` (not necessarily measurable) and every
`f`: `∫ F dμ ≤ ∫_A F dμ + ∫_{Aᶜ} F dμ`.

**Proof.** `lintegral_union_le f s t : ∫⁻ a in s ∪ t, f a ∂μ ≤ ∫⁻ a in s, f a ∂μ + ∫⁻ a in t, f a ∂μ`
with `s = A`, `t = Aᶜ`; then `union_compl_self` and `Measure.restrict_univ`.

For measurable `A` there is equality (`weightedIntegral_restrict_add_compl`, M01). For a
non-measurable `A` the inequality can be strict, which is why the statements of this module that
involve `μ.restrict A` are inequalities in the useful direction only.

## 2. `SM.lintegral_setLIntegral_ball_le` (pinned) — proved

**Statement.** Let `μ` be a measure on `ℂ` and `C ∈ [0, ∞]` with `μ(D(z,1)) ≤ C` for all `z`. For
every measurable `G : ℂ → [0, ∞]`,
`∫ (∫_{D(z,1)} G(w) dm(w)) dμ(z) ≤ C ∫ G dm`.

**Proof.**

*Case `C = ∞`.* If `∫ G dm = 0`, then for every `z`,
`∫_{D(z,1)} G dm ≤ ∫ G dm = 0` (`setLIntegral_le_lintegral`), so the left-hand side is
`∫ 0 dμ = 0`. If `∫ G dm ≠ 0`, the right-hand side is `∞ · (∫ G dm) = ∞` (`ENNReal.top_mul`).
(The split is needed because `∞ · 0 = 0` in `ℝ≥0∞`.)

*Case `C < ∞`.* Every point `z` has the neighbourhood `D(z,1)` of finite `μ`-measure, so `μ` is
locally finite: `IsLocallyFiniteMeasure μ := ⟨fun z ↦ ⟨ball z 1, ball_mem_nhds z one_pos, _⟩⟩`.
Since `ℂ` is second countable, `μ` is `σ`-finite (instance
`MeasureTheory.sigmaFinite_of_locallyFinite`), hence s-finite, and Tonelli's theorem applies.

Let `k(z, w) = 1_{D(z,1)}(w) G(w)`. As a function on `ℂ × ℂ` it is
`1_S(z,w) · G(w)` with `S = {(z, w) : dist w z < 1}`, an open set (`isOpen_lt` applied to the
continuous function `(z,w) ↦ dist w z`), hence measurable; so `k` is measurable
(`Measurable.indicator`). Then

```
∫ (∫_{D(z,1)} G dm) dμ(z) = ∫ (∫ k(z,w) dm(w)) dμ(z)        (lintegral_indicator measurableSet_ball)
                          = ∫ (∫ k(z,w) dμ(z)) dm(w)        (lintegral_lintegral_swap)
                          = ∫ G(w) μ(D(w,1)) dm(w)
                          ≤ ∫ G(w) C dm(w) = C ∫ G dm.      (lintegral_mul_const, G measurable)
```

Third equality: for fixed `w`, `z ↦ k(z,w) = 1_{D(w,1)}(z) G(w)` by the symmetry
`w ∈ D(z,1) ⟺ z ∈ D(w,1)` (`dist_comm`), so its `μ`-integral is `G(w) μ(D(w,1))`
(`lintegral_indicator`, `setLIntegral_const`).

*Note.* The measurability of `z ↦ ∫_{D(z,1)} G dm` is never needed: in all the uses below this
function is integrated after multiplying by a constant (`lintegral_const_mul'`, which needs no
measurability when the constant is finite) or added to a measurable function
(`lintegral_add_left`, which needs the measurability of the *other* summand only).

## 3. `SM.weightedIntegral_le_of_ball_le` (pinned) — proved

**Statement.** For `M > 0` and `p ≥ 1` there is `K = K(M, p) ∈ [0, ∞)` such that for every weight
`(φ, ν)` with `IsBoundedLapWeight φ ν m M`, every measure `μ` and `C ∈ [0, ∞]` with
`μ(D(z,1)) ≤ C` for all `z`, and every entire `f`: `∫ F dμ ≤ K C ‖f‖^p`.

**Proof** (p. 563). Let `K` be the constant of `lemma_pointwise M p hM hp`:
`ofReal (F z) ≤ K ∫_{D(z,1)} ofReal F dm` for all `z`. The function `G = ofReal ∘ F` is measurable
(`measurable_ofReal_norm_rpow_mul_exp`: `φ` is continuous by
`hφ.subharmonic.continuous`, `f` is continuous, `0 ≤ p`). Then

```
∫ G dμ ≤ ∫ K (∫_{D(z,1)} G dm) dμ(z)       (lintegral_mono)
       = K ∫ (∫_{D(z,1)} G dm) dμ(z)       (lintegral_const_mul', K ≠ ∞)
       ≤ K (C ∫ G dm) = K C ‖f‖^p.          (§2)
```

In particular the Carleson constant of `μ` is `≤ K sup_z μ(D(z,1))`: it "goes to `0` as
`C = sup_z μ(D(z,1))` goes to `0`" (p. 563). No finiteness of `‖f‖^p` is used (if `‖f‖^p = ∞` and
`C = 0` the inequality says that `∫ F dμ = 0`, which is correct since then `μ = 0`).

## 4. `SM.weightedIntegral_restrict_le_of_inter_ball_le` — proved

**Statement.** For `M > 0`, `p ≥ 1` there is `K = K(M,p)` such that for every weight as above,
every measure `μ`, every set `A ⊆ ℂ` and `ε ∈ [0, ∞]` with `μ(A ∩ D(z,1)) ≤ ε` for all `z`, and
every entire `f`: `∫ F d(μ|_A) ≤ K ε ‖f‖^p`.

**Proof.** Apply §3 to the measure `μ.restrict A`: since `ball z 1` is measurable,
`(μ.restrict A)(ball z 1) = μ (ball z 1 ∩ A)` (`Measure.restrict_apply measurableSet_ball`, which
requires the measurability of the set that is measured, not of `A`), and
`ball z 1 ∩ A = A ∩ ball z 1` (`inter_comm`).

**On measurability of `A`.** None is needed. `μ.restrict A` is defined for every `A`
(through the outer measure), and the only property used is the formula above. What fails for a
non-measurable `A` is the *decomposition* `∫ F dμ = ∫ F d(μ|_A) + ∫ F d(μ|_{Aᶜ})`; only `≤`
holds (§1). All the sets `A` of the later modules (unions of squares, `lightUnion`) are
measurable.

This is the form used on p. 564: "`μ₂` is a Carleson measure with a Carleson constant that goes
to `0` as `δ → 0`" (`A` = the union of the light squares; see M04,
`weightedIntegral_restrict_gridUnion_le`).

## 5. `SM.exists_finset_ball_subset_biUnion` — proved

**Statement.** For `ρ > 0` there is a finite set `T ⊂ ℂ` such that for every `z`,
`D(z,1) ⊆ ⋃_{c ∈ T} D(z + c, ρ)`.

**Proof.** The closed disc `D̄(0,1)` is compact (`isCompact_closedBall`), so it is covered by
finitely many discs `D(c, ρ)`, `c ∈ t` (`IsCompact.finite_cover_balls`). Take
`T = t.toFinset`. If `w ∈ D(z,1)` then `‖w − z‖ < 1`, so `w − z ∈ D̄(0,1)` and
`w − z ∈ D(c, ρ)` for some `c ∈ t`, i.e. `‖w − (z + c)‖ = ‖(w − z) − c‖ < ρ`.

## 6. `SM.exists_peak_ge_half` — proved

**Statement.** Let `(φ, ν)` be a weight (`IsBoundedLapWeight φ ν m M`), `p ≥ 1`. There are
`ρ ∈ (0, 1/2]` and `K ∈ [0, ∞)` such that for every `z ∈ ℂ` there is `f ∈ 𝓕^p_φ` with
`F ≥ 1/2` on `D(z, ρ)` and `‖f‖^p ≤ K`.

**Proof.** Let `K₁` be the constant of `exists_peak hφ hp` (for every `z` there is `f ∈ 𝓕^p_φ` with
`F(z) = 1`, `‖f‖^p ≤ K₁`) and `K_L` the constant of `lemma_lipschitz M p hφ.M_pos hp`. Put
`x = K_L K₁ ≥ 0` and

`ρ = 1 / (2 (x + 1))`.

Then `0 < ρ ≤ 1/2` (as `2 (x+1) ≥ 2`) and `K_L ρ K₁ = x / (2 (x + 1)) ≤ 1/2`.

Fix `z` and the peak function `f` at `z`. For `w ∈ D(z, ρ)`: `dist z w ≤ ρ ≤ 1/2`, so by
`lemma_lipschitz` (centre `z`, second point `w`)

`ofReal |F(z) − F(w)| ≤ K_L · ofReal (dist z w) · ∫_{D(z,1)} ofReal F dm ≤ K_L · ofReal ρ · K₁ = ofReal (K_L ρ K₁)`,

using `∫_{D(z,1)} ofReal F dm ≤ ‖f‖^p ≤ K₁` (`weightedIntegral_restrict_le`) and
`ENNReal.ofReal_mul`, `ENNReal.ofReal_coe_nnreal` to merge the constants. By
`ENNReal.ofReal_le_ofReal_iff` (the right-hand side is `≥ 0`), `|1 − F(w)| ≤ K_L ρ K₁ ≤ 1/2`,
whence `F(w) ≥ 1/2`.

## 7. `SM.measure_ball_le_of_carleson` — proved

**Statement.** Let `(φ, ν)` be a weight, `p ≥ 1`. There is `K ∈ [0,∞)` such that for every measure
`μ` and every `K₀ ∈ [0, ∞]`: if `∫ F dμ ≤ K₀ ‖f‖^p` for all `f ∈ 𝓕^p_φ`, then `μ(D(z,1)) ≤ K K₀`
for all `z`.

**Proof** (p. 563, direct form). Take `ρ, K₁` from §6 and the finite set `T` of §5 for this `ρ`.
Put `K = #T · 2 K₁`.

*Small discs.* For every `c ∈ ℂ`: `μ(D(c, ρ)) ≤ 2 K₁ K₀`. Indeed, with `f` from §6 at `c`,

```
ofReal(1/2) · μ(D(c,ρ)) = ∫_{D(c,ρ)} ofReal(1/2) dμ     (setLIntegral_const)
                        ≤ ∫_{D(c,ρ)} ofReal F dμ          (setLIntegral_mono', F ≥ 1/2 on D(c,ρ))
                        ≤ ∫ ofReal F dμ ≤ K₀ ‖f‖^p ≤ K₀ K₁.
```

Since `ofReal (1/2) = 2⁻¹` in `ℝ≥0∞` and `2 · 2⁻¹ = 1` (`ENNReal.mul_inv_cancel`),
`μ(D(c,ρ)) = 2 (2⁻¹ μ(D(c,ρ))) ≤ 2 K₀ K₁`.

*Unit discs.* `μ(D(z,1)) ≤ ∑_{c ∈ T} μ(D(z + c, ρ)) ≤ #T · 2 K₁ K₀`
(`measure_mono`, `measure_biUnion_finset_le`).

Everything is in `ℝ≥0∞`, so `K₀ = ∞` and `μ(D(c,ρ)) = ∞` need no special treatment.

## 8. `SM.isCarlesonMeasure_iff` (pinned) — proved

**Statement.** For a weight `(φ, ν)` and `p ≥ 1`: `μ` is a Carleson measure for `𝓕^p_φ` iff there
is `C ∈ [0, ∞)` with `μ(D(z,1)) ≤ C` for all `z`.

**Proof.** (⟹) If `K₀` is a Carleson constant, §7 gives `μ(D(z,1)) ≤ K K₀`; take `C = K K₀`
(`ENNReal.coe_mul`). (⟸) §3 with `M > 0` from `hφ.M_pos`: the Carleson constant `K C`
(`f ∈ 𝓕^p_φ` is entire: `hf.1`).

Together, §3 and §7 say that the best Carleson constant and `sup_z μ(D(z,1))` are comparable,
with constants depending only on the weight and `p`.

## 9. Lean statements

Verbatim from `SamplingMeasures/Carleson.lean` (header: `import SamplingMeasures.LocalEstimates`;
`open MeasureTheory Metric Set Filter`, `open scoped ENNReal NNReal Topology`,
`noncomputable section`, `namespace SM`).

<!-- BEGIN LEAN:Carleson -->
```lean
/-! ## Basic facts on `weightedIntegral`

The other elementary facts (measurability of the integrand, monotonicity in the measure,
restrictions, sums of measures) are in `SamplingMeasures/Bridge.lean`. -/

/-- Splitting `∫ |f|^p e^{-pφ} dμ` along an arbitrary set: only an inequality. -/
theorem weightedIntegral_le_restrict_add_compl (φ : ℂ → ℝ) (p : ℝ) (μ : Measure ℂ) (A : Set ℂ)
    (f : ℂ → ℂ) :
    weightedIntegral φ p μ f ≤
      weightedIntegral φ p (μ.restrict A) f + weightedIntegral φ p (μ.restrict Aᶜ) f

/-! ## The Fubini bound -/

/-- Fubini: `∫ (∫_{D(z,1)} G dm) dμ(z) ≤ sup_w μ(D(w,1)) ∫ G dm`.  (The inner integral is with
respect to the Lebesgue measure and the outer one with respect to `μ`; the parentheses are
needed, since `∫⁻ z, ∫⁻ w in ball z 1, G w ∂μ` would attach `∂μ` to the inner integral.) -/
theorem lintegral_setLIntegral_ball_le {μ : Measure ℂ} {C : ℝ≥0∞} (hC : ∀ z : ℂ, μ (ball z 1) ≤ C)
    {G : ℂ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, (∫⁻ w in ball z 1, G w) ∂μ ≤ C * ∫⁻ w, G w

/-! ## Sufficiency -/

/-- Carleson inequality with constant `≲ sup_z μ(D(z,1))` (p. 563): the constant is `K C` with
`K` depending only on `M` and `p`, so it tends to `0` with `C`. -/
theorem weightedIntegral_le_of_ball_le (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ (μ : Measure ℂ) (C : ℝ≥0∞), (∀ z : ℂ, μ (ball z 1) ≤ C) →
        ∀ f : ℂ → ℂ, Differentiable ℂ f →
          weightedIntegral φ p μ f ≤ K * C * weightedIntegral φ p volume f

/-- Carleson inequality for a restriction `μ|_A`: if `μ(A ∩ D(z,1)) ≤ ε` for all `z`, then
`∫_A |f|^p e^{-pφ} dμ ≤ K ε ‖f‖^p`, with `K` depending only on `M` and `p`.  The set `A` is
arbitrary (not necessarily measurable). -/
theorem weightedIntegral_restrict_le_of_inter_ball_le (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ (μ : Measure ℂ) (A : Set ℂ) (ε : ℝ≥0∞), (∀ z : ℂ, μ (A ∩ ball z 1) ≤ ε) →
        ∀ f : ℂ → ℂ, Differentiable ℂ f →
          weightedIntegral φ p (μ.restrict A) f ≤ K * ε * weightedIntegral φ p volume f

/-! ## Necessity -/

/-- A unit disc is covered by a fixed finite number of translated discs of radius `ρ`. -/
theorem exists_finset_ball_subset_biUnion {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T : Finset ℂ, ∀ z : ℂ, ball z 1 ⊆ ⋃ c ∈ T, ball (z + c) ρ

/-- Peak functions are bounded below near the peak: there are `ρ > 0` and `K` such that for every
`z` some `f ∈ 𝓕^p_φ` with `‖f‖^p ≤ K` has `|f|^p e^{-pφ} ≥ 1/2` on `D(z, ρ)`. -/
theorem exists_peak_ge_half {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ∃ K : ℝ≥0, ∀ z : ℂ, ∃ f : ℂ → ℂ, MemFock φ p f ∧
      (∀ w ∈ ball z ρ, 1 / 2 ≤ ‖f w‖ ^ p * Real.exp (-p * φ w)) ∧
        weightedIntegral φ p volume f ≤ K

/-- **Necessity, quantitative form** (p. 563): if `∫ |f|^p e^{-pφ} dμ ≤ K₀ ‖f‖^p` for all
`f ∈ 𝓕^p_φ`, then `μ(D(z,1)) ≤ K K₀` for all `z`, where `K` depends only on `φ` and `p`. -/
theorem measure_ball_le_of_carleson {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (μ : Measure ℂ) (K₀ : ℝ≥0∞),
      (∀ f : ℂ → ℂ, MemFock φ p f →
        weightedIntegral φ p μ f ≤ K₀ * weightedIntegral φ p volume f) →
      ∀ z : ℂ, μ (ball z 1) ≤ K * K₀

/-- Carleson measures of `𝓕^p_φ` (p. 563): `μ` is a Carleson measure if and only if
`sup_z μ(D(z,1)) < ∞`. -/
theorem isCarlesonMeasure_iff {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℂ) :
    IsCarlesonMeasure φ p μ ↔ ∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C
```
<!-- END LEAN:Carleson -->

## 10. NOTEBOOK candidates

**C1 (p. 563, gap; extends N-04).** *Printed:* "Because of the inequality on the gradient in the
lemma, the function `|f_n|^p e^{-pφ}` is close to `1` in an `ε` neighborhood of `z_n`".
*Issue:* the gradient inequality of the Lemma is stated only at points where `f ≠ 0` and with the
integral over `D(z,1)` at the point `z` where the gradient is taken; to pass from the value `1`
at `z_n` to a neighbourhood one integrates the gradient along a segment, which meets the same two
obstacles as on p. 564 (N-04): the discs `D(ζ,1)`, `ζ ∈ [z_n, w]`, are not `D(z_n,1)`, and the
segment may cross zeros of `f_n` (where `|f_n|^p e^{-pφ}` is not differentiable when `p = 1`).
*Correction:* use the Lipschitz form of the Lemma,
`|F(z) − F(w)| ≤ K |z − w| ∫_{D(z,1)} F dm` for `|z − w| ≤ 1/2` (`SM.lemma_lipschitz`); with
`‖f_n‖^p ≤ K₁` it gives `F ≥ 1/2` on `D(z_n, ρ)`, `ρ = 1/(2(K K₁ + 1))`
(`SM.exists_peak_ge_half`). *Justification:* the computation of §6.

**C2 (p. 563, clarification).** *Printed:* "If it did not hold, for any `ε > 0` and `n > 0`, there
would be disks `D(z_n, ε)` with `μ(D(z_n, ε)) > n`." *Comment:* this uses, without saying so, that
a unit disc is covered by a number `N(ε)` of discs of radius `ε` that does not depend on its
centre (so `sup_z μ(D(z,1)) = ∞` implies `sup_z μ(D(z,ε)) = ∞`), and `ε` has to be fixed in
advance, small in terms of the constants of the Lemma and of the peak functions (it cannot be
"any `ε`" in the last step). The direct argument gives more: if the Carleson constant is `K₀`
then `sup_z μ(D(z,1)) ≤ N(ρ) · 2 K₁ K₀` (`SM.measure_ball_le_of_carleson`), so the Carleson
constant and `sup_z μ(D(z,1))` are comparable; the paper only states one direction ("it goes to
`0` as `C = sup μ(D(z,1))` goes to `0`"). *Justification:* §§5–7.

**C3 (p. 563, typo).** *Printed:* "functions `f_n` such that `‖f_n‖_{p,φ} ≲ 1`". The norm is
written `‖·‖_{φ,p}` everywhere else (p. 559, and three lines above on p. 563). Also, since
`‖f‖^p_{φ,p}` denotes the `p`-th power, the statement is `‖f_n‖^p_{φ,p} ≲ 1` (equivalent).
Verified in the PDF and in `literature/sampling2.tex` (`\|f_n\|_{p,\phi}`).

**C4 (p. 563, clarification).** The Carleson inequality and the estimate
`∫ F dμ ≤ K C ‖f‖^p` hold for every entire `f` (both sides may be `∞`), and for every Borel
measure `μ` without any regularity assumption: `μ(D(z,1)) ≤ C < ∞` makes `μ` locally finite,
hence `σ`-finite, which is what Fubini's theorem needs. The paper does not say what a "measure"
is; nothing is lost.

## 11. Requests

1. **README §4, M03 (done on `main`).** The pinned Fubini statement was false as parsed by Lean
   (§0.1); it is stated with the inner integral parenthesised. All modules: beware of
   `∫⁻ z, ∫⁻ w, … ∂μ`.
2. **Dedupe (done).** The general `weightedIntegral` helpers that this module needs are those of
   `Bridge.lean`; the first version of this file had its own copies, removed after merging
   `main`. The only remaining "basic fact" is `weightedIntegral_le_restrict_add_compl` (§1), which
   the coordinator may move next to `weightedIntegral_restrict_add_compl` in `Bridge.lean`.
3. **For M05, M06, M08.** Use `weightedIntegral_restrict_le_of_inter_ball_le` (any set `A`) for
   "the restriction of `μ` to the light part is a Carleson measure with small constant", and
   `measure_ball_le_of_carleson` / `isCarlesonMeasure_iff` for "a sampling measure has
   `μ(D(z,1)) ≤ C`" (`IsSamplingMeasure` gives `IsCarlesonMeasure` with the same `K`).
4. No change of `Defs.lean` is requested.
