# M06 — `Necessity.lean`: the corrected Theorem, sequence form

**Paper pages.** p. 561 (the Theorem and Theorem A), pp. 564–565 (the discretization, in the
direction in which the paper's argument is right). The statements proved here are not in the
paper: they are the "only if" direction of the corrected Theorem in its sequence form and the
corrected Theorem itself (NOTEBOOK N-02). The argument is the one checked in
`reviews/rv0_counterexample.md`, §3.

**Status.** Fully proved (no `sorry`); the file builds with no warning.
`#print axioms SM.exists_concentration_of_isSamplingMeasure` and
`#print axioms SM.sampling_measure_iff`: `propext`, `Classical.choice`, `Quot.sound`.

**Depends on.**

* M00 `Defs.lean`: `weightedIntegral`, `MemFock`, `IsCarlesonMeasure`, `IsReverseCarlesonMeasure`,
  `IsSamplingMeasure`, `IsSamplingSeq`, `countMeasure`, `IsSeparated`, `lowerDensity`,
  `criticalDensity`, `gridSquare`.
* M01 `Bridge.lean`: `theoremA`, `IsBoundedLapWeight.M_pos`, `weightedIntegral_restrict_add_compl`.
* M03 `Carleson.lean`: `isCarlesonMeasure_iff`, `weightedIntegral_restrict_le_of_inter_ball_le`.
* M04 `Grid.lean`: `gridPoints`, `dist_le_of_mem_gridSquare`, `measure_gridSquare_le_of_ball_le`;
  `Discretization.lean`: `weightedIntegral_discretization`,
  `tsum_gridSquare_mul_le_weightedIntegral_countMeasure`, `countMeasure_gridPoints_ball_one_le`.
* M05 `Profile.lean`: `lightUnion`, `measurableSet_lightUnion`, `measure_lightUnion_inter_ball_le`,
  `exists_le_measure_ball_of_notMem_lightUnion`; `Sufficiency.lean`:
  `IsCarlesonMeasure.isSamplingMeasure`, `isSamplingMeasure_of_concentration`.

**Provides** (namespace `SM`).

* Pinned (README §4): `exists_concentration_of_isSamplingMeasure`, `sampling_measure_iff`.
* `IsSamplingMeasure.isCarlesonMeasure`, `IsSamplingMeasure.isReverseCarlesonMeasure`: the two
  halves of the sampling inequality.
* `exists_isReverseCarlesonMeasure_restrict_compl_lightUnion`: erasing the light squares keeps the
  reverse Carleson inequality.
* `exists_isSamplingSeq_subset`: a Carleson measure concentrated on `P` that satisfies a reverse
  Carleson inequality yields a sampling sequence inside `P`.

## 1. Statements

```lean
theorem exists_concentration_of_isSamplingMeasure {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) :
    ∃ Γ : Set ℂ, IsSeparated Γ ∧ criticalDensity < lowerDensity ν Γ ∧
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η)

theorem sampling_measure_iff {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℂ) :
    IsSamplingMeasure φ p μ ↔
      (∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C) ∧
        ∃ Γ : Set ℂ, IsSeparated Γ ∧ criticalDensity < lowerDensity ν Γ ∧
          ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η)
```

In words: a sampling measure `μ` for `𝓕^p_φ` (`1 ≤ p < ∞`) has mass at every scale, uniformly,
around the points of a uniformly separated sequence `Γ` of lower density `> 1/(2π)`; and `μ` is
sampling iff (a) `sup_z μ(D(z,1)) < ∞` and (b) such a `Γ` exists.

## 2. Proof of `exists_concentration_of_isSamplingMeasure`

Notation: `F = |f|^p e^{-pφ}` (in Lean `‖f z‖ ^ p * Real.exp (-p * φ z)`),
`N = ‖f‖^p = weightedIntegral φ p volume f`, `W_λ = ∫ F dλ = weightedIntegral φ p λ f` for a
measure `λ`. All the inequalities are in `ℝ≥0∞`.

**Order of the constants** (none depends on `f`):

| # | constant | depends on | source |
|---|---|---|---|
| 1 | `K > 0` | `μ` | the sampling constant of `μ` (`hμ`) |
| 2 | `C ∈ ℝ≥0`, `μ(D(z,1)) ≤ C` | `K`, `φ`, `p` | `isCarlesonMeasure_iff` (upper inequality) |
| 3 | `K₃` | `M`, `p` | `weightedIntegral_restrict_le_of_inter_ball_le` |
| 4 | `ε > 0`, `18 K K₃ ε ≤ 1/2` | `K`, `K₃` | `exists_small_param` |
| 5 | `K₄` | `M`, `p` | `weightedIntegral_discretization` |
| 6 | `σ ∈ (0, 1/4]`, `2K · K₄ C · √2 σ ≤ 1/2` | `K`, `C`, `K₄` | `exists_small_param` |
| 7 | `Γ₀ ⊆ ℂ ∖ L` | `σ`, `ε`, `μ` | one point per square of side `σ` |
| 8 | `Γ ⊆ Γ₀` | `Γ₀` | `theoremA` |
| 9 | for each `η > 0`: `k`, `δ = ε 8^{-k}` | `η`, `ε` | `exists_le_measure_ball_of_notMem_lightUnion` |

`σ` is chosen **after** `K` and `C`; this is the direction in which the absorption is legitimate
(rv0 §3(b) step 4; compare N-01, where the constant depends on `r`).

**Step 0** (`IsSamplingMeasure.isCarlesonMeasure`, `IsSamplingMeasure.isReverseCarlesonMeasure`).
The upper half of `hμ` is `IsCarlesonMeasure φ p μ` with constant `K`; by `isCarlesonMeasure_iff`
there is `C : ℝ≥0` with `μ(D(z,1)) ≤ C` for all `z`. The lower half `K⁻¹ N ≤ W_μ` is `N ≤ K W_μ`
(`ENNReal.inv_mul_le_iff`, using `K ≠ 0`, `K ≠ ∞`): `IsReverseCarlesonMeasure φ p μ`.

**Step 1: erasing the light squares**
(`exists_isReverseCarlesonMeasure_restrict_compl_lightUnion`; only the reverse inequality is used).
Let `L = lightUnion μ ε` with `ε` of row 4 (`ε = 1/(4(18 K K₃ + 1))`). By
`measure_lightUnion_inter_ball_le`, `μ(L ∩ D(z,1)) ≤ ofReal (18 ε)` for all `z`, so by
`weightedIntegral_restrict_le_of_inter_ball_le` (any set `A`, here `A = L`)
`W_{μ|L} ≤ K₃ · ofReal (18 ε) · N`. As `L` is measurable (`measurableSet_lightUnion`),
`W_μ = W_{μ|L} + W_{μ|Lᶜ}` (`weightedIntegral_restrict_add_compl`), hence

`N ≤ K W_μ ≤ K (W_{μ|Lᶜ} + c N)`, `c = K₃ · ofReal (18 ε)`, `K c = ofReal (18 K K₃ ε) ≤ 1/2`.

Absorption (`le_two_mul_of_le_mul_add'`, which needs `N < ∞`, i.e. `f ∈ 𝓕^p_φ`):
`N ≤ 2K W_{μ|Lᶜ}`. So `μ' := μ|Lᶜ` satisfies the reverse Carleson inequality with constant `2K`.

**Step 2: the hypotheses of the discretization step for `μ'`.**
`μ'(D(z,1)) ≤ μ(D(z,1)) ≤ C` (`Measure.restrict_apply_le`), and `μ'(Lᶜᶜ) = μ(L ∩ Lᶜ) = 0`
(`compl_compl`, `Measure.restrict_apply` with `L` measurable, `inter_compl_self`).

**Step 3: a sampling sequence inside `P`** (`exists_isSamplingSeq_subset`, for a general measure
`μ'` with `μ'(D(z,1)) ≤ C`, `μ'(Pᶜ) = 0` and reverse constant `K'`; here `P = Lᶜ`, `K' = 2K`).

1. `σ` with `0 < σ ≤ 1/4` and `K' (K₄ C) √2 σ ≤ 1/2` (`exists_small_param` with
   `A = K' K₄ C √2`, `σ = 1/(4(A + 1))`). Then `σ ≤ 1` and `ρ := √2 σ ≤ 1/2` (`√2 < 2`,
   `Real.sqrt_lt'`).
2. Grid of side `σ` with vertex `0`; `I = {(j,k) : (s_{jk} ∩ P) ≠ ∅}`; `pts j k ∈ s_{jk} ∩ P` for
   `(j,k) ∈ I` (`exists_pts`: `choose` on `∀ j k, ∃ q, (s_{jk} ∩ P).Nonempty → q ∈ s_{jk} ∩ P`;
   no decidability needed); `Γ₀ = gridPoints pts I ⊆ P`.
3. If `(j,k) ∉ I` then `s_{jk} ⊆ Pᶜ`, so `μ'(s_{jk}) = 0` (`measure_mono_null`; no measurability
   of `P` needed). Hence if `μ'(s_{jk}) ≠ 0` then `(j,k) ∈ I`, `pts j k ∈ s_{jk}` and
   `dist z (pts j k) ≤ √2 σ = ρ` for `z ∈ s_{jk}` (`dist_le_of_mem_gridSquare`).
4. `weightedIntegral_discretization` (a) for `μ'`, `C`, `r = σ`, `z₀ = 0`, `ρ = √2 σ`, `pts`:
   `W_{μ'} ≤ ∑'_{jk} μ'(s_{jk}) F(pts j k) + K₄ C ofReal(ρ) N`.
   `tsum_gridSquare_mul_le_weightedIntegral_countMeasure` (`μ'(s_{jk}) = 0` off `I`,
   `μ'(s_{jk}) ≤ C` on `I` by `measure_gridSquare_le_of_ball_le`, `σ ≤ 1`):
   `∑'_{jk} μ'(s_{jk}) F(pts j k) ≤ C W_{countMeasure Γ₀}`.
5. `N ≤ K' W_{μ'} ≤ K' (C W_{Γ₀} + c' N)`, `c' = K₄ C ofReal(√2 σ)`, `K' c' ≤ 1/2`; absorption:
   `N ≤ 2K' C W_{Γ₀}`, the reverse Carleson inequality for `countMeasure Γ₀`.
6. Upper inequality for `Γ₀`: `countMeasure Γ₀ (D(w,1)) ≤ ofReal (16/σ²)`
   (`countMeasure_gridPoints_ball_one_le`, `σ ≤ 1`), so `isCarlesonMeasure_iff` (with
   `C = Real.toNNReal (16/σ²)`; `ENNReal.ofReal x` is definitionally `↑x.toNNReal`) gives
   `IsCarlesonMeasure φ p (countMeasure Γ₀)`.
7. `IsCarlesonMeasure.isSamplingMeasure` (constant `K₁ + K₂ + 1 > 0`, so `C = 0` needs no
   separate treatment): `IsSamplingSeq φ p Γ₀`.

**Step 4: Theorem A.** `(theoremA hφ hp Γ₀).1` gives a uniformly separated `Γ ⊆ Γ₀` with
`criticalDensity < lowerDensity ν Γ` (the `IsFiniteUnionSeparated Γ₀` part is not used).

**Step 5: concentration.** For `η > 0`, `exists_le_measure_ball_of_notMem_lightUnion μ hε hη`
gives `δ > 0` with `ofReal δ ≤ μ(D(z, η))` for every `z ∉ L`; every `γ ∈ Γ ⊆ Γ₀ ⊆ Lᶜ` qualifies.
Note that the concentration is for `μ` itself (not `μ'`), as required.

## 3. Proof of `sampling_measure_iff`

(⟹) (a): `isCarlesonMeasure_iff` applied to `hμ.isCarlesonMeasure`; (b):
`exists_concentration_of_isSamplingMeasure`. (⟸) `isSamplingMeasure_of_concentration` (M05).

## 4. Helper lemmas (all in `Necessity.lean`)

| Lean name | Content |
|---|---|
| `le_two_mul_of_le_mul_add'` (private) | absorption: `N ≠ ∞`, `K c ≤ 1/2`, `N ≤ K (S + c N)` ⟹ `N ≤ 2 (K S)` (all in `ℝ≥0∞`) |
| `exists_small_param` (private) | `0 ≤ A` ⟹ `∃ t, 0 < t ≤ 1/4 ∧ A t ≤ 1/2` (`t = 1/(4(A+1))`) |
| `coe_mul_ofReal_le_inv_two` (private) | `a x ≤ 1/2` in `ℝ` ⟹ `↑a · ofReal x ≤ 2⁻¹` |
| `exists_pts` (private) | a point of `P` in each square of side `σ` that meets `P` |
| `IsSamplingMeasure.isCarlesonMeasure` | upper half of the sampling inequality |
| `IsSamplingMeasure.isReverseCarlesonMeasure` | lower half |
| `exists_isReverseCarlesonMeasure_restrict_compl_lightUnion` | Step 1 |
| `exists_isSamplingSeq_subset` | Step 3 |

(`le_two_mul_of_le_mul_add` of `Sufficiency.lean` is private there, hence the local copy, stated
with `K : ℝ≥0∞`.)

## 5. Lean statements

```lean
/-- The upper inequality of a sampling measure: it is a Carleson measure. -/
theorem IsSamplingMeasure.isCarlesonMeasure {φ : ℂ → ℝ} {p : ℝ} {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) : IsCarlesonMeasure φ p μ

/-- The lower inequality of a sampling measure: it satisfies a reverse Carleson inequality. -/
theorem IsSamplingMeasure.isReverseCarlesonMeasure {φ : ℂ → ℝ} {p : ℝ} {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) : IsReverseCarlesonMeasure φ p μ

/-- **Erasing the light squares** (`reviews/rv0_counterexample.md`, §3(b) step 1).  If `μ`
satisfies a reverse Carleson inequality, then so does its restriction to the complement of the
union `lightUnion μ ε` of the light dyadic squares, for some `ε > 0` (with twice the constant).
No bound on `μ(D(z,1))` is needed: `μ(lightUnion μ ε ∩ D(z,1)) ≤ 18 ε` for every measure. -/
theorem exists_isReverseCarlesonMeasure_restrict_compl_lightUnion {φ : ℂ → ℝ} {ν : Measure ℂ}
    {m M : ℝ} (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsReverseCarlesonMeasure φ p μ) :
    ∃ ε : ℝ, 0 < ε ∧ IsReverseCarlesonMeasure φ p (μ.restrict (lightUnion μ ε)ᶜ)

/-- **A sampling sequence inside the support** (`reviews/rv0_counterexample.md`, §3(b) steps
3–5).  Let `μ(D(z,1)) ≤ C` for all `z`, let `μ` give no mass to the complement of a set `P`, and
let `μ` satisfy a reverse Carleson inequality.  Choosing one point of `P` in each square of side
`σ` that meets `P`, for `σ` small, gives a sampling sequence `Γ₀ ⊆ P`. -/
theorem exists_isSamplingSeq_subset {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ} {C : ℝ≥0}
    (hC : ∀ z : ℂ, μ (ball z 1) ≤ C) {P : Set ℂ} (hP : μ Pᶜ = 0)
    (hrev : IsReverseCarlesonMeasure φ p μ) :
    ∃ Γ₀ ⊆ P, IsSamplingSeq φ p Γ₀

/-- **Corrected Theorem, sequence form, "only if"** (NOTEBOOK N-02). -/
theorem exists_concentration_of_isSamplingMeasure {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) :
    ∃ Γ : Set ℂ, IsSeparated Γ ∧ criticalDensity < lowerDensity ν Γ ∧
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η)

/-- **Corrected Theorem, sequence form** (NOTEBOOK N-02).  A measure `μ` is a sampling measure
for `𝓕^p_φ` if and only if `μ(D(z, 1)) ≤ C` for all `z` and there is a uniformly separated
sequence `Γ` with `liminf_{r → ∞} inf_z #(D(z, r) ∩ Γ) / ∫_{D(z, r)} Δφ > 1 / (2π)` such that
`inf_{γ ∈ Γ} μ(D(γ, η)) > 0` for every `η > 0`. -/
theorem sampling_measure_iff {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℂ) :
    IsSamplingMeasure φ p μ ↔
      (∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C) ∧
        ∃ Γ : Set ℂ, IsSeparated Γ ∧ criticalDensity < lowerDensity ν Γ ∧
          ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η)
```

## 6. NOTEBOOK candidates

(All accompany N-02; the sequence form is not stated in the paper.)

* (S) **Upper inequality of `Γ₀`.** `Γ₀` has one point in each square of side `σ`, hence at most
  `16/σ²` points in every unit disc, and the Carleson criterion (p. 563) gives the upper sampling
  inequality directly. rv0 §3(b) step 5 splits `Γ₀` into four `σ`-separated parity classes and
  uses Plancherel–Pólya; this is not needed. Likewise only the "only if" half of Theorem A is
  used, so that `Γ₀` is a finite union of separated sequences is never needed.
* (C) **What each hypothesis does.** Erasing the light squares uses only the *lower* sampling
  inequality (the bound `μ(L ∩ D(z,1)) ≤ 18 ε` of M05 holds for every measure). The bound
  `μ(D(z,1)) ≤ C` (from the upper inequality) enters only in the discretization: the weights
  `μ(s) ≤ C` and the error `K₄ C √2 σ ‖f‖^p`, whose constant does not depend on `σ` — so `σ` can be
  chosen after `K` and `C` (the correct direction of the absorption; compare N-01).
* (C) The discretization of rv0 §3(b) step 3 needs the pointwise local Lipschitz estimate with
  weights `μ(s)` ("formalization caveat" there). It is `weightedIntegral_discretization` (M04,
  N-12): the estimate is centred at the integration variable, and the hypothesis on the points is
  only required for the squares of positive `μ|_{Lᶜ}`-mass, i.e. those that meet `Lᶜ`.

## 7. Requests

None.

## 8. Implementation notes

* `exists_isSamplingSeq_subset` is stated for a general measure concentrated on a set `P`
  (`μ Pᶜ = 0`) rather than for `μ|_{Lᶜ}`; it is applied with `P = (lightUnion μ ε)ᶜ`. Its
  hypotheses are all used: `hC` (weights and discretization error), `hP` (squares not meeting `P`
  are null), `hrev`.
* The case `C = 0` needs no separate treatment (and no appeal to `exists_peak`): the assembly
  lemma `IsCarlesonMeasure.isSamplingMeasure` of `Sufficiency.lean` accepts constants `0`.
* `ρ` is taken literally as `√2 * σ`, so that `dist_le_of_mem_gridSquare` applies verbatim.
