# Blueprint: *Sampling measures* (Ortega-Cerdà, Publ. Mat. 42 (1998), 559–566; MR1676043)

This file is the design of the formalization. It is **binding** for blueprint authors, referees
and implementers: definitions, conventions, module plan, and the pinned statements of the main
results and of the interfaces between modules.

The printed PDF `literature/10.5565_PUBLMAT_42298_16.pdf` is the authoritative source (PDF page
`N` = journal page `558 + N`); `literature/sampling2.tex` is the author's preprint (close to the
print). Reference [OS98] of the paper (Ortega-Cerdà–Seip, J. Analyse Math. 75 (1998)) is
formalized in the vendored library `BeurlingDensity/` (namespace `BD`), see `VENDORED.md`.

## 1. What the paper claims and what is formalized

Setting (p. 559): `φ` subharmonic on `ℂ` with `0 < m ≤ Δφ ≤ M`; `𝓕^p_φ` (`1 ≤ p < ∞`) is the
space of entire `f` with `‖f‖^p_{φ,p} = ∫ |f|^p e^{-pφ} dm < ∞`. Throughout, `F = |f|^p e^{-pφ}`.
A measure `μ` is *sampling* if `K⁻¹ ‖f‖^p ≤ ∫ F dμ ≤ K ‖f‖^p` for all `f ∈ 𝓕^p_φ`.

| Paper | Status | Lean (namespace `SM`) |
|---|---|---|
| Theorem A (p. 561, quoted from [OS98]) | proved from `BD.theorem1` | `theoremA` |
| Lemma (p. 563, quoted from [OS98]): pointwise and gradient estimates with a local right-hand side | proved (Lipschitz form for general weights; see N-03, N-04) | `lemma_pointwise`, `lemma_lipschitz`, `lemma_grad` |
| `μ(D(z,1)) ≤ C` ⟺ Carleson inequality (p. 563), with the Carleson constant `≲ sup_z μ(D(z,1))` | proved | `isCarlesonMeasure_iff`, `weightedIntegral_le_of_ball_le` |
| Theorem (p. 561), "only if": a sampling measure satisfies `μ(D(z,1)) ≤ C` and the density condition (1) | proved, for every grid of small side | `densityCondition_of_isSamplingMeasure` |
| Theorem (p. 561), "if" | **false as printed** (N-01): counterexample | `printed_theorem_false` |
| Corrected Theorem (N-02): `μ` sampling ⟺ `sup_z μ(D(z,1)) < ∞` and there is a uniformly separated `Γ` with `D⁻_φ(Γ) > 1/(2π)` and `inf_{γ ∈ Γ} μ(D(γ, η)) > 0` for every `η > 0` | proved | `sampling_measure_iff` |
| Corollary (Janson–Peetre–Rochberg, p. 562) | proved (from the corrected Theorem) | `corollary_JPR` |
| Remark p. 562: erasing the mass on a strip keeps a sampling measure sampling | proved | `isSamplingMeasure_restrict_compl_strip` |
| Remark p. 562: (1) for some `r, N, δ` ⟹ (1) for arbitrarily small `r`, arbitrarily big `N` | not formalized (true for aligned refinements, but not used: it cannot repair the "if" direction) | — |
| Paley–Wiener, Bergman and several-variables analogues (pp. 560, 562) | not formalized (prose claims without statements) | — |

### N-01: the "if" direction of the printed Theorem is false

`φ = |z|²` (`Δφ ≡ 4`), unit grid, one unit atom in each unit square, the atoms forming pairs that
straddle the vertical lines `x = 2a + 1` at mutual distance `2ε_{a,k} → 0`. Then
`μ(D(z,1))` is bounded and (1) holds with `r = 1`, `N = 1`, `δ = 1` (`n(S)/∫_S Δφ = 1/4 > 1/(2π)`),
but a uniformly separated subset of the atoms keeps one atom of each far pair, so its lower
density is `≤ 1/8 < 1/(2π)`; by Theorem A the atoms are not a sampling sequence. The gap in the
proof is on p. 565: in "if `μ₁*` is sampling … we conclude that `μ₁` is sampling as well" the
implicit constant is the sampling constant of `μ₁*`, which depends on `r`, so the term
`r ∫ F dm` cannot be absorbed by taking `r` small.

### N-02: the corrected Theorem

`μ` is sampling iff (a) `sup_z μ(D(z,1)) < ∞` and (b) there is a uniformly separated `Γ` with
`D⁻_φ(Γ) > 1/(2π)` such that for every `η > 0`, `inf_{γ ∈ Γ} μ(D(γ, η)) > 0`. Proofs: §4 (M05,
M06).

## 2. Conventions (binding)

1. **Namespace** `SM`; library `SamplingMeasures`; one file per module (§3) plus auxiliary files
   `SamplingMeasures/<Module>/*.lean` when a file would exceed ~1000 lines.
2. **Laplacian**: the standard one (`Δ` of Mathlib, `open scoped Laplacian`), critical density
   `1/(2π)` (`SM.criticalDensity`). `BD` uses `paperLap = Δ/4` and `2/π`. A weight is a pair
   `(φ, ν)`: `SM.IsBoundedLapWeight φ ν m M`; the bridge is
   `BD.IsBoundedLapWeight φ ((4 : ℝ≥0∞)⁻¹ • ν) (m / 4) (M / 4)`.
3. **Exponent**: `p : ℝ` with `(hp : 1 ≤ p)`; the `BD` exponent is `ENNReal.ofReal p`.
4. **`p`-th powers**: everything is stated with `weightedIntegral φ p μ f = ∫⁻ ofReal (‖f‖^p
   e^{-pφ}) dμ` (the `p`-th power of the norm when `μ = volume`). `F` is written
   `fun z ↦ ‖f z‖ ^ p * Real.exp (-p * φ z)` (in this form, everywhere).
5. **`ℝ≥0∞`** for integrals, masses, counts, densities. Constants are `ℝ≥0` (`K : ℝ≥0`) or reals
   with a positivity hypothesis, as pinned. Real thresholds enter as `ENNReal.ofReal δ`.
6. **Measures** `μ : Measure ℂ` are arbitrary (no local finiteness assumed); where needed it
   follows from `∀ z, μ (ball z 1) ≤ C` with `C : ℝ≥0`.
7. **Uniform constants**: `∃ K, ∀ …` with the dependencies of `K` visible in the quantifier
   order. Constants depending only on `M, p` are quantified before the weight.
8. **Discs**: `D(z, r)` is `Metric.ball z r` (open) unless a statement says otherwise.
9. **Files**: `Defs.lean` is a `module` importing only Mathlib (it is copied into
   `SMChallenge.lean`). All other project files are plain files (they import the vendored
   library, which is not a module) with the copyright header of `Defs.lean` and a module
   docstring. Lines ≤ 100 characters. No `sorry`, `axiom`, `admit`, `native_decide`,
   `set_option` in finished files; linter warnings are fixed in the code, never suppressed.
10. **Statements are frozen** at the git tag `scaffold-reviewed`.

## 3. Modules

| Module | File | Content | Depends on |
|---|---|---|---|
| M00 | `Defs.lean` | statement-level definitions | Mathlib |
| M01 | `Bridge.lean` | translation `SM` ↔ `BD`; `theoremA`; `SM` forms of the `BD` tools (peak functions, oscillation sum, counting-measure integrals) | M00, `BD` |
| M02 | `LocalEstimates.lean` | the Lemma of p. 563 | M00, M01, `BD` |
| M03 | `Carleson.lean` | Fubini bound, Carleson measures (p. 563) | M00–M02 |
| M04 | `Grid.lean`, `Discretization.lean` | geometry of the grid; discretization of a measure on a grid (pp. 564–565) | M00–M03 |
| M05 | `Sufficiency.lean` | corrected Theorem, "if" | M01–M03 |
| M06 | `Necessity.lean`, `GridNecessity.lean` | corrected Theorem, "only if"; necessity of (1) | M01–M04 |
| M07 | `Counterexample.lean` | N-01 | M01 |
| M08 | `Corollary.lean`, `Strip.lean`, `Main.lean` | Corollary, strip remark, assembly | M05, M06 |

## 4. Pinned statements

All in `namespace SM`, with `open MeasureTheory Metric Set Filter` and
`open scoped ENNReal NNReal Topology`.

### M01 (`Bridge.lean`)

```lean
theorem IsBoundedLapWeight.toBD {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) :
    BD.IsBoundedLapWeight φ ((4 : ℝ≥0∞)⁻¹ • ν) (m / 4) (M / 4)

theorem memFock_iff_bd {φ : ℂ → ℝ} {p : ℝ} (hp : 1 ≤ p) (f : ℂ → ℂ) :
    MemFock φ p f ↔ BD.MemFock φ (ENNReal.ofReal p) f

theorem isSamplingSeq_iff_bd {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (Γ : Set ℂ) :
    IsSamplingSeq φ p Γ ↔ BD.IsSampling φ (ENNReal.ofReal p) Γ

/-- **Theorem A** (p. 561; Theorem 1 of [OS98]). -/
theorem theoremA {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (Γ : Set ℂ) :
    IsSamplingSeq φ p Γ ↔
      IsFiniteUnionSeparated Γ ∧
        ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity ν Γ'

/-- `∫ F d(∑_Γ δ_γ) = ∑_Γ F(γ)`. -/
theorem weightedIntegral_countMeasure (φ : ℂ → ℝ) (p : ℝ) (Γ : Set ℂ) (f : ℂ → ℂ) :
    weightedIntegral φ p (countMeasure Γ) f =
      ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ p * Real.exp (-p * φ γ))

/-- Uniform peak functions (p. 563: "any single point is an interpolating sequence by itself"). -/
theorem exists_peak {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ z : ℂ, ∃ f : ℂ → ℂ, MemFock φ p f ∧
      ‖f z‖ ^ p * Real.exp (-p * φ z) = 1 ∧ weightedIntegral φ p volume f ≤ K

/-- Stability of sampling sums under perturbation of the points ((3.4) of [OS98]). -/
theorem oscillation_sum {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {Γ : Set ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → σ ≤ dist a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 ≤ η → η ≤ 1 / 2 → ∀ q : Γ → ℂ, (∀ γ : Γ, dist (q γ) γ ≤ η) →
      ∀ f : ℂ → ℂ, MemFock φ p f →
        ∑' γ : Γ, ENNReal.ofReal |‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ)) -
            ‖f γ‖ ^ p * Real.exp (-p * φ γ)| ≤
          ENNReal.ofReal (C * η) * weightedIntegral φ p volume f
```

### M02 (`LocalEstimates.lean`)

```lean
/-- **Lemma, first inequality** (p. 563). -/
theorem lemma_pointwise (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ≤
          K * weightedIntegral φ p (volume.restrict (ball z 1)) f

/-- **Lemma, second inequality, Lipschitz form** (pp. 563–564). -/
theorem lemma_lipschitz (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z w : ℂ, dist z w ≤ 1 / 2 →
        ENNReal.ofReal |‖f z‖ ^ p * Real.exp (-p * φ z) - ‖f w‖ ^ p * Real.exp (-p * φ w)| ≤
          K * ENNReal.ofReal (dist z w) * weightedIntegral φ p (volume.restrict (ball z 1)) f

/-- **Lemma, second inequality** (p. 563), gradient form. -/
theorem lemma_grad (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal ‖fderiv ℝ (fun w ↦ ‖f w‖ ^ p * Real.exp (-p * φ w)) z‖ ≤
          K * weightedIntegral φ p (volume.restrict (ball z 1)) f
```

Notes. `lemma_grad` needs neither `f z ≠ 0` nor differentiability of `φ`: where `F` is not
differentiable Lean's `fderiv` is `0`; where it is, the bound follows from `lemma_lipschitz`
(N-04). The estimates are local, so `f` is only assumed entire. `BD.local_contDiff_lipschitz`
(the engine in [OS98]'s formalization) is `private` there: M02 re-derives the local Lipschitz
estimate from the public `BD.exists_local_holo_approx_deriv`, `BD.exists_local_pointwise_bound`
and `BD.exists_smooth_mollification`.

### M03 (`Carleson.lean`)

```lean
/-- Fubini: `∫ (∫_{D(z,1)} G dm) dμ(z) ≤ sup_w μ(D(w,1)) ∫ G dm`. -/
theorem lintegral_setLIntegral_ball_le {μ : Measure ℂ} {C : ℝ≥0∞} (hC : ∀ z : ℂ, μ (ball z 1) ≤ C)
    {G : ℂ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, ∫⁻ w in ball z 1, G w ∂μ ≤ C * ∫⁻ w, G w

/-- Carleson inequality with constant `≲ sup_z μ(D(z,1))` (p. 563). -/
theorem weightedIntegral_le_of_ball_le (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ (μ : Measure ℂ) (C : ℝ≥0∞), (∀ z : ℂ, μ (ball z 1) ≤ C) →
        ∀ f : ℂ → ℂ, Differentiable ℂ f →
          weightedIntegral φ p μ f ≤ K * C * weightedIntegral φ p volume f

/-- Carleson measures of `𝓕^p_φ` (p. 563). -/
theorem isCarlesonMeasure_iff {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℂ) :
    IsCarlesonMeasure φ p μ ↔ ∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C
```

### M04 (`Grid.lean`, `Discretization.lean`)

`Grid.lean` (pure geometry and measure theory of the grid, `0 < r`): measurability of
`gridSquare`; the squares are pairwise disjoint and cover `ℂ`; `dist z w ≤ √2 r` in a square;
`volume (gridSquare r z₀ j k) = ofReal (r ^ 2)`; `bigSquare r z₀ N j k` is the half-open square
of side `N r` with corner `z₀ + r (j + k i)`, its volume is `ofReal ((N r)^2)`; every disc
`ball w ρ` meets at most `(2ρ/r + 2)²` squares and contains the squares that meet `ball w (ρ - √2 r)`;
`lintegral` over `ℂ` as a `tsum` over the squares; `heavyCount ≤ N²`; `heavyCount` as the number of
heavy squares, additivity over blocks.

`Discretization.lean`:

```lean
/-- Discretization on a grid (pp. 564–565): replacing `μ` on each little square by its mass at a
point within distance `1/2` of the square changes `∫ F dμ` by at most `K r' sup μ(D(z,1)) ‖f‖^p`,
where `r'` bounds the distance from the point to the points of the square. -/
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
              weightedIntegral φ p μ f + K * C * ENNReal.ofReal ρ * weightedIntegral φ p volume f)
```

(The author of M04 may adjust the exact form of this statement — it is an interface for M06 only
— provided M06's author is told; main results below are not adjustable.)

### M05–M08: main results

```lean
/-- **Corrected Theorem** (N-02). -/
theorem sampling_measure_iff {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℂ) :
    IsSamplingMeasure φ p μ ↔
      (∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C) ∧
        ∃ Γ : Set ℂ, IsSeparated Γ ∧ criticalDensity < lowerDensity ν Γ ∧
          ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η)

/-- **Theorem (p. 561), "only if"**: necessity of the density condition (1), for every grid of
small side. -/
theorem densityCondition_of_isSamplingMeasure {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ z₀ : ℂ,
      ∃ N : ℕ, 0 < N ∧ DensityCondition ν μ r z₀ N δ

/-- The classical Bargmann–Fock weight `φ = |z|²`: `Δφ = 4`. -/
theorem isBoundedLapWeight_normSq :
    IsBoundedLapWeight (fun z : ℂ ↦ ‖z‖ ^ 2) ((4 : ℝ≥0∞) • volume) 4 4

/-- **The "if" direction of the printed Theorem (p. 561) is false** (N-01). -/
theorem printed_theorem_false :
    ∃ μ : Measure ℂ, (∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C) ∧
      DensityCondition ((4 : ℝ≥0∞) • volume) μ 1 0 1 1 ∧
      ∀ p : ℝ, 1 ≤ p → ¬ IsSamplingMeasure (fun z : ℂ ↦ ‖z‖ ^ 2) p μ

/-- **Corollary** (Janson–Peetre–Rochberg, p. 562). -/
theorem corollary_JPR {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {E : Set ℂ} (hE : MeasurableSet E) :
    IsReverseCarlesonMeasure φ p (volume.restrict E) ↔ IsRelativelyDense E

/-- **Remark (p. 562)**: erasing the mass of a sampling measure on a strip. -/
theorem isSamplingMeasure_restrict_compl_strip {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) {u : ℂ} (hu : ‖u‖ = 1) (c W : ℝ) :
    IsSamplingMeasure φ p (μ.restrict (strip u c W)ᶜ)
```

The proofs of M05–M08 are in the module documents; the mathematical outline, checked by an
independent referee (`reviews/rv0_counterexample.md`), is:

* **Sufficiency (M05).** Upper inequality: `weightedIntegral_le_of_ball_le`. Lower: `theoremA`
  makes `Γ` a sampling sequence, `∑_Γ F(γ) ≥ K⁻¹ ‖f‖^p`; with `C` from `oscillation_sum` choose
  `η₁ < sep/2`, `η₁ ≤ 1/2`, `C η₁ ≤ 1/(2K)`, `δ₁ ≤ μ(ball γ η₁)` for all `γ`; let `q γ` minimise
  `F` on `closedBall γ η₁`. The closed balls are disjoint, hence
  `∫ F dμ ≥ ∑_γ μ(closedBall γ η₁) F(q γ) ≥ δ₁ (∑_γ F(γ) − C η₁ ‖f‖^p) ≥ δ₁/(2K) ‖f‖^p`.
* **Necessity (M06).** `μ(D(z,1)) ≤ C` from `isCarlesonMeasure_iff`. Dyadic grids of side
  `2^{-k}`, `k ≥ 0`, with common vertex `0`; a level-`k` square is *light* if its mass is
  `< ε 8^{-k}`; `L` = union of all light squares, `P = Lᶜ`. Then `μ(L ∩ D(w,1)) ≤ c ε`, so for small
  `ε` the measure `μ.restrict P` still satisfies the lower inequality with constant `2K`, and every
  `z ∈ P` has `μ(closedBall z (√2 2^{-k})) ≥ ε 8^{-k}` for all `k`. On a grid of small side `σ` pick
  `p_s ∈ P ∩ s` in every square `s` meeting `P`; by the discretization lemma `Γ₀ = {p_s}` is a
  sampling sequence; `theoremA` gives a separated `Γ ⊆ Γ₀ ⊆ P` with `D⁻(Γ) > 1/(2π)`.
* **Necessity of (1) (M06, pp. 564–565).** Heavy/light splitting at scale `r` and threshold
  `δ = c r²`, discretization at the centres, `theoremA`, and disc density ⟹ square counts.
* **Counterexample (M07).** N-01, using only the "only if" part of `theoremA`.
* **Corollary and strip (M08).** From `sampling_measure_iff`.

## 5. NOTEBOOK

`NOTEBOOK.md` (repository root) collects the mistakes, gaps, clarifications and simplifications
found in the source (N-xx), with journal page, printed form, correction and justification.
Blueprint authors, referees and implementers report candidates in their documents; the
coordinator numbers them. Already recorded: N-01, N-02 (above); N-03: the Lemma is quoted from
[OS98], where it is stated with the global norm, and its gradient part is false for exponents
`< 1` and needs `φ` differentiable; N-04: on p. 564 the estimate `|F(z) − F(w)| ≲ r ∫_{D(z,1)} F`
for `|z − w| ≤ r < 1/2` does not follow from the Lemma as stated (the discs `D(ζ,1)`, `ζ ∈ [z,w]`,
are not inside `D(z,1)`), nor through zeros of `f` when `p = 1`; it is proved directly; N-05:
`m > 0` is implicit in "`m < Δφ < M`"; N-06: normalisation `Δ` vs `∂²/∂z∂z̄` between this paper
(`1/(2π)`) and [OS98] (`2/π`).
