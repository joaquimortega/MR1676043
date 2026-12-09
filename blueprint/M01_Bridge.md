# M01 — `Bridge.lean`: translation to the formalization of [OS98]

**Paper pages.** p. 561 (Theorem A and the definition of sampling sequences), p. 563 ("any single
point is an interpolating sequence by itself"), and the conventions of p. 559.

**Depends on.**

* M00 `Defs.lean`: all the definitions.
* `BD` (vendored, public declarations only): `BD.theorem1` (`BeurlingDensity/Sufficiency.lean`),
  `BD.exists_uniform_peak` (`BeurlingDensity/BergmanAndDbar.lean`), `BD.local_oscillation_sum`
  (`BeurlingDensity/LocalEstimates.lean`), `BD.ennreal_mul_liminf`
  (`BeurlingDensity/Regularization/RadialAux.lean`), the definitions of
  `BeurlingDensity/Defs.lean`; `BOC.IsSeparated.countable`
  (`BerndtssonOrtegaCerda/Geometry/Separated.lean`).

**Provides** (everything is in `namespace SM`).

* Pinned (README §4): `IsBoundedLapWeight.toBD`, `memFock_iff_bd` (**see Requests, item 1: not
  provable as pinned**), `isSamplingSeq_iff_bd`, `theoremA`, `weightedIntegral_countMeasure`,
  `exists_peak`, `oscillation_sum`.
* The integrand: `norm_rpow_mul_exp_eq`, `ofReal_norm_rpow_mul_exp`,
  `continuous_norm_rpow_mul_exp`, `continuous_ofReal_norm_rpow_mul_exp`,
  `measurable_ofReal_norm_rpow_mul_exp`.
* `weightedIntegral`: `weightedIntegral_mono_measure`, `weightedIntegral_restrict_le`,
  `weightedIntegral_restrict_mono`, `weightedIntegral_anti_weight`,
  `weightedIntegral_add_measure`, `weightedIntegral_smul_measure`, `weightedIntegral_sum_measure`,
  `weightedIntegral_restrict_add_compl`, `weightedIntegral_dirac`.
* Norms of `BD` as `p`-th roots: `weightedIntegral_eq_eLpNorm_rpow` (any measure),
  `weightedIntegral_volume_eq_fockNorm_rpow`, `fockNorm_eq_weightedIntegral_rpow`,
  `tsum_eq_seqNorm_rpow`, `weightedIntegral_countMeasure_eq_seqNorm_rpow`,
  `rpow_le_coe_rpow_mul_rpow_iff`.
* Weights and Fock spaces: `IsBoundedLapWeight.M_pos`, `memFock_iff_bd_of_continuous`.
* Separation and densities: `isSeparated_iff_bd`, `isFiniteUnionSeparated_iff_bd`,
  `IsSeparated.countable`, `bd_criticalDensity_eq`, `bd_densityQuot_smul`,
  `bd_lowerDensity_smul`, `criticalDensity_lt_lowerDensity_iff_bd`, `lowerDensity_mono`.

**Status.** Every declaration of the file is fully proved, except the pinned `memFock_iff_bd`,
which is kept verbatim with `sorry` because it is not provable (Requests, item 1); nothing uses
it.

## 0. Overview

The paper quotes three results from [OS98]: Theorem A (p. 561), the Lemma (p. 563; module M02) and
the existence of uniformly bounded peak functions (p. 563, via [BO95]). The corrected Theorem
(README N-02) needs in addition the stability of sampling sums, equation (3.4) of [OS98]. All of
them are formalized in the vendored library `BeurlingDensity` (namespace `BD`), with different
conventions:

| | this project (`SM`) | [OS98] (`BD`) |
|---|---|---|
| Laplacian | standard `Δ` | `paperLap = Δ/4 = ∂²/∂z∂z̄` |
| weight | `(φ, ν)`, `m·dm ≤ ν ≤ M·dm` | `(φ, ν/4)`, bounds `m/4`, `M/4` |
| critical density | `1/(2π)` | `2/π` |
| exponent | `p : ℝ`, `1 ≤ p` | `ENNReal.ofReal p` |
| size of `f` | `weightedIntegral φ p volume f = ∫ ‖f‖^p e^{-pφ}` | `fockNorm = (∫ ‖f e^{-φ}‖^p)^{1/p}` |
| sampling | `K⁻¹ ‖f‖^p ≤ ∑_Γ F ≤ K ‖f‖^p` | `C⁻¹ · seqNorm ≤ fockNorm ≤ C · seqNorm` |

There is no mathematical content beyond this bookkeeping; the route is the paper's (it quotes
the results).

Two points of the bookkeeping deserve attention.

* **Measurability.** `BD.fockNorm φ q f` is an `eLpNorm`, and Mathlib's `eLpNorm g q μ` is `∞`
  when `g` is not a.e. strongly measurable, whereas `SM.weightedIntegral` is a bare `∫⁻`. The
  identity `weightedIntegral φ p μ f = eLpNorm (f e^{-φ}) (ofReal p) μ ^ p` therefore needs
  `φ` and `f` continuous (`weightedIntegral_eq_eLpNorm_rpow`). This is why `memFock_iff_bd`
  cannot be proved without a hypothesis on `φ`. The sequence norms are `tsum`s on both sides and
  need nothing.
* **Division in `ℝ≥0∞`.** `n / (4⁻¹ · b) = 4 · (n / b)` holds for *all* `n, b ∈ [0, ∞]`
  (`ENNReal.mul_inv` only needs the scalar `4⁻¹` to be finite and non-zero), so
  `BD.densityQuot (4⁻¹ • ν) Γ r z = 4 * (#(Γ ∩ D(z,r)) / ν (D(z,r)))` without any case
  distinction on `ν (ball z r) ∈ {0, ∞}` or on the sign of `r` (`bd_densityQuot_smul`). Then
  `4 * ⨅ = ⨅ 4 *` (`ENNReal.mul_iInf_of_ne`) and `4 * liminf = liminf 4 *`
  (`BD.ennreal_mul_liminf`), and `ofReal (2/π) = 4 * ofReal (1/(2π))`.

## 1. The integrand — all proved

* `norm_rpow_mul_exp_eq`: `‖a‖^p e^{-px} = (‖a‖ e^{-x})^p` (`Real.mul_rpow`, `Real.exp_mul`).
* `ofReal_norm_rpow_mul_exp`: `ofReal (‖a‖^p e^{-px}) = ‖a · e^{-x}‖ₑ ^ p` for `p ≥ 0`.
* `continuous_norm_rpow_mul_exp`, `continuous_ofReal_norm_rpow_mul_exp`,
  `measurable_ofReal_norm_rpow_mul_exp`: for `φ`, `f` continuous and `p ≥ 0`.

## 2. Elementary properties of `weightedIntegral` — all proved

One line each from `lintegral_mono'`, `lintegral_add_measure`, `lintegral_smul_measure`,
`lintegral_sum_measure`, `lintegral_add_compl`, `lintegral_dirac`. None needs any measurability
of the integrand (`lintegral_add_compl` needs the set measurable).
`weightedIntegral_countMeasure` (pinned): `countMeasure Γ = Measure.sum (fun γ : Γ ↦ dirac γ)`,
then `lintegral_sum_measure` and `lintegral_dirac`; it holds for every `Γ` (also uncountable) and
every `φ`, `f`.

## 3. Norms of [OS98] as `p`-th roots — all proved

* `weightedIntegral_eq_eLpNorm_rpow` (`φ`, `f` continuous, `p > 0`, any `μ`):
  `eLpNorm_eq_lintegral_rpow_eNorm_toReal`, `(ofReal p).toReal = p`, `(x^{1/p})^p = x`.
* `weightedIntegral_volume_eq_fockNorm_rpow`, `fockNorm_eq_weightedIntegral_rpow`: unfold
  `BD.fockNorm` (`ofReal p ≠ ∞`).
* `tsum_eq_seqNorm_rpow`, `weightedIntegral_countMeasure_eq_seqNorm_rpow`: unfold `BD.seqNorm`;
  no hypothesis on `φ`, `f`, `Γ`.
* `rpow_le_coe_rpow_mul_rpow_iff`: `a^p ≤ C^p b^p ↔ a ≤ C b`.

## 4. Weights and Fock spaces

* `IsBoundedLapWeight.toBD` (pinned) — proved. Continuity is the same field; local finiteness of
  `4⁻¹ • ν` is `Measure.isLocallyFiniteMeasure_smul`; the distributional identity is
  `∫ φ · (Δχ/4) = (1/4) ∫ φ Δχ = (1/4) ∫ χ dν = ∫ χ d(ν/4)` (`integral_smul_measure`); the bounds
  are `ofReal (m/4) = 4⁻¹ · ofReal m` and monotonicity of multiplication.
* `memFock_iff_bd_of_continuous` — proved: from `weightedIntegral_volume_eq_fockNorm_rpow` and
  `ENNReal.rpow_lt_top_iff_of_pos`.
* `memFock_iff_bd` (pinned) — **left `sorry`; not provable** (Requests, item 1).

## 5. Separation and densities — all proved

`isSeparated_iff_bd`, `isFiniteUnionSeparated_iff_bd` are `Iff.rfl` (the definitions are
syntactically the same). `bd_criticalDensity_eq`, `bd_densityQuot_smul`, `bd_lowerDensity_smul`,
`criticalDensity_lt_lowerDensity_iff_bd`: see the overview. `lowerDensity_mono`:
`Filter.liminf_le_liminf`, `iInf_mono`, monotonicity of `encard`.

## 6. Sampling sequences and Theorem A — proved

* `isSamplingSeq_iff_bd` (pinned). With `W = ‖f‖^p_{φ,p} = N^p` (`N = BD.fockNorm`) and
  `S = ∑_Γ F = s^p` (`s = BD.seqNorm`): from `K` take `C = K^{1/p}` (then `S ≤ K W ⟺ s ≤ C N`
  and `K⁻¹ W ≤ S ⟺ N ≤ C s`); from `C` take `K = C^p`. Uses
  `ENNReal.inv_mul_le_iff`, `rpow_le_coe_rpow_mul_rpow_iff`, `memFock_iff_bd_of_continuous`.
* `theoremA` (pinned): `isSamplingSeq_iff_bd`, `BD.theorem1` for the weight `hφ.toBD` and the
  exponent `ofReal p` (`1 ≤ ofReal p`, `ofReal p ≠ ∞`), and
  `criticalDensity_lt_lowerDensity_iff_bd`.

## 7. Peak functions and stability of sampling sums — proved

* `exists_peak` (pinned): `BD.exists_uniform_peak` gives `C` and, for each `z`, `f` with
  `f z = e^{φ z}` and `BD.fockNorm ≤ C`; then `‖f z‖^p e^{-pφ z} = (e^{φ z} e^{-φ z})^p = 1` and
  `‖f‖^p ≤ C^p =: K`.
* `oscillation_sum` (pinned): `BD.local_oscillation_sum` with `(ofReal p).toReal = p` and
  `fockNorm^p = weightedIntegral`.

## 8. Lean statements

Verbatim from `SamplingMeasures/Bridge.lean` (`namespace SM`;
`open MeasureTheory Metric Set Filter`; `open scoped ENNReal NNReal Topology`).

```lean
/-! ## The integrand `|f|^p e^{-pφ}` -/

/-- `|a|^p e^{-px} = (|a| e^{-x})^p`. -/
theorem norm_rpow_mul_exp_eq (p : ℝ) (a : ℂ) (x : ℝ) :
    ‖a‖ ^ p * Real.exp (-p * x) = (‖a‖ * Real.exp (-x)) ^ p

/-- The integrand of this paper is the `p`-th power of the integrand of [OS98]. -/
theorem ofReal_norm_rpow_mul_exp {p : ℝ} (hp : 0 ≤ p) (a : ℂ) (x : ℝ) :
    ENNReal.ofReal (‖a‖ ^ p * Real.exp (-p * x)) = ‖a * (Real.exp (-x) : ℂ)‖ₑ ^ p

/-- `|f|^p e^{-pφ}` is continuous when `φ` and `f` are. -/
theorem continuous_norm_rpow_mul_exp {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ} (hp : 0 ≤ p)
    {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous fun z ↦ ‖f z‖ ^ p * Real.exp (-p * φ z)

/-- The `ℝ≥0∞`-valued integrand of `weightedIntegral` is continuous when `φ` and `f` are. -/
theorem continuous_ofReal_norm_rpow_mul_exp {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ}
    (hp : 0 ≤ p) {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous fun z ↦ ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z))

/-- The `ℝ≥0∞`-valued integrand of `weightedIntegral` is measurable when `φ` and `f` are
continuous. -/
theorem measurable_ofReal_norm_rpow_mul_exp {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ}
    (hp : 0 ≤ p) {f : ℂ → ℂ} (hf : Continuous f) :
    Measurable fun z ↦ ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z))

/-! ## Elementary properties of `weightedIntegral` -/

/-- `weightedIntegral` is monotone in the measure. -/
theorem weightedIntegral_mono_measure {μ μ' : Measure ℂ} (h : μ ≤ μ') (φ : ℂ → ℝ) (p : ℝ)
    (f : ℂ → ℂ) : weightedIntegral φ p μ f ≤ weightedIntegral φ p μ' f

/-- Restricting the measure decreases `weightedIntegral`. -/
theorem weightedIntegral_restrict_le (φ : ℂ → ℝ) (p : ℝ) (μ : Measure ℂ) (s : Set ℂ)
    (f : ℂ → ℂ) : weightedIntegral φ p (μ.restrict s) f ≤ weightedIntegral φ p μ f

/-- `weightedIntegral` is monotone in the set of integration. -/
theorem weightedIntegral_restrict_mono {s t : Set ℂ} (h : s ⊆ t) (φ : ℂ → ℝ) (p : ℝ)
    (μ : Measure ℂ) (f : ℂ → ℂ) :
    weightedIntegral φ p (μ.restrict s) f ≤ weightedIntegral φ p (μ.restrict t) f

/-- `weightedIntegral` is antitone in the weight. -/
theorem weightedIntegral_anti_weight {φ ψ : ℂ → ℝ} (h : ∀ z, φ z ≤ ψ z) {p : ℝ} (hp : 0 ≤ p)
    (μ : Measure ℂ) (f : ℂ → ℂ) : weightedIntegral ψ p μ f ≤ weightedIntegral φ p μ f

/-- `weightedIntegral` is additive in the measure. -/
theorem weightedIntegral_add_measure (φ : ℂ → ℝ) (p : ℝ) (μ μ' : Measure ℂ) (f : ℂ → ℂ) :
    weightedIntegral φ p (μ + μ') f = weightedIntegral φ p μ f + weightedIntegral φ p μ' f

/-- `weightedIntegral` is homogeneous in the measure. -/
theorem weightedIntegral_smul_measure (φ : ℂ → ℝ) (p : ℝ) (c : ℝ≥0∞) (μ : Measure ℂ)
    (f : ℂ → ℂ) : weightedIntegral φ p (c • μ) f = c * weightedIntegral φ p μ f

/-- `weightedIntegral` of a sum of measures. -/
theorem weightedIntegral_sum_measure {ι : Type*} (φ : ℂ → ℝ) (p : ℝ) (μ : ι → Measure ℂ)
    (f : ℂ → ℂ) :
    weightedIntegral φ p (Measure.sum μ) f = ∑' i, weightedIntegral φ p (μ i) f

/-- Splitting `weightedIntegral` over a measurable set and its complement. -/
theorem weightedIntegral_restrict_add_compl (φ : ℂ → ℝ) (p : ℝ) (μ : Measure ℂ) {s : Set ℂ}
    (hs : MeasurableSet s) (f : ℂ → ℂ) :
    weightedIntegral φ p (μ.restrict s) f + weightedIntegral φ p (μ.restrict sᶜ) f =
      weightedIntegral φ p μ f

/-- `weightedIntegral` with respect to a Dirac mass. -/
theorem weightedIntegral_dirac (φ : ℂ → ℝ) (p : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    weightedIntegral φ p (Measure.dirac a) f =
      ENNReal.ofReal (‖f a‖ ^ p * Real.exp (-p * φ a))

/-- `∫ |f|^p e^{-pφ} d(∑_{γ ∈ Γ} δ_γ) = ∑_{γ ∈ Γ} |f(γ)|^p e^{-pφ(γ)}`. -/
theorem weightedIntegral_countMeasure (φ : ℂ → ℝ) (p : ℝ) (Γ : Set ℂ) (f : ℂ → ℂ) :
    weightedIntegral φ p (countMeasure Γ) f =
      ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ p * Real.exp (-p * φ γ))

/-! ## Norms of [OS98] as `p`-th roots -/

/-- `∫ |f|^p e^{-pφ} dμ` is the `p`-th power of the `L^p(μ)` norm of `f e^{-φ}`. -/
theorem weightedIntegral_eq_eLpNorm_rpow {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ} (hp : 0 < p)
    {f : ℂ → ℂ} (hf : Continuous f) (μ : Measure ℂ) :
    weightedIntegral φ p μ f =
      eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) (ENNReal.ofReal p) μ ^ p

/-- `‖f‖^p_{φ,p}` of this paper is the `p`-th power of the norm `BD.fockNorm` of [OS98]. -/
theorem weightedIntegral_volume_eq_fockNorm_rpow {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ}
    (hp : 0 < p) {f : ℂ → ℂ} (hf : Continuous f) :
    weightedIntegral φ p volume f = BD.fockNorm φ (ENNReal.ofReal p) f ^ p

/-- The norm `BD.fockNorm` of [OS98] is the `p`-th root of `‖f‖^p_{φ,p}`. -/
theorem fockNorm_eq_weightedIntegral_rpow {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ}
    (hp : 0 < p) {f : ℂ → ℂ} (hf : Continuous f) :
    BD.fockNorm φ (ENNReal.ofReal p) f = weightedIntegral φ p volume f ^ p⁻¹

/-- `∑_{γ ∈ Γ} |f(γ)|^p e^{-pφ(γ)}` is the `p`-th power of the sequence norm `BD.seqNorm` of
[OS98]. -/
theorem tsum_eq_seqNorm_rpow (φ : ℂ → ℝ) {p : ℝ} (hp : 0 < p) (Γ : Set ℂ) (f : ℂ → ℂ) :
    ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ p * Real.exp (-p * φ γ)) =
      BD.seqNorm φ (ENNReal.ofReal p) Γ f ^ p

/-- `∫ |f|^p e^{-pφ} d(∑_{γ ∈ Γ} δ_γ)` is the `p`-th power of the sequence norm of [OS98]. -/
theorem weightedIntegral_countMeasure_eq_seqNorm_rpow (φ : ℂ → ℝ) {p : ℝ} (hp : 0 < p)
    (Γ : Set ℂ) (f : ℂ → ℂ) :
    weightedIntegral φ p (countMeasure Γ) f = BD.seqNorm φ (ENNReal.ofReal p) Γ f ^ p

/-- `a^p ≤ C^p b^p ↔ a ≤ C b` in `ℝ≥0∞`, for `p > 0`. -/
theorem rpow_le_coe_rpow_mul_rpow_iff {p : ℝ} (hp : 0 < p) (C : ℝ≥0) (a b : ℝ≥0∞) :
    a ^ p ≤ ((C ^ p : ℝ≥0) : ℝ≥0∞) * b ^ p ↔ a ≤ C * b

/-! ## Weights and Fock spaces -/

/-- The upper bound `M` of a bounded-Laplacian weight is positive. -/
theorem IsBoundedLapWeight.M_pos {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) : 0 < M

/-- A weight of this paper is a weight of [OS98] after dividing the Laplacian measure by `4`. -/
theorem IsBoundedLapWeight.toBD {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) :
    BD.IsBoundedLapWeight φ ((4 : ℝ≥0∞)⁻¹ • ν) (m / 4) (M / 4)

/-- Membership in `𝓕^p_φ` agrees with that of [OS98]. -/
theorem memFock_iff_bd {φ : ℂ → ℝ} {p : ℝ} (hp : 1 ≤ p) (f : ℂ → ℂ) :
    MemFock φ p f ↔ BD.MemFock φ (ENNReal.ofReal p) f

/-- Membership in `𝓕^p_φ` agrees with that of [OS98], for a continuous weight. -/
theorem memFock_iff_bd_of_continuous {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ} (hp : 0 < p)
    (f : ℂ → ℂ) : MemFock φ p f ↔ BD.MemFock φ (ENNReal.ofReal p) f

/-! ## Separation and densities -/

/-- Uniform separation is the same notion as in [OS98]. -/
theorem isSeparated_iff_bd (Γ : Set ℂ) : IsSeparated Γ ↔ BD.IsSeparated Γ

/-- Finite unions of uniformly separated sequences are the same notion as in [OS98]. -/
theorem isFiniteUnionSeparated_iff_bd (Γ : Set ℂ) :
    IsFiniteUnionSeparated Γ ↔ BD.IsFiniteUnionSeparated Γ

/-- A uniformly separated sequence is countable. -/
theorem IsSeparated.countable {Γ : Set ℂ} (hΓ : IsSeparated Γ) : Γ.Countable

/-- The critical density `2/π` of [OS98] is `4` times the critical density `1/(2π)` of this
paper. -/
theorem bd_criticalDensity_eq : BD.criticalDensity = 4 * criticalDensity

/-- The density quotient of [OS98] for the measure `ν / 4` is `4` times the density quotient of
this paper.  It holds for all values of `ν (ball z r)`, including `0` and `∞`, and all `r`. -/
theorem bd_densityQuot_smul (ν : Measure ℂ) (Γ : Set ℂ) (r : ℝ) (z : ℂ) :
    BD.densityQuot ((4 : ℝ≥0∞)⁻¹ • ν) Γ r z =
      4 * (((Γ ∩ ball z r).encard : ℝ≥0∞) / ν (ball z r))

/-- The lower density of [OS98] for the measure `ν / 4` is `4` times the lower density of this
paper. -/
theorem bd_lowerDensity_smul (ν : Measure ℂ) (Γ : Set ℂ) :
    BD.lowerDensity ((4 : ℝ≥0∞)⁻¹ • ν) Γ = 4 * lowerDensity ν Γ

/-- The density condition of Theorem A is the density condition of Theorem 1 of [OS98]. -/
theorem criticalDensity_lt_lowerDensity_iff_bd (ν : Measure ℂ) (Γ : Set ℂ) :
    criticalDensity < lowerDensity ν Γ ↔
      BD.criticalDensity < BD.lowerDensity ((4 : ℝ≥0∞)⁻¹ • ν) Γ

/-- The lower density is monotone in the sequence. -/
theorem lowerDensity_mono (ν : Measure ℂ) {Γ Γ' : Set ℂ} (h : Γ ⊆ Γ') :
    lowerDensity ν Γ ≤ lowerDensity ν Γ'

/-! ## Sampling sequences and Theorem A -/

/-- Sampling sequences agree with those of [OS98]. -/
theorem isSamplingSeq_iff_bd {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (Γ : Set ℂ) :
    IsSamplingSeq φ p Γ ↔ BD.IsSampling φ (ENNReal.ofReal p) Γ

/-- **Theorem A** (p. 561; Theorem 1 of [OS98]).  A sequence `Γ` is a sampling sequence for
`𝓕^p_φ` (`1 ≤ p < ∞`) if and only if it is a finite union of uniformly separated sequences and
contains a uniformly separated subsequence `Γ'` with
`liminf_{r → ∞} inf_z #(D(z, r) ∩ Γ') / ∫_{D(z, r)} Δφ > 1 / (2π)`. -/
theorem theoremA {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (Γ : Set ℂ) :
    IsSamplingSeq φ p Γ ↔
      IsFiniteUnionSeparated Γ ∧
        ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity ν Γ'

/-! ## Peak functions and stability of sampling sums -/

/-- Uniform peak functions (p. 563: "any single point is an interpolating sequence by itself"):
there is `K` such that for every `z` some `f ∈ 𝓕^p_φ` has `|f(z)|^p e^{-pφ(z)} = 1` and
`‖f‖^p_{φ,p} ≤ K`. -/
theorem exists_peak {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ z : ℂ, ∃ f : ℂ → ℂ, MemFock φ p f ∧
      ‖f z‖ ^ p * Real.exp (-p * φ z) = 1 ∧ weightedIntegral φ p volume f ≤ K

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
          ENNReal.ofReal (C * η) * weightedIntegral φ p volume f
```

## 9. NOTEBOOK candidates

1. **(p. 561, Theorem A; p. 559 — normalisation of `Δ`; confirms N-06.)** The paper never says
   which Laplacian it uses. Theorem 1 of [OS98] is stated with `Δ = ∂²/∂z∂z̄` and the critical
   value `2/π` (`BD.theorem1`, `BD.criticalDensity`, `BD.paperLap`). Printed here:
   `liminf inf #(D(z,r) ∩ Γ') / ∫_{D(z,r)} Δφ > 1/(2π)`. Since `Δ_std = 4 ∂²/∂z∂z̄`,
   `# / ∫ Δ_std φ = (1/4) · # / ∫ ∂∂̄φ`, and `(1/4)(2/π) = 1/(2π)`: the printed constant is correct
   exactly for the standard Laplacian. Check on `φ = |z|²`, `p = 2` (the classical
   Bargmann–Fock space with weight `e^{-2|z|²}`, critical density `2/π` points per unit area):
   `Δ_std φ = 4`, `#/(4πr²) > 1/(2π) ⟺ #/(πr²) > 2/π`. Formally: `bd_lowerDensity_smul`,
   `bd_criticalDensity_eq`. Clarification, not an error.
2. **(p. 561, "sampling sequences (i.e. sequences Γ such that μ = ∑ δ_γ is a sampling
   measure)".)** In [OS98] a sampling sequence is defined by `‖f|Γ‖_{φ,p} ≃ ‖f‖_{φ,p}` (norms,
   constant `C`), here by `∑_Γ |f|^p e^{-pφ} ≃ ‖f‖^p_{φ,p}` (`p`-th powers, constant `K = C^p`).
   The two definitions agree (`isSamplingSeq_iff_bd`). A "sequence" is a set of distinct points
   in both formalizations, as in [OS98]; with repeated points `∑ δ_γ` would count multiplicity.
   Clarification.
3. **(p. 563, "any single point `z_n` is an interpolating sequence by itself (see [BO95]),
   therefore there are functions `f_n` such that `‖f_n‖_{p,φ} ≲ 1` and
   `|f_n(z_n)|^p e^{-pφ(z_n)} = 1`".)** (a) What is used is not that a point is interpolating
   (trivial) but that the interpolation constant is bounded independently of the point; this is
   `BD.exists_uniform_peak` (`BeurlingDensity/BergmanAndDbar.lean`), here `exists_peak`.
   (b) Typo: `‖f_n‖_{p,φ}` should be `‖f_n‖_{φ,p}` (notation of p. 559). This sentence belongs
   to M03's pages; it is recorded here because `exists_peak` is its formal content.

## 10. Requests

1. **README §4, `memFock_iff_bd` is not provable as pinned** (and it is false, since
   non-measurable sets exist). Pinned:

   ```lean
   theorem memFock_iff_bd {φ : ℂ → ℝ} {p : ℝ} (hp : 1 ≤ p) (f : ℂ → ℂ) :
       MemFock φ p f ↔ BD.MemFock φ (ENNReal.ofReal p) f
   ```

   Nothing is assumed on `φ`. `BD.fockNorm φ (ofReal p) f` is
   `eLpNorm (fun z ↦ f z * exp (-φ z)) (ofReal p) volume`, and in this Mathlib
   (`Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean`, `def eLpNorm`) `eLpNorm g q μ = ∞`
   whenever `g` is not `AEStronglyMeasurable`; `SM.weightedIntegral` is a bare lower integral
   `∫⁻`. Counterexample: `V ⊆ ℂ` not null-measurable, `φ = ‖z‖² + 1_V`, `f = 1`, `p = 1`. Then
   `weightedIntegral φ 1 volume 1 ≤ ∫ e^{-‖z‖²} dm < ∞` (monotonicity of `∫⁻` needs no
   measurability), so `MemFock φ 1 1`; but `z ↦ e^{-φ z}` is not a.e. measurable, so
   `BD.fockNorm φ 1 1 = ∞` and `BD.MemFock φ 1 1` fails. (Only the direction `→` fails.)
   Checked in Lean (the following file compiles with `lake env lean` at this commit; it is not
   part of the project): from the pinned statement for `f = 1`, `p = 1` and a finite integral
   one derives the a.e. strong measurability of `e^{-φ}`, and the integral is finite for every
   `φ ≥ ψ` with `∫ e^{-ψ} < ∞`, whatever the measurability of `φ`.

   ```lean
   import SamplingMeasures.Bridge
   open MeasureTheory
   open scoped ENNReal

   /-- If the pinned `memFock_iff_bd` held for a weight `φ` (with `f = 1`, `p = 1`) for which the
   integral is finite, then `e^{-φ}` would be a.e. strongly measurable. -/
   example (φ : ℂ → ℝ)
       (h : SM.MemFock φ 1 (fun _ ↦ 1) ↔ BD.MemFock φ (ENNReal.ofReal 1) (fun _ ↦ 1))
       (hfin : SM.weightedIntegral φ 1 volume (fun _ ↦ 1) < ∞) :
       AEStronglyMeasurable (fun z ↦ (1 : ℂ) * (Real.exp (-φ z) : ℂ)) volume := by
     have h1 : BD.MemFock φ (ENNReal.ofReal 1) (fun _ ↦ 1) := h.1 ⟨differentiable_const _, hfin⟩
     by_contra hne
     have h2 := h1.2
     simp only [BD.fockNorm, ENNReal.ofReal_ne_top, eLpNorm, hne, ↓reduceIte] at h2
     exact lt_irrefl _ h2

   /-- The integral is finite as soon as `φ ≥ ψ` for some `ψ` with finite integral (for instance
   `ψ = ‖z‖²`); no measurability of `φ` is involved. -/
   example (φ ψ : ℂ → ℝ) (hle : ∀ z, ψ z ≤ φ z)
       (hfin : SM.weightedIntegral ψ 1 volume (fun _ ↦ 1) < ∞) :
       SM.weightedIntegral φ 1 volume (fun _ ↦ 1) < ∞ :=
     (SM.weightedIntegral_anti_weight hle zero_le_one _ _).trans_lt hfin
   ```

   **Proposed fix** (one binder; it is the companion lemma already in the file):

   ```lean
   theorem memFock_iff_bd {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ} (hp : 1 ≤ p) (f : ℂ → ℂ) :
       MemFock φ p f ↔ BD.MemFock φ (ENNReal.ofReal p) f
   ```

   proved by `memFock_iff_bd_of_continuous hφ (by linarith) f` (the companion is stated with
   `0 < p`). (`Measurable φ` would also suffice; `Continuous φ` is what `IsSubharmonicWeight`
   provides.) Until the coordinator decides, the file keeps the pinned statement verbatim with
   `sorry` and a comment, and **no proof uses it**: all the other pinned statements have
   `IsBoundedLapWeight φ ν m M` among their hypotheses, so continuity is available through
   `hφ.subharmonic.continuous`, and they are proved through `memFock_iff_bd_of_continuous`.
   Other modules should call `memFock_iff_bd_of_continuous hφ.subharmonic.continuous`. When the
   pinned statement is corrected, the companion can be deleted or kept as the `0 < p` version.
2. **`VENDORED.md`, "What is used"** (file not owned by this module; not edited). The list
   should also mention the declarations actually called by M01 and M02 that are not in it:
   `BD.ennreal_mul_liminf` (`BeurlingDensity/Regularization/RadialAux.lean`),
   `BD.isBoundedLapWeight_of_contDiff` (`BeurlingDensity/Regularization.lean`, covered only
   generically by "the weight lemmas of `Regularization.lean`"), and
   `BOC.IsSeparated.countable` (`BerndtssonOrtegaCerda/Geometry/Separated.lean`). Conversely
   `BD.plancherel_polya` is listed there but is not called directly by M01–M02 (it is used
   inside `BD.theorem1`).
3. No request to other modules.
