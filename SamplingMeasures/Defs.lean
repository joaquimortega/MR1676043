/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

J. Ortega-Cerdà, *Sampling measures*, Publ. Mat. **42** (1998), 559–566 (MR1676043).

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems.  It is copied verbatim into `SMChallenge.lean` (the self-contained file checked
by `lake comparator`), so it must stay free of project imports.

## Conventions (see `blueprint/README.md` §2)

* `Δ` is the *standard* Laplacian `∂²/∂x² + ∂²/∂y²` of Mathlib, as in the paper: for the classical
  Bargmann–Fock weight `φ = |z|²` one has `Δφ = 4`, and the critical density is `1 / (2π)`.
  (The companion paper [OS98] uses `∂²/∂z∂z̄ = Δ/4` and the critical density `2/π`.)
* Mathlib has no Riesz-measure theory for subharmonic functions.  A weight is therefore a pair
  `(φ, ν)` where `φ : ℂ → ℝ` is continuous and `ν : Measure ℂ` is a locally finite measure with
  `Δφ = ν` in the sense of distributions (`IsSubharmonicWeight`).  The standing hypothesis
  `m < Δφ < M` of the paper (p. 559) is `m · dm ≤ ν ≤ M · dm` with `0 < m`
  (`IsBoundedLapWeight`); `∫_S Δφ` is `ν S`.
* `dm` is the Lebesgue measure `volume` on `ℂ`.  The measures `μ` of the paper are arbitrary
  Borel measures on `ℂ` (`μ : Measure ℂ`); nothing is assumed about them.
* The exponent is a real number `p` with `1 ≤ p`.  Integrals of nonnegative functions, masses,
  counts and densities are `ℝ≥0∞`-valued, so a divergent quantity is `∞` and not a junk real.
* Sequences are modelled as subsets `Γ : Set ℂ`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

namespace SM

/-! ## Weights (p. 559) -/

/-- `φ` is a continuous subharmonic function on `ℂ` whose distributional Laplacian `Δφ` is the
locally finite Borel measure `ν`: `∫ φ Δχ dm = ∫ χ dν` for every test function `χ`. -/
structure IsSubharmonicWeight (φ : ℂ → ℝ) (ν : Measure ℂ) : Prop where
  continuous : Continuous φ
  locallyFinite : IsLocallyFiniteMeasure ν
  laplacian_eq : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    ∫ z, φ z * Δ χ z = ∫ z, χ z ∂ν

/-- The standing hypothesis of the paper (p. 559): `φ` is subharmonic and `m ≤ Δφ ≤ M` with
`0 < m`, that is `m · dm ≤ ν ≤ M · dm` for the Laplacian measure `ν = Δφ`. -/
structure IsBoundedLapWeight (φ : ℂ → ℝ) (ν : Measure ℂ) (m M : ℝ) : Prop where
  subharmonic : IsSubharmonicWeight φ ν
  hm : 0 < m
  hmM : m ≤ M
  measure_ge : ∀ E : Set ℂ, MeasurableSet E → ENNReal.ofReal m * volume E ≤ ν E
  measure_le : ∀ E : Set ℂ, MeasurableSet E → ν E ≤ ENNReal.ofReal M * volume E

/-! ## The weighted Fock space `𝓕^p_φ` and sampling measures (pp. 559–560) -/

/-- The integral `∫_ℂ |f(z)|^p e^{-pφ(z)} dμ(z)` (p. 559).  For `μ = volume` it is
`‖f‖^p_{φ,p}`. -/
def weightedIntegral (φ : ℂ → ℝ) (p : ℝ) (μ : Measure ℂ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ∂μ

/-- Membership in the weighted Fock space `𝓕^p_φ` (p. 559): `f` is entire and
`‖f‖^p_{φ,p} = ∫_ℂ |f|^p e^{-pφ} dm < ∞`. -/
def MemFock (φ : ℂ → ℝ) (p : ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ weightedIntegral φ p volume f < ∞

/-- `μ` is a *Carleson measure* for `𝓕^p_φ` (p. 559–560): there is a constant `K` with
`∫_ℂ |f|^p e^{-pφ} dμ ≤ K ‖f‖^p_{φ,p}` for all `f ∈ 𝓕^p_φ`. -/
def IsCarlesonMeasure (φ : ℂ → ℝ) (p : ℝ) (μ : Measure ℂ) : Prop :=
  ∃ K : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ p f →
    weightedIntegral φ p μ f ≤ K * weightedIntegral φ p volume f

/-- `μ` satisfies a *reverse Carleson inequality* for `𝓕^p_φ` (p. 560): there is a constant `K`
with `‖f‖^p_{φ,p} ≤ K ∫_ℂ |f|^p e^{-pφ} dμ` for all `f ∈ 𝓕^p_φ`. -/
def IsReverseCarlesonMeasure (φ : ℂ → ℝ) (p : ℝ) (μ : Measure ℂ) : Prop :=
  ∃ K : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ p f →
    weightedIntegral φ p volume f ≤ K * weightedIntegral φ p μ f

/-- `μ` is a *sampling measure* for `𝓕^p_φ` (p. 559): there is a constant `K > 0` such that
`K⁻¹ ‖f‖^p_{φ,p} ≤ ∫_ℂ |f|^p e^{-pφ} dμ ≤ K ‖f‖^p_{φ,p}` for all `f ∈ 𝓕^p_φ`. -/
def IsSamplingMeasure (φ : ℂ → ℝ) (p : ℝ) (μ : Measure ℂ) : Prop :=
  ∃ K : ℝ≥0, 0 < K ∧ ∀ f : ℂ → ℂ, MemFock φ p f →
    (K : ℝ≥0∞)⁻¹ * weightedIntegral φ p volume f ≤ weightedIntegral φ p μ f ∧
      weightedIntegral φ p μ f ≤ K * weightedIntegral φ p volume f

/-! ## Sampling sequences and Theorem A (p. 561) -/

/-- The measure `∑_{γ ∈ Γ} δ_γ` (p. 561). -/
def countMeasure (Γ : Set ℂ) : Measure ℂ :=
  Measure.sum fun γ : Γ ↦ Measure.dirac (γ : ℂ)

/-- `Γ` is a *sampling sequence* for `𝓕^p_φ` (p. 561): `∑_{γ ∈ Γ} δ_γ` is a sampling measure. -/
def IsSamplingSeq (φ : ℂ → ℝ) (p : ℝ) (Γ : Set ℂ) : Prop :=
  IsSamplingMeasure φ p (countMeasure Γ)

/-- `Γ` is *uniformly separated*: `inf_{a ≠ b ∈ Γ} |a - b| > 0`. -/
def IsSeparated (Γ : Set ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b

/-- `Γ` is a finite union of uniformly separated sequences (Theorem A). -/
def IsFiniteUnionSeparated (Γ : Set ℂ) : Prop :=
  ∃ (n : ℕ) (Γs : Fin n → Set ℂ), (∀ i, IsSeparated (Γs i)) ∧ Γ = ⋃ i, Γs i

/-- The lower uniform density of Theorem A (p. 561):
`liminf_{r → ∞} inf_{z ∈ ℂ} #(D(z, r) ∩ Γ) / ∫_{D(z, r)} Δφ`, with `ν = Δφ`.  For a set with
infinitely many points in some disc the quotient is the junk value `⊤`; all statements use it for
uniformly separated sets. -/
def lowerDensity (ν : Measure ℂ) (Γ : Set ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z : ℂ, ((Γ ∩ ball z r).encard : ℝ≥0∞) / ν (ball z r)) atTop

/-- The critical density `1 / (2π)` of Theorem A and of condition (1) (p. 561). -/
def criticalDensity : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * Real.pi))

/-! ## The grid and the density condition (1) (p. 561) -/

/-- The little square of index `(j, k) ∈ ℤ²` of the grid of side length `r` with a vertex at
`z₀`: the half-open square `z₀ + r · ([j, j + 1) × [k, k + 1))`.  For `r > 0` these squares split
the plane (p. 561). -/
def gridSquare (r : ℝ) (z₀ : ℂ) (j k : ℤ) : Set ℂ :=
  {z | r * j ≤ (z - z₀).re ∧ (z - z₀).re < r * (j + 1) ∧
    r * k ≤ (z - z₀).im ∧ (z - z₀).im < r * (k + 1)}

/-- The big square `S` of side length `N r` made out of the `N²` little squares of indices
`(j + a, k + b)`, `0 ≤ a, b < N` (p. 561). -/
def bigSquare (r : ℝ) (z₀ : ℂ) (N : ℕ) (j k : ℤ) : Set ℂ :=
  ⋃ a ∈ Finset.range N, ⋃ b ∈ Finset.range N, gridSquare r z₀ (j + a) (k + b)

open Classical in
/-- `n(S)` (p. 561): the number of little squares `s` of the grid contained in the big square
`S = bigSquare r z₀ N j k` such that `μ(s) ≥ δ`. -/
def heavyCount (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) (N : ℕ) (j k : ℤ) : ℕ :=
  ((Finset.range N ×ˢ Finset.range N).filter fun ab : ℕ × ℕ ↦
    ENNReal.ofReal δ ≤ μ (gridSquare r z₀ (j + ab.1) (k + ab.2))).card

/-- The density condition (1) of the printed Theorem (p. 561) for the grid of side length `r`
with a vertex at `z₀`, the integer `N` and the threshold `δ`:
`inf_S n(S) / ∫_S Δφ > 1 / (2π)`, the infimum being taken over all the squares `S` made out of
`N²` little squares of the grid (`ν = Δφ`).  A sampling measure satisfies it, for suitable `N` and
`δ`, for every grid of small side (`densityCondition_of_isSamplingMeasure`); for one grid, together
with `sup_z μ(D(z, 1)) < ∞`, it is not sufficient (NOTEBOOK N-01).  It is meaningful only for
`0 < r` and `0 < δ` (for `δ ≤ 0` every little square counts), which all statements assume; for
`N = 0` it is false. -/
def DensityCondition (ν μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (N : ℕ) (δ : ℝ) : Prop :=
  criticalDensity <
    ⨅ (j : ℤ) (k : ℤ), (heavyCount μ r z₀ δ N j k : ℝ≥0∞) / ν (bigSquare r z₀ N j k)

/-! ## Relatively dense sets and strips (p. 562) -/

/-- A set `E ⊆ ℂ` is *relatively dense* (p. 562) if there is `R > 0` such that
`inf_{z ∈ ℂ} |E ∩ D(z, R)| > 0`. -/
def IsRelativelyDense (E : Set ℂ) : Prop :=
  ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∀ z : ℂ, ENNReal.ofReal η ≤ volume (E ∩ ball z R)

/-- The closed strip of half-width `W` around the line `{z | Im (ū z) = c}`, where `u` is a unit
vector giving the direction of the strip (p. 562). -/
def strip (u : ℂ) (c W : ℝ) : Set ℂ :=
  {z | |(conj u * z).im - c| ≤ W}

end SM
