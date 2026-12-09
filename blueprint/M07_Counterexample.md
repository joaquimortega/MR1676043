# M07 — Counterexample: the "if" direction of the printed Theorem is false (N-01)

**Paper pages.** p. 561 (Theorem A; the Theorem and condition (1)); pp. 564–565 (the step of the proof
that fails).

**File.** `SamplingMeasures/Counterexample.lean` (imports `SamplingMeasures.Bridge` only).

**Depends on.**
- M00 `Defs.lean`: `IsBoundedLapWeight`, `IsSamplingMeasure`, `IsSamplingSeq`, `countMeasure`, `IsSeparated`,
  `lowerDensity`, `criticalDensity`, `gridSquare`, `bigSquare`, `heavyCount`, `DensityCondition`.
- M01 `Bridge.lean`: `SM.theoremA` (only the "only if" implication, and only its second conclusion).
- Vendored `BD.isBoundedLapWeight_quadratic` (`BeurlingDensity/Regularization.lean`), `BD.paperLap`.

**Provides.** `IsBoundedLapWeight.of_bd`, `isBoundedLapWeight_normSq`, `printed_theorem_false` (the last two
are pinned in `README.md` §4). The other declarations are internal to the module.

**Status.** Everything in the file is proved: there is no `sorry` in `Counterexample.lean`.
`printed_theorem_false` still reports `sorryAx` in `#print axioms`, only because `SM.theoremA` is a stub in
`Bridge.lean` at the time of writing (checked: the same proof with the "only if" part of Theorem A as a
hypothesis depends on `propext`, `Classical.choice`, `Quot.sound` only).

## 1. Overview

The Theorem of p. 561 reads: *`μ` is a sampling measure if and only if (i) there is `C` with
`μ(D(z,1)) ≤ C` for all `z`, and (ii) there is an `r > 0` and a grid made out of squares of side-length `r`,
an integer `N > 0` and a positive `δ > 0` such that `inf_S n(S)/∫_S Δφ > 1/(2π)` (1), the infimum being
taken over all squares `S` made out of `N²` little squares of the grid.*

The "only if" part is true (M06). The "if" part is false: for `φ(z) = |z|²` there is a measure `μ` with (i)
and with (ii) for `r = 1`, the grid with a vertex at `0`, `N = 1` and `δ = 1`, which is not sampling for
any `𝓕^p_φ`, `1 ≤ p < ∞`. Formally:

```lean
theorem printed_theorem_false :
    ∃ μ : Measure ℂ, (∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C) ∧
      DensityCondition ((4 : ℝ≥0∞) • volume) μ 1 0 1 1 ∧
      ∀ p : ℝ, 1 ≤ p → ¬ IsSamplingMeasure (fun z : ℂ ↦ ‖z‖ ^ 2) p μ
```

(`(4 : ℝ≥0∞) • volume` is `Δφ dm` for `φ = |z|²`, by `isBoundedLapWeight_normSq`.)

## 2. The construction

- `ε_{j,k} = 1/(4 + |j| + |k|)` for `j, k ∈ ℤ` (`cexEps`); `0 < ε_{j,k} ≤ 1/4`, and `ε_{j,k} < σ/2` when
  `|j| > 2/σ`.
- Atoms (`cexPoint`): `b_{j,k} = (j + 1 − ε_{j,k}) + (k + 1/2) i` if `j` is even and
  `b_{j,k} = (j + ε_{j,k}) + (k + 1/2) i` if `j` is odd. So `b_{j,k}` is in the interior of the unit square
  `s_{j,k} = [j, j+1) × [k, k+1)` (`= gridSquare 1 0 j k`), at mid-height.
- `B = {b_{j,k}}` (`cexSet`), `μ = ∑_{b ∈ B} δ_b` (`cexMeasure = countMeasure cexSet`). By definition,
  `IsSamplingMeasure φ p μ` is `IsSamplingSeq φ p B`.
- Pairs: the atoms `b_{2a,k}` and `b_{2a+1,k}` are the points `(2a + 1 ∓ ε) + (k + 1/2) i`; they straddle
  the grid line `x = 2a + 1`, lie in the rectangle `Q_{a,k} = [2a, 2a+2) × [k, k+1)` (`cexRect (a, k)`) and
  are at distance `ε_{2a,k} + ε_{2a+1,k}`, which tends to `0` at infinity.

## 3. Proofs

### 3.1 `IsBoundedLapWeight.of_bd`, `isBoundedLapWeight_normSq`

`BD.paperLap χ = (1/4) Δχ` by definition, so `∫ φ Δχ dm = 4 ∫ φ paperLap χ dm = 4 ∫ χ dν' = ∫ χ d(4ν')`;
`4ν'` is locally finite; `m' dm ≤ ν' ≤ M' dm` gives `4m' dm ≤ 4ν' ≤ 4M' dm`. This is `of_bd`, the converse of
`IsBoundedLapWeight.toBD`. Applied to `BD.isBoundedLapWeight_quadratic` with `α = 1` it gives
`isBoundedLapWeight_normSq`.

### 3.2 Condition (i): `cexMeasure_ball_le`, `μ(D(z,1)) ≤ 9`

`μ(E) = #(B ∩ E)` for measurable `E` (`countMeasure_apply_eq_encard`, private). If `b_{j,k} ∈ D(z,1)` then
`|Re b_{j,k} − Re z| < 1` and `j < Re b_{j,k} < j + 1` give `⌊Re z⌋ − 1 ≤ j ≤ ⌊Re z⌋ + 1`; likewise
`Im b_{j,k} = k + 1/2` gives `⌊Im z⌋ − 1 ≤ k ≤ ⌊Im z⌋ + 1`. So `B ∩ D(z,1)` is the image of a set of `3 · 3`
indices.

### 3.3 Condition (ii): `densityCondition_cexMeasure`

`b_{j,k} ∈ s_{j,k}` (`cexPoint_mem_gridSquare`), hence `μ(s_{j,k}) ≥ 1 = δ`
(`one_le_cexMeasure_gridSquare`) and every square is heavy. With `N = 1` the big square `S` of index `(j,k)`
is `s_{j,k}`, `n(S) = 1`, `∫_S Δφ = 4 |s_{j,k}| = 4`, and `n(S)/∫_S Δφ = 1/4 > 1/(2π)` because `π > 2`
(the Lean proof uses `π > 3`).

### 3.4 Separated subsets of `B` are sparse: `lowerDensity_le_of_subset_cexSet`

Let `Γ ⊆ B` be `σ`-separated, `σ > 0`. Claim: `D⁻(Γ) ≤ 1/7`, where
`D⁻(Γ) = liminf_{R→∞} inf_z #(Γ ∩ D(z,R)) / (4 |D(z,R)|)`.

Fix `R ≥ 50` and put `z_R = R + 1 + 2/σ` (a real number).

1. *Far atoms* (`hfar` in `encard_cexSet_inter_ball_mul_two_le`). If `b_{j,k} ∈ D(z_R, R)` then
   `j + 1 > Re b_{j,k} > z_R − R = 1 + 2/σ`, so `j > 2/σ` and `ε_{j,k} < σ/2` (`cexEps_lt`).
2. *One atom per rectangle* (`dist_cexPoint_lt`, `cexPair_cexPoint`, `abs_cexPoint_re_sub`). The rectangle
   containing a point `w` is `Q_{cexPair w}` with `cexPair w = (⌊Re w/2⌋, ⌊Im w⌋)` (`mem_cexRect_iff`), and
   `cexPair b_{j,k} = (⌊j/2⌋, k)`. Moreover `|Re b_{j,k} − (2⌊j/2⌋ + 1)| = ε_{j,k}`. Hence two atoms
   `b_{j,k}`, `b_{j',k'}` of `D(z_R,R)` in the same rectangle have the same imaginary part and real parts
   within `ε_{j,k} + ε_{j',k} < σ` of each other: their distance is `< σ`. As `Γ` is `σ`-separated, `cexPair`
   is injective on `Γ ∩ D(z_R,R)`. (Injectivity of `(j,k) ↦ b_{j,k}` is not needed.)
3. *Packing* (`encard_mul_two_le_volume_of_cexRect_subset`). The rectangles `Q_p`, `p ∈ ℤ²`, are measurable,
   pairwise disjoint, of area `2` (`volume_cexRect`) and of diameter `√5 < 3`
   (`dist_lt_three_of_mem_cexRect`). Those of index `cexPair w`, `w ∈ Γ ∩ D(z_R,R)`, contain `w`, hence lie in
   `D(z_R, R+3)`. Therefore `2 #(Γ ∩ D(z_R,R)) ≤ |D(z_R,R+3)| = π (R+3)²`
   (`encard_cexSet_inter_ball_mul_two_le`).
4. *Numbers.* `#(Γ ∩ D(z_R,R)) / (4πR²) ≤ (R+3)²/(8R²) ≤ 1/7`, because `7(R+3)² ≤ 8R²` for `R ≥ 50`
   (`R² − 42R − 63 ≥ 0` for `R ≥ 44`; at `R = 50`: `7 · 53² = 19663 ≤ 20000`). So
   `inf_z #(Γ ∩ D(z,R))/(4|D(z,R)|) ≤ 1/7` for all `R ≥ 50`, and the liminf is `≤ 1/7`
   (`Filter.liminf_le_of_frequently_le'`).

Remark (why the area of the disc is needed). The limiting density of `Γ` is `1/8` and the critical density
is `1/(2π)`; their quotient is `π/4`, the ratio of the areas of a disc and of its circumscribed square.
Counting the pairs that meet `D(z,R)` through the bounding box of the disc, or packing discs instead of
rectangles, gives exactly `1/(2π)` in the limit and proves nothing. One has to compare with `|D(z,R)|`
through a packing by sets that tile the plane.

### 3.5 `not_isSamplingSeq_cexSet`, `printed_theorem_false`

If `B` were a sampling sequence for `𝓕^p_φ`, `φ = |z|²`, `1 ≤ p`, then by `theoremA` (with
`isBoundedLapWeight_normSq`) there would be a uniformly separated `Γ ⊆ B` with `D⁻(Γ) > 1/(2π)`; but
`D⁻(Γ) ≤ 1/7 < 1/(2π)` since `2π < 6.3 < 7` (`Real.pi_lt_d2`). The main statement follows with `C = 9`.

## 4. Lean statements

Verbatim from `SamplingMeasures/Counterexample.lean` (all in `namespace SM`, with
`open MeasureTheory Metric Set Filter`, `open scoped ENNReal NNReal Topology`). All are proved.

```lean
/-! ## The Bargmann–Fock weight -/

/-- Converse of `IsBoundedLapWeight.toBD`: a weight of [OS98] (normalisation `∂²/∂z∂z̄ = Δ/4`) is
a weight of this paper after multiplying the Laplacian measure by `4`. -/
theorem IsBoundedLapWeight.of_bd {φ : ℂ → ℝ} {ν' : Measure ℂ} {m' M' : ℝ}
    (hφ : BD.IsBoundedLapWeight φ ν' m' M') :
    IsBoundedLapWeight φ ((4 : ℝ≥0∞) • ν') (4 * m') (4 * M')

/-- The classical Bargmann–Fock weight `φ = |z|²`: `Δφ = 4`. -/
theorem isBoundedLapWeight_normSq :
    IsBoundedLapWeight (fun z : ℂ ↦ ‖z‖ ^ 2) ((4 : ℝ≥0∞) • volume) 4 4

/-! ## Auxiliary measure-theoretic facts -/

/-- The measure `∑_{γ ∈ Γ} δ_γ` counts the points of `Γ`. -/
private theorem countMeasure_apply_eq_encard (Γ : Set ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    countMeasure Γ s = (Γ ∩ s).encard

/-- The area of a half-open rectangle. -/
private theorem volume_preimage_Ico_prod (a b c d : ℝ) :
    volume (Complex.measurableEquivRealProd ⁻¹' (Ico a b ×ˢ Ico c d)) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c)

/-- The area of a disc. -/
private theorem volume_ball_eq_ofReal (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    volume (ball z R) = ENNReal.ofReal (Real.pi * R ^ 2)

/-- The squares of the unit grid with a vertex at `0`. -/
private theorem gridSquare_one_zero_eq (j k : ℤ) :
    gridSquare 1 0 j k =
      Complex.measurableEquivRealProd ⁻¹' (Ico (j : ℝ) (j + 1) ×ˢ Ico (k : ℝ) (k + 1))

/-! ## The atoms -/

/-- The distance `ε_{j,k} = 1 / (4 + |j| + |k|)` from the atom of the unit square of index
`(j, k)` to the vertical line `x = 2a + 1` that separates it from the other atom of its pair. -/
def cexEps (j k : ℤ) : ℝ :=
  1 / (4 + |(j : ℝ)| + |(k : ℝ)|)

/-- The atom `b_{j,k}` of the unit square `[j, j + 1) × [k, k + 1)`: at mid-height, at distance
`ε_{j,k}` from the right side of the square if `j` is even and from its left side if `j` is
odd. -/
def cexPoint (j k : ℤ) : ℂ :=
  ⟨if Even j then j + 1 - cexEps j k else j + cexEps j k, k + 1 / 2⟩

/-- The set `B = {b_{j,k} : j, k ∈ ℤ}` of the atoms. -/
def cexSet : Set ℂ :=
  range fun jk : ℤ × ℤ ↦ cexPoint jk.1 jk.2

/-- The counterexample `μ = ∑_{j,k} δ_{b_{j,k}}` to the "if" direction of the printed Theorem. -/
def cexMeasure : Measure ℂ :=
  countMeasure cexSet

/-- `ε_{j,k} > 0`. -/
theorem cexEps_pos (j k : ℤ) : 0 < cexEps j k

/-- `ε_{j,k} ≤ 1/4`. -/
theorem cexEps_le (j k : ℤ) : cexEps j k ≤ 1 / 4

/-- `ε_{j,k} < σ/2` as soon as `|j| > 2/σ`. -/
theorem cexEps_lt {σ : ℝ} (hσ : 0 < σ) {j : ℤ} (hj : 2 / σ < |(j : ℝ)|) (k : ℤ) :
    cexEps j k < σ / 2

/-- The atom `b_{j,k}` is at mid-height in its unit square. -/
theorem cexPoint_im (j k : ℤ) : (cexPoint j k).im = k + 1 / 2

/-- The atom `b_{j,k}` lies in the open strip `j < Re z < j + 1`. -/
theorem cexPoint_re_mem (j k : ℤ) : (j : ℝ) < (cexPoint j k).re ∧ (cexPoint j k).re < j + 1

/-- The atom `b_{j,k}` is at distance `ε_{j,k}` from the line `x = 2 ⌊j/2⌋ + 1`. -/
theorem abs_cexPoint_re_sub (j k : ℤ) :
    |(cexPoint j k).re - (2 * ((j / 2 : ℤ) : ℝ) + 1)| = cexEps j k

/-- The atom `b_{j,k}` lies in the unit square of index `(j, k)`. -/
theorem cexPoint_mem_gridSquare (j k : ℤ) : cexPoint j k ∈ gridSquare 1 0 j k

/-! ## Conditions (i) and (ii) of the printed Theorem hold -/

/-- Every unit square of the grid contains an atom. -/
theorem one_le_cexMeasure_gridSquare (j k : ℤ) : 1 ≤ cexMeasure (gridSquare 1 0 j k)

/-- Condition (i): `μ(D(z, 1)) ≤ 9`. -/
theorem cexMeasure_ball_le (z : ℂ) : cexMeasure (ball z 1) ≤ ((9 : ℝ≥0) : ℝ≥0∞)

/-- Condition (ii): the density condition (1) holds for the unit grid with `N = 1`, `δ = 1`:
every unit square is heavy and `n(S) / ∫_S Δφ = 1/4 > 1/(2π)`. -/
theorem densityCondition_cexMeasure :
    DensityCondition ((4 : ℝ≥0∞) • volume) cexMeasure 1 0 1 1

/-! ## The pairs of atoms and the rectangles that contain them -/

/-- The index `(⌊Re w / 2⌋, ⌊Im w⌋)` of the rectangle `[2a, 2a + 2) × [k, k + 1)` containing
`w`. -/
def cexPair (w : ℂ) : ℤ × ℤ :=
  (⌊w.re / 2⌋, ⌊w.im⌋)

/-- The rectangle `[2a, 2a + 2) × [k, k + 1)` of index `p = (a, k)`; it contains the two atoms
`b_{2a,k}`, `b_{2a+1,k}`. -/
def cexRect (p : ℤ × ℤ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    (Ico (2 * (p.1 : ℝ)) (2 * p.1 + 2) ×ˢ Ico (p.2 : ℝ) (p.2 + 1))

/-- A point lies in exactly one rectangle, the one of index `cexPair w`. -/
theorem mem_cexRect_iff {w : ℂ} {p : ℤ × ℤ} : w ∈ cexRect p ↔ cexPair w = p

/-- The rectangles are measurable. -/
theorem measurableSet_cexRect (p : ℤ × ℤ) : MeasurableSet (cexRect p)

/-- The rectangles have area `2`. -/
theorem volume_cexRect (p : ℤ × ℤ) : volume (cexRect p) = 2

/-- The rectangles have diameter `√5 < 3`. -/
theorem dist_lt_three_of_mem_cexRect {p : ℤ × ℤ} {u w : ℂ} (hu : u ∈ cexRect p)
    (hw : w ∈ cexRect p) : dist u w < 3

/-- The atom `b_{j,k}` lies in the rectangle of index `(⌊j/2⌋, k)`: the atoms `b_{2a,k}` and
`b_{2a+1,k}` lie in the rectangle of index `(a, k)`. -/
theorem cexPair_cexPoint (j k : ℤ) : cexPair (cexPoint j k) = (j / 2, k)

/-- Packing: if the rectangles of indices in `P` are contained in `U`, then `2 #P ≤ |U|`, because
they are pairwise disjoint of area `2`. -/
theorem encard_mul_two_le_volume_of_cexRect_subset {P : Set (ℤ × ℤ)} {U : Set ℂ}
    (hP : ∀ p ∈ P, cexRect p ⊆ U) : (P.encard : ℝ≥0∞) * 2 ≤ volume U

/-- Two atoms `b_{j,k}`, `b_{j',k'}` in the same rectangle with `j, j' > 2/σ` are at distance
`< σ`: both are within `ε < σ/2` of the centre line of the rectangle, at the same height. -/
theorem dist_cexPoint_lt {σ : ℝ} (hσ : 0 < σ) {j j' k k' : ℤ} (hj : 2 / σ < (j : ℝ))
    (hj' : 2 / σ < (j' : ℝ)) (h : cexPair (cexPoint j k) = cexPair (cexPoint j' k')) :
    dist (cexPoint j k) (cexPoint j' k') < σ

/-! ## The atoms are not a sampling sequence -/

/-- A `σ`-separated set of atoms has at most `π (R + 3)² / 2` points in the disc of radius `R`
centred at `R + 1 + 2/σ`. -/
theorem encard_cexSet_inter_ball_mul_two_le {Γ : Set ℂ} (hΓ : Γ ⊆ cexSet) {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → σ ≤ dist a b) (R : ℝ) :
    ((Γ ∩ ball ((R + 1 + 2 / σ : ℝ) : ℂ) R).encard : ℝ≥0∞) * 2 ≤
      volume (ball ((R + 1 + 2 / σ : ℝ) : ℂ) (R + 3))

/-- A uniformly separated set of atoms has lower density at most `1/7 < 1/(2π)`. -/
theorem lowerDensity_le_of_subset_cexSet {Γ : Set ℂ} (hΓ : Γ ⊆ cexSet) (hsep : IsSeparated Γ) :
    lowerDensity ((4 : ℝ≥0∞) • volume) Γ ≤ ENNReal.ofReal (1 / 7)

/-- The atoms are not a sampling sequence for the Bargmann–Fock space `𝓕^p_{|z|²}`. -/
theorem not_isSamplingSeq_cexSet {p : ℝ} (hp : 1 ≤ p) :
    ¬ IsSamplingSeq (fun z : ℂ ↦ ‖z‖ ^ 2) p cexSet

/-- **The "if" direction of the printed Theorem (p. 561) is false** (N-01). -/
theorem printed_theorem_false :
    ∃ μ : Measure ℂ, (∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C) ∧
      DensityCondition ((4 : ℝ≥0∞) • volume) μ 1 0 1 1 ∧
      ∀ p : ℝ, 1 ≤ p → ¬ IsSamplingMeasure (fun z : ℂ ↦ ‖z‖ ^ 2) p μ
```

## 5. NOTEBOOK candidates

- **N-01 (already recorded; now formally verified modulo `theoremA`).** p. 561, Theorem, "if" direction.
  Printed: "There is an `r > 0` and a grid made out of squares of side-length `r`, an integer `N > 0` and a
  positive `δ > 0` such that (1) `inf_S n(S)/∫_S Δφ > 1/(2π)`" together with `μ(D(z,1)) ≤ C` implies that `μ`
  is sampling (checked against the PDF, p. 561). Counterexample: §2 above, with `C = 9`, `r = N = δ = 1`,
  `n(S)/∫_S Δφ = 1/4`, while every uniformly separated subset of the support has lower density
  `≤ 1/7 < 1/(2π)` (in fact `≤ 1/8`). Correction: N-02 (`sampling_measure_iff`). The failing step is on
  p. 565 ("On the other direction the same is true, if `μ₁*` is sampling … we conclude that `μ₁` is sampling
  as well"): the implicit constant there is the sampling constant of `μ₁*`, which depends on `r`.
- **Addendum to N-01 (not formalized, see `reviews/rv0_counterexample.md` §1.2).** "We take `N` a large
  integer" (p. 561) does not help: in the example every little square is heavy, so (1) holds with the same
  value `1/4` for every `N ≥ 1`. The pinned statement is the case `N = 1`. Likewise the remark after the
  Theorem ("if (1) holds for some `r, N, δ` it also holds for an arbitrary small `r`") does not help: the
  example satisfies (1) on every aligned subgrid of side `1/L`.

## 6. Requests

- `IsBoundedLapWeight.of_bd` is the converse of the bridge lemma `IsBoundedLapWeight.toBD`; the coordinator
  may move it to `Bridge.lean`.
- Duplicates of M04 (`Grid.lean`), kept `private` here because M07 imports only M01:
  `volume_preimage_Ico_prod` (≈ `SM.volume_rect`), `gridSquare_one_zero_eq` together with its use for
  `volume (gridSquare 1 0 j k) = 1` (≈ `SM.volume_gridSquare`), and the one-line
  `bigSquare 1 0 1 j k = gridSquare 1 0 j k` inside `densityCondition_cexMeasure` (≈ `SM.bigSquare_one`).
  If M07 is allowed to import `Grid.lean` they can be replaced by the M04 lemmas.
- `countMeasure_apply_eq_encard` (private: `countMeasure Γ s = (Γ ∩ s).encard` for measurable `s`) and
  `volume_ball_eq_ofReal` (private: `volume (ball z R) = ofReal (π R²)` for `0 ≤ R`) are general; they could
  be made public in `Bridge.lean` / `Grid.lean` if another module needs them.
- All public helper names of this module contain `cex` (or are `of_bd` / the pinned names), to avoid
  clashes with the other modules in `namespace SM`.

## 7. Implementation notes

- Compared with the outline in the task: the disc is centred at `z_R = R + 1 + 2/σ`; the enlarged radius is
  `R + 3` (the rectangles have diameter `√5 < 3`); the explicit bound is `c = 1/7` for `R ≥ 50`.
- Neither the injectivity of `(j,k) ↦ b_{j,k}`, nor `μ(s_{j,k}) = 1` exactly, nor "exactly one atom per
  square" is needed: (ii) uses only `μ(s_{j,k}) ≥ 1`, (i) uses the image of a `3 × 3` block of indices, and
  the packing argument uses the map `cexPair` on points.
- `cexRect` is defined as a preimage under `Complex.measurableEquivRealProd`, so that its measurability and
  its area come directly from `Complex.volume_preserving_equiv_real_prod`.

## Addendum (coordinator, after the referee report rv1)

`printed_theorem_if_false` (in `Counterexample.lean`) packages the counterexample as the negation of
the printed implication: it is not true that every `μ` with `sup_z μ(D(z,1)) < ∞` for which some
grid satisfies (1) (with `r, N, δ > 0`) is a sampling measure, for every admissible weight and every
`1 ≤ p < ∞`. Proof: `printed_theorem_false` with `φ = |z|²` (`isBoundedLapWeight_normSq`), `p = 1`,
`r = N = δ = 1`, `z₀ = 0`. It is the 17th main theorem of `comparator/statements.lean`.

