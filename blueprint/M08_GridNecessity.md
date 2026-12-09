# M08 — `GridNecessity.lean`: necessity of the density condition (1)

**Paper pages.** p. 561 (the Theorem, condition (1), the remark that discs may be replaced by
squares in Theorem A); pp. 564–565 (proof of the necessity of (1)).

**Status.** Fully proved (no `sorry`). `lake build SamplingMeasures.GridNecessity` builds with no
warning. `#print axioms SM.densityCondition_of_isSamplingMeasure`: `propext`,
`Classical.choice`, `Quot.sound`.

**Depends on.**

* M00 `Defs.lean`: `IsBoundedLapWeight`, `IsSamplingMeasure`, `IsSamplingSeq`, `MemFock`,
  `weightedIntegral`, `countMeasure`, `lowerDensity`, `criticalDensity`, `gridSquare`,
  `bigSquare`, `heavyCount`, `DensityCondition`.
* M01 `Bridge.lean`: `theoremA`, `lowerDensity_mono`, `IsBoundedLapWeight.M_pos`.
* M03 `Carleson.lean`: `measure_ball_le_of_carleson`, `weightedIntegral_le_of_ball_le`.
* M04 `Grid.lean`: `volume_rect`, `bigSquare_eq`, `measurableSet_bigSquare`, `volume_bigSquare`,
  `gridCenter`, `gridCenter_mem_gridSquare`, `dist_gridCenter_le`, `gridUnion`, `gridPoints`,
  `heavySet`, `restrict_gridUnion_gridSquare_of_notMem`, `encard_gridPoints_inter_bigSquare`.
* M04 `Discretization.lean`: `weightedIntegral_discretization`,
  `weightedIntegral_restrict_gridUnion_le`, `weightedIntegral_restrict_gridUnion_add_compl`,
  `heavy_weight_bounds`, `tsum_gridSquare_mul_le_weightedIntegral_countMeasure`,
  `countMeasure_gridPoints_ball_one_le`, `countMeasure_apply`.

**Provides** (namespace `SM`).

* Pinned (README §4): `densityCondition_of_isSamplingMeasure`.
* For M09/M10: `exists_densityCondition_of_lowerDensity` (disc density of the heavy centres ⟹ (1)),
  `exists_forall_mul_measure_axisSquare_le` (disc density ⟹ density on all big squares, for any
  countable `Γ`), `exists_isSamplingSeq_heavyCentres` (the heavy centres are a sampling sequence).
* Geometry: `axisSquare`, `measurableSet_axisSquare`, `volume_axisSquare`,
  `axisSquare_shrink_subset`, `ball_subset_axisSquare`, `bigSquare_eq_axisSquare`.
* Averaging: `setLIntegral_measure_ball_eq` (Tonelli over the centres of discs),
  `mul_measure_axisSquare_le_countMeasure`, `ofReal_mul_measure_axisSquare_le`,
  `exists_forall_mul_measure_ball_le`.
* Private: `le_two_mul_of_le_add_mul`, `coe_mul_ofReal_le_quarter`,
  `coe_mul_ofReal_div_le_quarter`.

## 0. Overview

`F = |f|^p e^{-pφ}`, `‖f‖^p = ∫ F dm` (`weightedIntegral φ p volume f`), `ν = Δφ`,
`crit = 1/(2π)`. The statement: if `μ` is sampling then there is `r₀ > 0` such that for every
`r ∈ (0, r₀]` there is `δ > 0` (independent of the position `z₀` of the grid) such that for every
`z₀` some `N > 0` satisfies (1) for the grid `(r, z₀)`. `N` depends on `z₀` (through the density
margin and the radius of Theorem A for the heavy centres); uniformity of `N` is not claimed.

The proof follows pp. 564–565, in two halves.

1. **Analytic half** (`exists_isSamplingSeq_heavyCentres`; pp. 564–565). The centres `Γ` of the
   heavy squares (mass `≥ δ`) form a sampling sequence. Instead of the paper's two intermediate
   statements ("`μ₁` is sampling", "`μ₁*` is sampling", two absorptions), the inequalities are
   chained and absorbed once:
   `‖f‖^p ≤ K ∫F dμ = K ∫F dμ₁ + K ∫F dμ₂ ≤ K C ∑_Γ F + (K K₄ C r) ‖f‖^p + (16 K K₃ δ/r²) ‖f‖^p`,
   and both coefficients are `≤ 1/4`. Only the upper weight bound `μ₁(s) ≤ C` is used; the lower
   bound `δ ≤ μ₁(s)` is what the paper needs in the converse (flawed, N-01) direction.
2. **Geometric half** (`exists_densityCondition_of_lowerDensity`; omitted in the paper). Theorem A
   (necessity) gives `D⁻(Γ) > crit`; this disc density is turned into the square counts of (1)
   by averaging the disc inequality over the centres of the discs (Tonelli), and the boundary
   layer of a big square is controlled with `m ≤ ν ≤ M`.

**Order of the constants.** `K` (sampling constant of `μ`); `Kc = Kc(φ, p)`
(`measure_ball_le_of_carleson`) and `C = Kc K` with `μ(D(z,1)) ≤ C`; `K₃, K₄, K₅` depending only
on `(M, p)` (light squares, discretization, Carleson); `r₀ = 1/(4 K K₄ C + 2)`; for `r ≤ r₀`:
`δ = r² / (64 K K₃ + 1)`; for each `z₀`: the margin `crit < c₁ < c₂ < D⁻(Γ)` and the radius `R`
(from the `liminf`), then `A₀ = max(4R, 8 c₂ M R / ((c₂ − c₁) m))` and `N = ⌈A₀/r⌉₊ + 1`.

## 1. Geometry of axis-parallel squares — all proved

**`axisSquare a b A`** `= {z : a ≤ Re z < a + A, b ≤ Im z < b + A}`. The square `S` of side `A`
shrunk by `t` on each side is `axisSquare (a + t) (b + t) (A − 2t)`; below
`S⁻ = axisSquare (a + R) (b + R) (A − 2R)` and `S⁻⁻ = axisSquare (a + 2R) (b + 2R) (A − 4R)`.

* **`measurableSet_axisSquare`**: intersection of `{c ≤ Re}`, `{Re < c}`, … (`measurableSet_le`,
  `measurableSet_lt`, `Complex.measurable_re/im`).
* **`volume_axisSquare`**: `|S| = ofReal A · ofReal A` (`volume_rect`, `add_sub_cancel_left`).
* **`axisSquare_shrink_subset`** (`t ≥ 0`): `linarith` on the four coordinates.
* **`ball_subset_axisSquare`**: if `z ∈ axisSquare (a+R) (b+R) (A−2R)` and `|w − z| < R` then
  `|Re(w − z)| < R`, `|Im(w − z)| < R` (`Complex.abs_re_le_norm`, `abs_lt`), so `w ∈ S`
  (`linarith`). No sign condition on `R`.
* **`bigSquare_eq_axisSquare`**:
  `bigSquare r z₀ N j k = axisSquare (Re z₀ + r j) (Im z₀ + r k) (N r)` (`bigSquare_eq`,
  `Complex.sub_re/im`, `linarith`).

## 2. From discs to squares — all proved

### 2.1. `setLIntegral_measure_ball_eq` (Tonelli)

For every s-finite `κ`, every set `E` and every `R`:
`∫_E κ(D(z,R)) dm(z) = ∫ |E ∩ D(w,R)| dκ(w)`.
Write `κ(D(z,R)) = ∫ 1_{D(z,R)}(w) dκ(w)` (`lintegral_indicator_one`), swap the integrals
(`lintegral_lintegral_swap`; the kernel `(z,w) ↦ 1_{D(z,R)}(w)` is the indicator of the open set
`{dist w z < R}` of `ℂ × ℂ`), and `∫_E 1_{D(z,R)}(w) dm(z) = |D(w,R) ∩ E|` (`dist_comm`,
`lintegral_indicator_one`, `Measure.restrict_apply measurableSet_ball`). `E` need not be
measurable. The same template as `lintegral_setLIntegral_ball_le` (M03).

### 2.2. `mul_measure_axisSquare_le_countMeasure` (averaging)

Hypotheses: `ν` s-finite, `Γ` countable, `R > 0`, `c ∈ [0,∞]`, and
`c ν(D(z,R)) ≤ #(Γ ∩ D(z,R))` (as `countMeasure Γ (ball z R)`) for every `z`. Conclusion:
`c ν(S⁻⁻) ≤ #(Γ ∩ S)` for every square `S = axisSquare a b A`.

Let `V = |D(0,R)|`, so `|D(w,R)| = V` for all `w` (`Measure.addHaar_ball_center`), `0 < V < ∞`
(`measure_ball_pos`, `measure_ball_lt_top`). No value of `π` is needed: `V` cancels.

* `ν`-side: for `w ∈ S⁻⁻`, `D(w,R) ⊆ S⁻` (`ball_subset_axisSquare` with `a + R`, `b + R`,
  `A − 2R`), so `|S⁻ ∩ D(w,R)| = V`, and by 2.1 with `κ = ν`, `E = S⁻`:
  `V ν(S⁻⁻) = ∫_{S⁻⁻} V dν ≤ ∫ |S⁻ ∩ D(w,R)| dν(w) = ∫_{S⁻} ν(D(z,R)) dm(z)`
  (`setLIntegral_const`, `setLIntegral_mono'`, `setLIntegral_le_lintegral`).
* `Γ`-side: `countMeasure Γ` is s-finite (a countable sum of Dirac masses). By 2.1 with
  `κ = countMeasure Γ`: `∫_{S⁻} #(Γ ∩ D(z,R)) dm(z) = ∫ |S⁻ ∩ D(γ,R)| d(countMeasure Γ)(γ)`, and
  `|S⁻ ∩ D(γ,R)| ≤ 1_S(γ) V` (if `γ ∉ S` the set is empty: `z ∈ S⁻`, `γ ∈ D(z,R)` ⟹ `γ ∈ S`), so
  the integral is `≤ V #(Γ ∩ S)` (`lintegral_indicator_const`).
* Chain: `c ν(S⁻⁻) V ≤ c ∫_{S⁻} ν(D(z,R)) ≤ ∫_{S⁻} c ν(D(z,R)) ≤ ∫_{S⁻} #(Γ ∩ D(z,R)) ≤ #(Γ ∩ S) V`
  (`lintegral_const_mul_le`, no measurability needed), and cancel `V`
  (`ENNReal.mul_le_mul_iff_left`).

### 2.3. `ofReal_mul_measure_axisSquare_le` (boundary layer)

Hypotheses: `IsBoundedLapWeight φ ν m M`, `0 ≤ c₁ ≤ c₂`, `R ≥ 0`, `4R ≤ A`,
`8 c₂ M R ≤ (c₂ − c₁) m A`. Conclusion: `c₁ ν(S) ≤ c₂ ν(S⁻⁻)`.

All the masses are finite (`ν(S) ≤ M |S| < ∞`). In reals, with `x = ν(S)`, `y = ν(S⁻⁻)`,
`v = ν(S ∖ S⁻⁻)`, `u = |S ∖ S⁻⁻|`: `v + y = x` and `u + (A − 4R)² = A²`
(`measure_sdiff_add_inter`, `S⁻⁻ ⊆ S`, `ENNReal.toReal_add`), so `u = 8RA − 16R²`; `v ≤ M u`
and `m A² ≤ x` (`measure_le`, `measure_ge`, `ENNReal.toReal_mono`). Then
`c₂ y − c₁ x = (c₂ − c₁) x − c₂ v ≥ (c₂ − c₁) m A² − 8 c₂ M R A + 16 c₂ M R² ≥ 0`
(`nlinarith` with the products of the hypotheses by `A`, `c₂ − c₁`, `c₂`). Back to `ℝ≥0∞` with
`ENNReal.ofReal_toReal`, `ENNReal.ofReal_mul`.

### 2.4. `exists_forall_mul_measure_ball_le` (unfolding the density)

If `c < D⁻(Γ) = liminf_{R→∞} inf_z #(Γ ∩ D(z,R))/ν(D(z,R))`, then eventually
`c < inf_z …` (`eventually_lt_of_lt_liminf`); pick such an `R > 0`
(`eventually_gt_atTop 0`). For every `z`, `c ≤ #(Γ ∩ D(z,R))/ν(D(z,R))` (`iInf_le`), hence
`c ν(D(z,R)) ≤ #(Γ ∩ D(z,R))` (`ENNReal.mul_le_of_le_div`, no side condition), and
`#(Γ ∩ D(z,R)) = countMeasure Γ (D(z,R))` (`countMeasure_apply`).

### 2.5. `exists_forall_mul_measure_axisSquare_le` (discs to squares)

Let `Γ` be countable with `crit < D⁻(Γ)`. Choose reals `c₁ < c₂` with
`crit < c₁ < c₂ < D⁻(Γ)` (`ENNReal.lt_iff_exists_real_btwn` twice; this replaces the margin
`1 + τ` of the sketch) and `R` from 2.4 for `c₂`. Put
`A₀ = max(4R, 8 c₂ M R / ((c₂ − c₁) m))`. For `A ≥ A₀` and every corner `(a, b)`:
`c₁ ν(S) ≤ c₂ ν(S⁻⁻) ≤ #(Γ ∩ S)` (2.3, then 2.2; `ν` is locally finite, hence s-finite).

### 2.6. `exists_densityCondition_of_lowerDensity`

`Γ = gridPoints (gridCenter r z₀) (heavySet μ r z₀ δ)` is countable (image of a subset of
`ℤ × ℤ`). Take `c`, `A₀` from 2.5 and `N = ⌈A₀/r⌉₊ + 1 > 0`, so `N r ≥ A₀`. For every block
`S = bigSquare r z₀ N j k = axisSquare (Re z₀ + r j) (Im z₀ + r k) (N r)`:
`c ν(S) ≤ #(Γ ∩ S) = n(S)` (`countMeasure_apply`, `encard_gridPoints_inter_bigSquare` with
`gridCenter_mem_gridSquare`, `ENat.toENNReal_coe`). Since `0 < m (N r)² ≤ ν(S) ≤ M (N r)² < ∞`,
`c ≤ n(S)/ν(S)` (`ENNReal.le_div_iff_mul_le`), so `crit < c ≤ inf_{j,k} n(S)/ν(S)`.

## 3. The centres of the heavy squares — all proved

### 3.1. Arithmetic helpers (private)

* `le_two_mul_of_le_add_mul`: `x ≠ ∞`, `e ≤ 1/2`, `x ≤ a + e x` ⟹ `x ≤ 2a` (`x − x/2 = x/2`,
  `ENNReal.sub_half`; `2 (x/2) = x`).
* `coe_mul_ofReal_le_quarter`: `r ≤ 1/(4X + 2)` ⟹ `X · ofReal r ≤ 1/4` (`X r ≤ X/(4X+2) ≤ 1/4`).
* `coe_mul_ofReal_div_le_quarter`: `Y · ofReal(16/r²) · ofReal(r²/(64Y + 1)) ≤ 1/4` for `r > 0`
  (`= 16Y/(64Y+1)`).

### 3.2. `exists_isSamplingSeq_heavyCentres`

Constants as in §0. `C = Kc K` (from the upper sampling inequality and
`measure_ball_le_of_carleson`; possibly `0`, no case split is needed). `r₀ = 1/(4 K K₄ C + 2)`,
so `r ≤ 1/2 ≤ 1`. `δ = r²/(64 K K₃ + 1)`. Fix `z₀`; `H = heavySet μ r z₀ δ`,
`μ₁ = μ|_{gridUnion H}`, `μ₂ = μ|_{gridUnion Hᶜ}`, `Γ = gridPoints (gridCenter r z₀) H`.

*Lower inequality.* For `f ∈ 𝓕^p_φ`, `W = ‖f‖^p < ∞`:

1. `W ≤ K ∫F dμ = K (∫F dμ₁ + ∫F dμ₂)` (lower sampling inequality, `ENNReal.inv_mul_le_iff`;
   `weightedIntegral_restrict_gridUnion_add_compl`).
2. `∫F dμ₁ ≤ ∑_{jk} μ₁(s_{jk}) F(centre) + K₄ C · ofReal r · W` (`weightedIntegral_discretization`
   (a) for `μ₁`, `μ₁(D(z,1)) ≤ μ(D(z,1)) ≤ C` by `Measure.restrict_apply_le`, `ρ = r`:
   `dist z (centre) ≤ (√2/2) r ≤ r ≤ 1/2`).
3. `∑ μ₁(s) F(centre) ≤ C ∑_Γ F` (`tsum_gridSquare_mul_le_weightedIntegral_countMeasure`:
   `μ₁(s) = 0` off `H`, `μ₁(s) ≤ C` on `H` by `heavy_weight_bounds`).
4. `∫F dμ₂ ≤ K₃ (16/r²) δ W` (`weightedIntegral_restrict_gridUnion_le` with `I = Hᶜ`; the light
   squares have mass `< δ`).
5. Hence `W ≤ K C ∑_Γ F + e W` with `e = K K₄ C r + K K₃ (16/r²) δ ≤ 1/4 + 1/4` (3.1), and
   `W ≤ 2 K C ∑_Γ F` (3.1).

*Upper inequality.* `#(Γ ∩ D(w,1)) ≤ 16/r²` (`countMeasure_gridPoints_ball_one_le`), so
`∑_Γ F ≤ K₅ (16/r²) W` (`weightedIntegral_le_of_ball_le`).

*Sampling constant.* `K' = 2 K C + K₅ (16/r²) + 1 > 0`.

### 3.3. `densityCondition_of_isSamplingMeasure` (pinned)

`r₀`, `δ` from 3.2; for `z₀`, `Γ` is sampling, so `theoremA` (necessity) gives `Γ' ⊆ Γ` with
`crit < D⁻(Γ')`; `lowerDensity_mono` gives `crit < D⁻(Γ)`; conclude with 2.6.

## 4. Lean statements

Verbatim from `SamplingMeasures/GridNecessity.lean` (header: copyright as in `Defs.lean`,
`import SamplingMeasures.Discretization`, module docstring,
`open MeasureTheory Metric Set Filter`, `open scoped ENNReal NNReal Topology`,
`noncomputable section`, `namespace SM`).

```lean
/-- The half-open square `[a, a + A) × [b, b + A)`, of side `A` and lower left corner `a + b i`. -/
def axisSquare (a b A : ℝ) : Set ℂ

/-- An axis-parallel square is measurable. -/
theorem measurableSet_axisSquare (a b A : ℝ) : MeasurableSet (axisSquare a b A)

/-- The area of `axisSquare a b A` (`0` if `A ≤ 0`). -/
theorem volume_axisSquare (a b A : ℝ) :
    volume (axisSquare a b A) = ENNReal.ofReal A * ENNReal.ofReal A

/-- Shrinking a square by `t ≥ 0` on each side gives a subset. -/
theorem axisSquare_shrink_subset (a b A : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    axisSquare (a + t) (b + t) (A - 2 * t) ⊆ axisSquare a b A

/-- The disc of radius `R` centred at a point of the square shrunk by `R` lies in the square. -/
theorem ball_subset_axisSquare {a b A R : ℝ} {z : ℂ}
    (hz : z ∈ axisSquare (a + R) (b + R) (A - 2 * R)) : ball z R ⊆ axisSquare a b A

/-- The big squares of the grid are axis-parallel squares of side `N r`. -/
theorem bigSquare_eq_axisSquare (r : ℝ) (z₀ : ℂ) (N : ℕ) (j k : ℤ) :
    bigSquare r z₀ N j k = axisSquare (z₀.re + r * j) (z₀.im + r * k) (N * r)

/-- Tonelli: `∫_E κ(D(z,R)) dm(z) = ∫ |E ∩ D(w,R)| dκ(w)` for every s-finite measure `κ` and
every set `E`. -/
theorem setLIntegral_measure_ball_eq (κ : Measure ℂ) [SFinite κ] (E : Set ℂ) (R : ℝ) :
    ∫⁻ z in E, κ (ball z R) = ∫⁻ w, volume (E ∩ ball w R) ∂κ

/-- **Averaging over the centres of the discs.** If `c ν(D(z,R)) ≤ #(Γ ∩ D(z,R))` for every disc
of radius `R`, then `c ν(S⁻⁻) ≤ #(Γ ∩ S)` for every square `S`, where `S⁻⁻` is `S` shrunk by
`2R` on each side.  (Integrate the hypothesis over the centres `z ∈ S⁻`, the square shrunk by
`R`, and use Tonelli on both sides.) -/
theorem mul_measure_axisSquare_le_countMeasure {ν : Measure ℂ} [SFinite ν] {Γ : Set ℂ}
    (hΓ : Γ.Countable) {R : ℝ} (hR : 0 < R) {c : ℝ≥0∞}
    (h : ∀ z : ℂ, c * ν (ball z R) ≤ countMeasure Γ (ball z R)) (a b A : ℝ) :
    c * ν (axisSquare (a + 2 * R) (b + 2 * R) (A - 4 * R)) ≤
      countMeasure Γ (axisSquare a b A)

/-- **The boundary layer of a big square is negligible.** If `m ≤ ν ≤ M`, `0 ≤ c₁ ≤ c₂` and the
side `A` is large with respect to `R` (`8 c₂ M R ≤ (c₂ - c₁) m A`), then
`c₁ ν(S) ≤ c₂ ν(S⁻⁻)`, where `S⁻⁻` is the square `S` of side `A` shrunk by `2R`. -/
theorem ofReal_mul_measure_axisSquare_le {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {c₁ c₂ R A : ℝ} (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂)
    (hR : 0 ≤ R) (hRA : 4 * R ≤ A) (hA : 8 * c₂ * M * R ≤ (c₂ - c₁) * m * A) (a b : ℝ) :
    ENNReal.ofReal c₁ * ν (axisSquare a b A) ≤
      ENNReal.ofReal c₂ * ν (axisSquare (a + 2 * R) (b + 2 * R) (A - 4 * R))

/-- Unfolding the lower density: if `c < D⁻(Γ)` there is a radius `R > 0` such that
`c ν(D(z,R)) ≤ #(Γ ∩ D(z,R))` for every `z`. -/
theorem exists_forall_mul_measure_ball_le {ν : Measure ℂ} {Γ : Set ℂ} {c : ℝ≥0∞}
    (hc : c < lowerDensity ν Γ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, c * ν (ball z R) ≤ countMeasure Γ (ball z R)

/-- **From discs to squares.** If a countable `Γ` has lower density `> 1/(2π)`, then there are
`c > 1/(2π)` and `A₀` such that every square `S` of side `A ≥ A₀` satisfies
`c ν(S) ≤ #(Γ ∩ S)`. -/
theorem exists_forall_mul_measure_axisSquare_le {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {Γ : Set ℂ} (hΓ : Γ.Countable)
    (h : criticalDensity < lowerDensity ν Γ) :
    ∃ c : ℝ≥0∞, criticalDensity < c ∧ ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ a b : ℝ,
      c * ν (axisSquare a b A) ≤ countMeasure Γ (axisSquare a b A)

/-- Disc density implies the density condition (1) for the heavy squares: if the centres of the
squares of mass `≥ δ` of the grid `(r, z₀)` have lower density `> 1/(2π)`, then (1) holds for some
`N`. -/
theorem exists_densityCondition_of_lowerDensity {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) (μ : Measure ℂ) {r : ℝ} (hr : 0 < r) (z₀ : ℂ) (δ : ℝ)
    (h : criticalDensity < lowerDensity ν
      (gridPoints (gridCenter r z₀) (heavySet μ r z₀ δ))) :
    ∃ N : ℕ, 0 < N ∧ DensityCondition ν μ r z₀ N δ

/-- Absorption in `ℝ≥0∞`: if `x ≤ a + e x` with `x < ∞` and `e ≤ 1/2`, then `x ≤ 2 a`. -/
private theorem le_two_mul_of_le_add_mul {x a e : ℝ≥0∞} (hx : x ≠ ∞) (he : e ≤ 2⁻¹)
    (h : x ≤ a + e * x) : x ≤ 2 * a

/-- The first smallness condition: `X r ≤ 1/4` for `r ≤ 1 / (4 X + 2)` (`X = K K₄ C`). -/
private theorem coe_mul_ofReal_le_quarter (X : ℝ≥0) {r : ℝ} (hr : r ≤ 1 / (4 * X + 2)) :
    (X : ℝ≥0∞) * ENNReal.ofReal r ≤ 4⁻¹

/-- The second smallness condition: `Y (16 / r²) δ ≤ 1/4` for `δ = r² / (64 Y + 1)`
(`Y = K K₃`). -/
private theorem coe_mul_ofReal_div_le_quarter (Y : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    (Y : ℝ≥0∞) * (ENNReal.ofReal (16 / r ^ 2) * ENNReal.ofReal (r ^ 2 / (64 * Y + 1))) ≤ 4⁻¹

/-- **The centres of the heavy squares form a sampling sequence** (pp. 564–565).  Let `μ` be a
sampling measure with constant `K`, and `μ(D(z,1)) ≤ C`.  There is `r₀ > 0` (depending on `K`, `C`,
`M`, `p`) such that for every grid of side `r ≤ r₀` and the threshold `δ = r² / (64 K K₃ + 1)`
(`K₃ = K₃(M, p)`, independent of the position `z₀` of the grid), the centres of the squares of
mass `≥ δ` form a sampling sequence. -/
theorem exists_isSamplingSeq_heavyCentres {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ z₀ : ℂ,
      IsSamplingSeq φ p (gridPoints (gridCenter r z₀) (heavySet μ r z₀ δ))

/-- **Theorem (p. 561), "only if"**: if `μ` is a sampling measure then the density condition (1)
holds for every grid of small side `r`, with a threshold `δ` that does not depend on the
position of the grid. -/
theorem densityCondition_of_isSamplingMeasure {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ z₀ : ℂ,
      ∃ N : ℕ, 0 < N ∧ DensityCondition ν μ r z₀ N δ
```

## 5. NOTEBOOK candidates

Checked against the printed PDF (pp. 561, 564–565).

1. **(G) p. 565, last paragraph of the proof: from Theorem A to (1).** "… and we get the theorem
   thanks to the characterization of the sampling sequences (Theorem A)." Theorem A gives a lower
   density of `Γ` (the centres of the heavy squares) measured on *discs* `D(z,R)`, `R → ∞`;
   condition (1) is a statement on the grid blocks `S` of side `N r` with `N` fixed, and
   `n(S) = #(Γ ∩ S)`. The passage is not written (p. 561 only says that squares could replace
   discs, citing [Lan67]). It needs `m ≤ Δφ ≤ M` and an averaging argument; a packing of `S` by
   disjoint discs does not suffice (it loses the ratio between `ν(S)` and the `ν`-mass of the
   discs, and the uncovered area). Fix: if `c₂ ν(D(z,R)) ≤ #(Γ ∩ D(z,R))` for all `z`, integrate
   over the centres `z ∈ S⁻` (`S` shrunk by `R`): by Tonelli
   `∫_{S⁻} #(Γ ∩ D(z,R)) dm ≤ |D(0,R)| #(Γ ∩ S)` and
   `∫_{S⁻} ν(D(z,R)) dm ≥ |D(0,R)| ν(S⁻⁻)`, so `c₂ ν(S⁻⁻) ≤ n(S)`; and
   `ν(S ∖ S⁻⁻) ≤ 8 M R N r ≤ (8 M R/(m N r)) ν(S)`, so `n(S) ≥ c₁ ν(S)` for any `c₁ < c₂` once
   `N ≥ 8 c₂ M R/((c₂ − c₁) m r)`. Here `N` depends on the grid position (through `R` and the
   margin of `Γ`), `δ` does not (`SM.exists_densityCondition_of_lowerDensity`,
   `SM.mul_measure_axisSquare_le_countMeasure`, `SM.ofReal_mul_measure_axisSquare_le`).
   Also noted by the referee, `reviews/rv0_counterexample.md` §6 step 5.
2. **(C) pp. 564–565: order of the constants.** The proof is correct in this direction with the
   order: sampling constant `K`; `C = sup_z μ(D(z,1))`; `r ≤ r₀(K, C, M, p)`
   (here `1/(4 K K₄ C + 2)`); `δ = c r²` with `c = c(K, M, p)` (here `1/(64 K K₃ + 1)`); then
   `N` depending on the grid. The text chooses `δ` "small with respect to `r`" first and `r`
   small afterwards; this is consistent because the discretization error `K₄ C r ‖f‖^p` does not
   depend on `δ` (contrast N-01, where the constant depends on `r`). Consequently (1) holds for
   *every* grid of side `r ≤ r₀`, at every position, with `δ` independent of the position
   (`SM.densityCondition_of_isSamplingMeasure`), which is what the corrected Theorem (N-02) uses.
3. **(S) pp. 564–565: one absorption suffices.** The intermediate statements "`μ₁` is sampling"
   and "`μ₁*` is sampling" are not needed: `‖f‖^p ≤ K ∫F dμ₁ + K ∫F dμ₂ ≤ K C ∑_Γ F +
   (K K₄ C r + 16 K K₃ δ / r²) ‖f‖^p`, and both coefficients are `≤ 1/4`. Only the upper weight
   bound `μ₁(s) ≤ C` is used; the bound `μ₁(s) ≥ δ` (cf. N-10) is not needed in this direction.
   The upper (Carleson) inequality for `Γ` comes from the separation of the centres
   (`#(Γ ∩ D(z,1)) ≤ 16/r²`), not from `μ₁*`.

(N-04, N-10, N-11, N-12 of `NOTEBOOK.md` concern the same pages and are used as recorded there.)

## 6. Requests

None.

## 7. Implementation notes

* Deviations from the sketch in the task: no margin `τ` (two reals `crit < c₁ < c₂ < D⁻(Γ)`
  instead); no value of `π` (`V = |D(0,R)|` cancels); the same Tonelli lemma (2.1) is applied to
  `ν` and to `countMeasure Γ` (this needs `Γ` countable, for s-finiteness; it is the image of a
  subset of `ℤ × ℤ`); `S⁻`, `S⁻⁻` are explicit shrunk squares; a single absorption (3.2); the
  discretization is applied with `ρ = r` (not `(√2/2) r`); `C = Kc K` may be `0`, the sampling
  constant of `Γ` carries a `+ 1`.
* The disc-to-square step is stated for arbitrary axis-parallel squares and arbitrary countable
  `Γ` (`exists_forall_mul_measure_axisSquare_le`), so that M09/M10 can reuse it.
* Lean note: in `exists_isSamplingSeq_heavyCentres`, `refine ⟨2 * (K * C) + …, hK', …⟩` with the
  explicit witness hits a `whnf` timeout (the local definitions introduced by `set`); naming the
  constant with `set K' := …` and `refine ⟨_, hK', …⟩` is instantaneous.
