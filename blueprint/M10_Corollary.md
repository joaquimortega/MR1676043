# M10 — `Corollary.lean`, `Strip.lean`, `Main.lean`: the Corollary and the strip remark (p. 562)

**Paper pages.** 562 (Corollary of Janson–Peetre–Rochberg; remark on erasing the mass on a strip;
definition of relatively dense sets). Bibliography p. 565–566.

**Status.** Everything in the three files is proved; there is no `sorry` in them.
`isSamplingMeasure_restrict_compl_strip` is axiom-clean (`propext`, `Classical.choice`,
`Quot.sound`) since M05/M06 were merged. `corollary_JPR` still shows `sorryAx`, which comes only
from the M08/M09 stubs (`densityCondition_of_isSamplingMeasure`,
`isSamplingMeasure_of_forall_densityCondition`). **Statement problem:** the hypothesis
`hE : MeasurableSet E` of the pinned `corollary_JPR` is not used, and the unused-variables linter
flags it (§6, Requests). It is kept verbatim, and the warning is left visible.

**Depends on.**
* M01 `Bridge.lean`: `weightedIntegral_restrict_le`, `IsBoundedLapWeight.M_pos`.
* M03 `Carleson.lean`: `isCarlesonMeasure_iff`.
* M04 `Grid.lean`: `gridSquare`/`bigSquare` geometry (`measurableSet_gridSquare`,
  `measurableSet_bigSquare`, `volume_gridSquare`, `volume_bigSquare`, `measure_bigSquare`,
  `heavyCount_eq_sum`, `ball_subset_bigSquare`, `gridSquare_subset_bigSquare`,
  `dist_le_of_mem_bigSquare`, `dist_le_of_mem_gridSquare`, `gridIndex`,
  `mem_gridSquare_gridIndex`).
* M05 `Sufficiency.lean`: `isSamplingMeasure_of_concentration`,
  `IsCarlesonMeasure.isSamplingMeasure`.
* M06 `Necessity.lean`: `exists_concentration_of_isSamplingMeasure`,
  `IsSamplingMeasure.isCarlesonMeasure`, `IsSamplingMeasure.isReverseCarlesonMeasure`.
* M08 `GridNecessity.lean`: `densityCondition_of_isSamplingMeasure`.
* M09 `GridSufficiency.lean`: `isSamplingMeasure_of_forall_densityCondition`.

**Provides.** `corollary_JPR`, `isSamplingMeasure_restrict_compl_strip` (main results); the
`E`-generic halves `isReverseCarlesonMeasure_of_isRelativelyDense`,
`isRelativelyDense_of_isReverseCarlesonMeasure`; reusable helpers
`measure_bigSquare_le_heavyCount_mul_add`, `densityCondition_of_mul_le_heavyCount`,
`exists_heavy_of_densityCondition`, `isCarlesonMeasure_volume_restrict`,
`half_mul_measure_bigSquare_le_heavyCount`, `densityCondition_volume_restrict`,
`criticalDensity_lt_lowerDensity_diff`, `encard_le_of_isSeparated_of_rect`,
`encard_inter_strip_inter_ball_le`, `eventually_encard_inter_strip_le`. The purely local helpers
are `private`: `ofReal_le_volume_restrict_bigSquare` (Corollary), and
`IsBoundedLapWeight.ofReal_mul_le_measure_ball`, `IsBoundedLapWeight.measure_ball_ne_zero`,
`IsBoundedLapWeight.measure_ball_ne_top`, `card_Icc_floor_le`, `dist_conj_mul_conj_mul`,
`ball_subset_compl_strip` (Strip). Making them private avoids name clashes with M08/M09 when
`Main.lean` imports everything. `Main.lean` imports every module with a main result.

## 1. Overview

**Corollary** (p. 562). For `E ⊆ ℂ`: `‖f‖^p ≲ ∫_E F dm` for all `f ∈ 𝓕^p_φ` iff `E` is relatively
dense (`∃ R, β > 0, ∀ z, |E ∩ D(z,R)| ≥ β`). The paper calls it "a direct consequence of the
theorem". Its "if" half uses the "if" direction of the Theorem, which is false as printed (N-01).
Here it is derived from the corrected grid form (N-02): for `χ_E dm`, condition (1) holds for
**every** translate of a grid of suitable side `r`, with `N`, `δ` independent of the translate.
So the paper's remark is right once the corrected Theorem is used. The "only if" half needs only
the necessity of (1) (M08).

Neither direction uses the measurability of `E`. All the `restrict_apply` steps are taken on grid
squares, blocks or discs, which are measurable, so `(volume.restrict E) s = |s ∩ E|`, with `|·|`
the Lebesgue outer measure when `E` is not measurable.

**Strip remark** (p. 562). "If we have a sampling measure `μ` and we alter it by erasing its mass on
an arbitrary big strip it will remain a sampling measure." The paper justifies it through (1),
whose sufficiency is false as printed. The proof here uses the sequence form (M05/M06):
1. `μ` sampling gives a `σ`-separated `Γ` with `D⁻(Γ) > 1/(2π)` and `inf_Γ μ(D(γ,η)) > 0` for
   every `η`.
2. Remove the points of `Γ` in the wider strip `T₁ = strip u c (|W|+1)`. They are `O(R)` in a disc
   of radius `R`, while `ν(D(z,R)) ≥ m π R²`, so the lower density is unchanged.
3. The discs `D(γ, η)`, `η ≤ 1`, around the remaining points do not meet `T = strip u c W`.

The README suggests an area computation for the strip count (rotation invariance of `volume`).
I counted grid squares in rotated coordinates instead (§3.3), which needs only that `z ↦ ū z` is
an isometry, and no measure theory.

## 2. `Corollary.lean`

### 2.1 `isCarlesonMeasure_volume_restrict`
`∫ F d(χ_E dm) ≤ 1 · ∫ F dm` (`weightedIntegral_restrict_le`), so `K = 1`.

### 2.2 `measure_bigSquare_le_heavyCount_mul_add`
If `μ(s) ≤ c` for every little square, then `μ(S) ≤ n(S) c + N² δ` for every block `S`
(`δ` enters as `ofReal δ`). Proof: `measure_bigSquare` and `heavyCount_eq_sum` write both sides as
double sums over `a, b < N`. Pointwise, `μ(s) ≤ [ofReal δ ≤ μ(s)] · c + ofReal δ`:
* if `s` is heavy, `μ(s) ≤ c ≤ c + δ`;
* otherwise `μ(s) < δ`.
Sum, and use `Finset.sum_add_distrib`, `Finset.sum_mul`, `Finset.sum_const`.

### 2.3 `densityCondition_of_mul_le_heavyCount`
If `crit < a` and `a ν(S) ≤ n(S)` for every block, with `0 < ν(S) < ∞`, then (1) holds. Use
`le_iInf₂`, and `ENNReal.le_div_iff_mul_le` (which needs `ν(S) ≠ 0` and `ν(S) ≠ ∞`).

### 2.4 `ofReal_le_volume_restrict_bigSquare`
If `N r ≥ 2R`, the block contains `ball(c_S, N r / 2) ⊇ ball(c_S, R)` (`ball_subset_bigSquare`), so
`(χ_E dm)(S) = |S ∩ E| ≥ |E ∩ D(c_S, R)| ≥ β`.

### 2.5 `half_mul_measure_bigSquare_le_heavyCount` (the key estimate)
Hypotheses: `|E ∩ D(z,R)| ≥ β` for all `z`, `R, β > 0`, and `0 < r ≤ 1`, `r ≤ q := β / Q` with
`Q := M (2R+1)²`. Let `N := ⌈2R/r⌉₊` and `δ := β/(2N²)`.

Claim: for every `z₀, j, k`, `(1/2) ν(S) ≤ n(S)`, where `S = bigSquare r z₀ N j k` and
`μ = volume.restrict E`.
* `N ≥ 1`. Also `2R ≤ N r` (`Nat.le_ceil`) and `N r < 2R + r ≤ 2R + 1` (`Nat.ceil_lt_add_one`).
* Every little square has `μ(s) ≤ |s| = r²`. By 2.2 and 2.4,
  `β ≤ μ(S) ≤ n(S) r² + N² δ = n(S) r² + β/2`, hence `β/2 ≤ n(S) r²` (cancel the finite
  `ofReal (β/2)`).
* `ν(S) ≤ M |S| = M (N r)² ≤ M (2R+1)² = Q`.
* `r² Q = r (r Q) ≤ 1 · β`, so `(1/2) Q r² ≤ β/2`.
* Therefore `(1/2) ν(S) r² ≤ (1/2) Q r² ≤ β/2 ≤ n(S) r²`. Cancel `r² ∈ (0, ∞)`
  (`ENNReal.mul_le_mul_iff_left`).

### 2.6 `densityCondition_volume_restrict`
Apply 2.3 with `a = 1/2`:
* `1/(2π) < 1/2` because `π > 3`;
* `ν(S) ≥ m (N r)² > 0` and `ν(S) ≤ M (N r)² < ∞` (`measure_ge`, `measure_le`, `volume_bigSquare`);
* the bound comes from 2.5.

### 2.7 `isReverseCarlesonMeasure_of_isRelativelyDense` (Corollary, "if")
Take `r := min 1 (β/(M(2R+1)²)) > 0`. Then `(χ_E dm)(D(z,1)) ≤ |D(z,1)| = π`
(`Complex.volume_ball`), so `C = NNReal.pi`. By 2.6, every translate `z₀` satisfies (1) with
`N = ⌈2R/r⌉₊` and `δ = β/(2N²) > 0`. `isSamplingMeasure_of_forall_densityCondition` (M09) gives
sampling, and `IsSamplingMeasure.isReverseCarlesonMeasure` (M06) gives the lower inequality.

Explicit constants: `r = min(1, β/(M(2R+1)²))`, `N = ⌈2R/r⌉`, `δ = β/(2N²)`,
`inf_S n(S)/ν(S) ≥ 1/2`.

### 2.8 `exists_heavy_of_densityCondition`
`crit < n(S)/ν(S)` forces `n(S) ≠ 0`, because `0/x = 0`. Hence the filter defining `heavyCount` is
nonempty (`Finset.card_pos`), which gives `a, b < N` with `μ(s_{j+a,k+b}) ≥ δ`.

Lean note: `h.trans_le (iInf₂_le j k)` on the unfolded `DensityCondition` times out at `isDefEq`.
`lt_of_lt_of_le h (iInf_le_of_le j (iInf_le_of_le k le_rfl))` works.

### 2.9 `isRelativelyDense_of_isReverseCarlesonMeasure` (Corollary, "only if")
* `χ_E dm` is Carleson (2.1) and reverse Carleson, hence sampling
  (`IsCarlesonMeasure.isSamplingMeasure`).
* `densityCondition_of_isSamplingMeasure` (M08) gives `r := r₀ > 0`, `δ > 0` and, for `z₀ = 0`, an
  `N ≥ 1` with (1).
* Given `z`, let `(j,k) = gridIndex r 0 z`. The block `S = bigSquare r 0 N j k` contains `z`
  (sub-square `a = b = 0`) and, by 2.8, a little square `s` with `|s ∩ E| = (χ_E dm)(s) ≥ δ`.
* Any `w ∈ s` has `dist w z ≤ √2 N r` (`dist_le_of_mem_bigSquare`). So `s ⊆ D(z, √2 N r + 1)` and
  `|E ∩ D(z, R)| ≥ δ`, with `R = √2 N r + 1`, `η = δ`.

### 2.10 `corollary_JPR`
`⟨2.9, 2.7⟩`. `hE` is unused (§7).

Degenerate case `E = ∅`: `volume.restrict ∅ = 0`, so `∫ F d(χ_E dm) = 0`. The reverse Carleson
inequality fails for any `f ≠ 0` of `𝓕^p_φ` (for example a peak function), and `∅` is not
relatively dense. Both sides are false, consistently with the statement.

## 3. `Strip.lean`

### 3.1 Discs of the weight
* `ofReal_mul_le_measure_ball` (for `R ≥ 0`): `ν(D(z,R)) ≥ m |D(z,R)| = m π R²`
  (`Complex.volume_ball`, `NNReal.coe_real_pi`).
* `measure_ball_ne_zero` (`R > 0`) follows from it.
* `measure_ball_ne_top`: `ν(D) ≤ M |D| < ∞` (`measure_ball_lt_top`).

### 3.2 `criticalDensity_lt_lowerDensity_diff`
Hypotheses:
* `crit < D⁻(Γ)`;
* `0 < ν(D(z,R)) < ∞` for `R > 0`;
* for every `ε > 0`, eventually in `R`, `#(Γ ∩ A ∩ D(z,R)) ≤ ε ν(D(z,R))` for all `z`.

Conclusion: `crit < D⁻(Γ ∖ A)`.

Proof:
1. `ENNReal.lt_iff_exists_real_btwn` gives a real `t` with `crit < t < D⁻(Γ)`, so `1/(2π) < t`.
   Put `d := (t − 1/(2π))/2 > 0`. Then `crit < t − d`.
2. `eventually_lt_of_lt_liminf`: for all large `R` and all `z`, `t < #(Γ∩D)/ν(D)`, hence
   `t ν(D) ≤ #(Γ∩D)` (`ENNReal.mul_le_of_le_div`).
3. Also, eventually, `#(Γ∩A∩D) ≤ d ν(D)`, and `R > 0`.
4. `Γ ∩ D ⊆ ((Γ∖A) ∩ D) ∪ (Γ ∩ A ∩ D)` (`encard_union_le`). Combining,
   `(t − d) ν(D) + d ν(D) = t ν(D) ≤ #((Γ∖A)∩D) + d ν(D)`.
5. Cancel the finite `d ν(D)` and divide (`ENNReal.le_div_iff_mul_le`).
6. `le_iInf`, then `le_liminf_of_le` gives `t − d ≤ D⁻(Γ∖A)`.

### 3.3 Counting separated points in a strip
* `card_Icc_floor_le`: `#{⌊(x−ρ)/h⌋, …, ⌊(x+ρ)/h⌋} ≤ 2ρ/h + 2`. This is the same computation as
  the `key` step inside `card_gridCover_le` (M04), which is not a standalone lemma there.
* `encard_le_of_isSeparated_of_rect`: `P` is `σ`-separated in `{|Re v − x| ≤ ρ, |Im v − y| ≤ w}`.
  Use the grid of side `t = σ/2` with vertex `0`.
  * `gridIndex t 0` is injective on `P`: two points with the same index lie in one square, so they
    are at distance `≤ √2 t < σ`, hence equal.
  * It maps `P` into `Icc ⌊(x−ρ)/t⌋ ⌊(x+ρ)/t⌋ ×ˢ Icc ⌊(y−w)/t⌋ ⌊(y+w)/t⌋` (`Int.floor_mono`).
  * Therefore `#P ≤ (2ρ/t + 2)(2w/t + 2) = (4ρ/σ + 2)(4w/σ + 2)`.
* `dist_conj_mul_conj_mul`: `|ū a − ū b| = |u| |a − b| = |a − b|`.
* `encard_inter_strip_inter_ball_le`: map `Γ ∩ strip u c V ∩ D(z,R)` by `w ↦ ū w`.
  * The map is injective (`ū ≠ 0`), and its image is `σ`-separated (isometry).
  * Every image point `v = ū γ` satisfies `|Im v − c| ≤ V` (definition of `strip`) and
    `|Re v − Re(ū z)| ≤ |ū γ − ū z| < R`.
  * Hence `#(Γ ∩ strip ∩ D(z,R)) ≤ (4R/σ + 2)(4V/σ + 2)`. This is **linear in `R`**; the existing
    `encard_inter_closedBall_le` of M04 is quadratic and would not suffice.
* `eventually_encard_inter_strip_le`: let `B = 4V/σ + 2` and `κ = ε m π`. For
  `R ≥ max(1, (4/σ + 2) B / κ)`:
  `(4R/σ + 2) B ≤ (4/σ + 2) R B ≤ κ R² = ε (m π R²) ≤ ε ν(D(z,R))`.

### 3.4 `ball_subset_compl_strip`
If `γ ∉ strip u c (|W|+1)` and `|w − γ| < 1`, then
`|Im(ū γ) − Im(ū w)| ≤ |ū γ − ū w| = |γ − w| < 1`. So `|Im(ū w) − c| ≤ W` would give
`|Im(ū γ) − c| < |W| + 1`, a contradiction. Using `|W| + 1` instead of `W + 1` removes the case
`W < 0`. For `W < 0` the strip is empty and the statement is trivially true, but the counting
lemma wants a nonnegative width.

### 3.5 `isSamplingMeasure_restrict_compl_strip`
* `exists_concentration_of_isSamplingMeasure` gives `Γ`, `σ`, `hdens` and `hconc`.
* `IsSamplingMeasure.isCarlesonMeasure` and `isCarlesonMeasure_iff` give `C` with
  `μ(D(z,1)) ≤ C`, so `μ' = μ|_{Tᶜ}` satisfies `μ'(D(z,1)) ≤ C` (`Measure.restrict_apply_le`).
* Take `Γ' = Γ ∖ T₁`, `T₁ = strip u c (|W|+1)`. It is `σ`-separated, and `crit < D⁻(Γ')` by 3.2
  with `A = T₁`, using 3.1 and 3.3.
* Concentration: given `η > 0`, take the `δ` of `hconc` at `η' = min η 1`. For `γ ∈ Γ'`,
  `D(γ, η') ⊆ D(γ,1) ⊆ Tᶜ` (3.4), so `μ'(D(γ,η)) ≥ μ'(D(γ,η')) = μ(D(γ, η') ∩ Tᶜ) = μ(D(γ,η')) ≥ δ`.
  `restrict_apply` is applied to the disc, so `T` need not be measurable.
* `isSamplingMeasure_of_concentration` (M05) concludes.

Degenerate cases of the pinned statement:
* `W < 0`: the strip is empty and the statement is trivial; the proof covers it.
* `u = 0` is excluded by `hu`. Without `hu`, `u = 0, c = 0, W = 0` gives `strip = univ` and
  `μ' = 0`, which is not sampling, so `hu` is needed.
* `|u| ≠ 1, u ≠ 0` would also be true (the strip has width `2W/|u|`), but it is not the pinned
  form.

## 4. `Main.lean`

It imports `Bridge`, `LocalEstimates`, `Carleson`, `Counterexample`, `Sufficiency`, `Necessity`,
`GridNecessity`, `GridSufficiency`, `Corollary`, `Strip`, and has a docstring listing the main
results with their Lean names. No declarations.

## 5. Lean statements (verbatim)

```lean
-- Corollary.lean  (imports SamplingMeasures.GridSufficiency, SamplingMeasures.Necessity)

/-- `χ_E dm` is a Carleson measure, with constant `1`. -/
theorem isCarlesonMeasure_volume_restrict (φ : ℂ → ℝ) (p : ℝ) (E : Set ℂ) :
    IsCarlesonMeasure φ p (volume.restrict E)

/-- If every little square of a big square has mass `≤ c`, the mass of the big square is at most
`n(S) c + N² δ`: the heavy squares contribute at most `c` each, the light ones less than `δ`. -/
theorem measure_bigSquare_le_heavyCount_mul_add (μ : Measure ℂ) {r : ℝ} {z₀ : ℂ} {c : ℝ≥0∞}
    (hc : ∀ j k, μ (gridSquare r z₀ j k) ≤ c) (δ : ℝ) (N : ℕ) (j k : ℤ) :
    μ (bigSquare r z₀ N j k) ≤
      heavyCount μ r z₀ δ N j k * c + (N : ℝ≥0∞) ^ 2 * ENNReal.ofReal δ

/-- A uniform lower bound `a ν(S) ≤ n(S)`, `a > 1/(2π)`, over the big squares gives the density
condition (1). -/
theorem densityCondition_of_mul_le_heavyCount {ν μ : Measure ℂ} {r : ℝ} {z₀ : ℂ} {N : ℕ}
    {δ : ℝ} {a : ℝ≥0∞} (ha : criticalDensity < a)
    (hν0 : ∀ j k, ν (bigSquare r z₀ N j k) ≠ 0) (hν : ∀ j k, ν (bigSquare r z₀ N j k) ≠ ∞)
    (h : ∀ j k, a * ν (bigSquare r z₀ N j k) ≤ heavyCount μ r z₀ δ N j k) :
    DensityCondition ν μ r z₀ N δ

/-- If `|E ∩ D(z, R)| ≥ β` for all `z` and `N r ≥ 2R`, every big square of side `N r` carries
`χ_E`-mass at least `β`: it contains a disc of radius `R`. -/
private theorem ofReal_le_volume_restrict_bigSquare {E : Set ℂ} {R β : ℝ}
    (hE : ∀ z : ℂ, ENNReal.ofReal β ≤ volume (E ∩ ball z R)) {r : ℝ} {N : ℕ}
    (hN : 2 * R ≤ N * r) (z₀ : ℂ) (j k : ℤ) :
    ENNReal.ofReal β ≤ volume.restrict E (bigSquare r z₀ N j k)

/-- **The key estimate of the Corollary, "if"** (p. 562).  Let `|E ∩ D(z, R)| ≥ β` for all `z`,
and let `0 < r ≤ min 1 (β / (M (2R + 1)²))`, `N = ⌈2R / r⌉`, `δ = β / (2N²)`.  Then every big square
`S` of every grid of side `r` has `n(S) ≥ ν(S) / 2` for `μ = χ_E dm`. -/
theorem half_mul_measure_bigSquare_le_heavyCount {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {E : Set ℂ} {R β : ℝ} (hR : 0 < R) (hβ : 0 < β)
    (hE : ∀ z : ℂ, ENNReal.ofReal β ≤ volume (E ∩ ball z R)) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hrβ : r ≤ β / (M * (2 * R + 1) ^ 2)) (z₀ : ℂ) (j k : ℤ) :
    ENNReal.ofReal (1 / 2) * ν (bigSquare r z₀ ⌈2 * R / r⌉₊ j k) ≤
      heavyCount (volume.restrict E) r z₀ (β / (2 * (⌈2 * R / r⌉₊ : ℝ) ^ 2)) ⌈2 * R / r⌉₊
        j k

/-- **The density condition (1) for `χ_E dm`** (Corollary, "if"): with `r`, `N`, `δ` as in
`half_mul_measure_bigSquare_le_heavyCount`, every translate of the grid of side `r` satisfies (1)
(with `n(S) / ν(S) ≥ 1/2 > 1/(2π)`). -/
theorem densityCondition_volume_restrict {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {E : Set ℂ} {R β : ℝ} (hR : 0 < R) (hβ : 0 < β)
    (hE : ∀ z : ℂ, ENNReal.ofReal β ≤ volume (E ∩ ball z R)) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hrβ : r ≤ β / (M * (2 * R + 1) ^ 2)) (z₀ : ℂ) :
    DensityCondition ν (volume.restrict E) r z₀ ⌈2 * R / r⌉₊
      (β / (2 * (⌈2 * R / r⌉₊ : ℝ) ^ 2))

/-- **Corollary, "if"** (p. 562): if `E` is relatively dense then
`‖f‖^p_{φ,p} ≲ ∫_E |f|^p e^{-pφ} dm` for all `f ∈ 𝓕^p_φ`.  (`E` need not be measurable.) -/
theorem isReverseCarlesonMeasure_of_isRelativelyDense {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {E : Set ℂ}
    (hE : IsRelativelyDense E) : IsReverseCarlesonMeasure φ p (volume.restrict E)

/-- Under the density condition (1), every big square contains a heavy little square. -/
theorem exists_heavy_of_densityCondition {ν μ : Measure ℂ} {r : ℝ} {z₀ : ℂ} {N : ℕ} {δ : ℝ}
    (h : DensityCondition ν μ r z₀ N δ) (j k : ℤ) :
    ∃ a < N, ∃ b < N, ENNReal.ofReal δ ≤ μ (gridSquare r z₀ (j + a) (k + b))

/-- **Corollary, "only if"** (p. 562): if `‖f‖^p_{φ,p} ≲ ∫_E |f|^p e^{-pφ} dm` for all
`f ∈ 𝓕^p_φ` then `E` is relatively dense.  (`E` need not be measurable.) -/
theorem isRelativelyDense_of_isReverseCarlesonMeasure {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {E : Set ℂ}
    (h : IsReverseCarlesonMeasure φ p (volume.restrict E)) : IsRelativelyDense E

/-- **Corollary** (Janson–Peetre–Rochberg, p. 562).  A set `E ⊆ ℂ` satisfies
`∫_ℂ |f|^p e^{-pφ} dm ≲ ∫_E |f|^p e^{-pφ} dm` for all `f ∈ 𝓕^p_φ` if and only if `E` is
relatively dense in `ℂ`, that is, `inf_{z ∈ ℂ} |E ∩ D(z, R)| > 0` for some `R > 0`.  The paper
assumes `E` measurable; this is not needed (`|·|` is the Lebesgue outer measure, NOTEBOOK N-15). -/
theorem corollary_JPR {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {E : Set ℂ} :
    IsReverseCarlesonMeasure φ p (volume.restrict E) ↔ IsRelativelyDense E

-- Strip.lean  (imports SamplingMeasures.Necessity; `open scoped ComplexConjugate`)

/-- `ν(D(z, R)) ≥ m π R²` for `R ≥ 0`. -/
private theorem IsBoundedLapWeight.ofReal_mul_le_measure_ball {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ENNReal.ofReal (m * Real.pi * R ^ 2) ≤ ν (ball z R)

/-- `ν(D(z, R)) > 0` for `R > 0`. -/
private theorem IsBoundedLapWeight.measure_ball_ne_zero {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) (z : ℂ) {R : ℝ} (hR : 0 < R) : ν (ball z R) ≠ 0

/-- `ν(D(z, R)) < ∞`. -/
private theorem IsBoundedLapWeight.measure_ball_ne_top {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) (z : ℂ) (R : ℝ) : ν (ball z R) ≠ ∞

/-- Removing from `Γ` a set `A` that carries, for every `ε > 0` and all large `R`, at most
`ε ν(D(z, R))` points of `Γ` in every disc `D(z, R)` does not destroy the strict inequality
`D⁻_φ(Γ) > 1/(2π)`. -/
theorem criticalDensity_lt_lowerDensity_diff {ν : Measure ℂ} {Γ A : Set ℂ}
    (hΓ : criticalDensity < lowerDensity ν Γ)
    (hν0 : ∀ z : ℂ, ∀ R : ℝ, 0 < R → ν (ball z R) ≠ 0) (hν : ∀ z : ℂ, ∀ R : ℝ, ν (ball z R) ≠ ∞)
    (hA : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ z : ℂ,
      ((Γ ∩ A ∩ ball z R).encard : ℝ≥0∞) ≤ ENNReal.ofReal ε * ν (ball z R)) :
    criticalDensity < lowerDensity ν (Γ \ A)

/-- At most `2ρ/h + 2` integers `n` satisfy `⌊(x - ρ)/h⌋ ≤ n ≤ ⌊(x + ρ)/h⌋`. -/
private theorem card_Icc_floor_le {h : ℝ} (hh : 0 < h) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) :
    ((Finset.Icc ⌊(x - ρ) / h⌋ ⌊(x + ρ) / h⌋).card : ℝ) ≤ 2 * ρ / h + 2

/-- A `σ`-separated set inside the rectangle `|Re v - x| ≤ ρ`, `|Im v - y| ≤ w` has at most
`(4ρ/σ + 2)(4w/σ + 2)` points: distinct points lie in distinct squares of the grid of side
`σ/2`. -/
theorem encard_le_of_isSeparated_of_rect {P : Set ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → σ ≤ dist a b) {x y ρ w : ℝ} (hρ : 0 ≤ ρ) (hw : 0 ≤ w)
    (hP : ∀ v ∈ P, |v.re - x| ≤ ρ ∧ |v.im - y| ≤ w) :
    (P.encard : ℝ≥0∞) ≤ ENNReal.ofReal ((4 * ρ / σ + 2) * (4 * w / σ + 2))

/-- Multiplication by `ū`, `|u| = 1`, is an isometry of `ℂ`. -/
private theorem dist_conj_mul_conj_mul {u : ℂ} (hu : ‖u‖ = 1) (a b : ℂ) :
    dist (conj u * a) (conj u * b) = dist a b

/-- A `σ`-separated set has at most `(4R/σ + 2)(4V/σ + 2)` points in `strip u c V ∩ D(z, R)`:
linear growth in `R`. -/
theorem encard_inter_strip_inter_ball_le {Γ : Set ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → σ ≤ dist a b) {u : ℂ} (hu : ‖u‖ = 1) (c : ℝ) {V : ℝ}
    (hV : 0 ≤ V) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ((Γ ∩ strip u c V ∩ ball z R).encard : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 * R / σ + 2) * (4 * V / σ + 2))

/-- The points of a separated `Γ` in a strip have zero density: for every `ε > 0` and all large
`R`, `#(Γ ∩ T ∩ D(z, R)) ≤ ε ν(D(z, R))` for all `z`. -/
theorem eventually_encard_inter_strip_le {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {Γ : Set ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → σ ≤ dist a b) {u : ℂ} (hu : ‖u‖ = 1) (c : ℝ) {V : ℝ}
    (hV : 0 ≤ V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ z : ℂ,
      ((Γ ∩ strip u c V ∩ ball z R).encard : ℝ≥0∞) ≤ ENNReal.ofReal ε * ν (ball z R)

/-- A unit disc centred outside the strip of half-width `|W| + 1` does not meet the strip of
half-width `W`. -/
private theorem ball_subset_compl_strip {u : ℂ} (hu : ‖u‖ = 1) {c W : ℝ} {γ : ℂ}
    (hγ : γ ∉ strip u c (|W| + 1)) : ball γ 1 ⊆ (strip u c W)ᶜ

/-- **Remark (p. 562)**: erasing the mass of a sampling measure on a strip.  If `μ` is a sampling
measure for `𝓕^p_φ`, so is its restriction to the complement of any strip
`{z : |Im (ū z) - c| ≤ W}`, `|u| = 1`. -/
theorem isSamplingMeasure_restrict_compl_strip {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) {u : ℂ} (hu : ‖u‖ = 1) (c W : ℝ) :
    IsSamplingMeasure φ p (μ.restrict (strip u c W)ᶜ)
```

## 6. NOTEBOOK candidates (p. 562; each checked against the printed PDF, page 4, and pp. 565–566)

1. **(C) "The following corollary is a direct consequence of the theorem"; "A measurable set
   `E`".** True for the corrected grid form (N-02, already noted there), with explicit constants.
   If `|E ∩ D(z,R)| ≥ β` for all `z`, then for `r = min(1, β/(M(2R+1)²))`, `N = ⌈2R/r⌉` and
   `δ = β/(2N²)`, *every* grid of side `r` (every translate) satisfies (1) for `χ_E dm`, with
   `inf_S n(S)/∫_S Δφ ≥ 1/2`. The reason is that every block of side `N r ≥ 2R` contains a disc
   `D(z,R)`, and the light squares carry `< N² δ = β/2` of its mass. Read with the printed (false)
   "if" direction alone, the corollary would rest on N-01. Measurability of `E` is never used.
   With `|·|` the Lebesgue outer measure, the definition of "relatively dense" and the Corollary
   hold for every `E ⊆ ℂ` (`isReverseCarlesonMeasure_of_isRelativelyDense`,
   `isRelativelyDense_of_isReverseCarlesonMeasure`).
2. **(C) The strip remark** ("if we … alter it by erasing its mass on an arbitrary big strip it will
   remain a sampling measure"). True for every strip of finite width `2W`, in any direction
   (`isSamplingMeasure_restrict_compl_strip`). The justification offered ("(1) … is done by taking
   into account averages of `μ` over very big squares") goes through the sufficiency of (1), so it
   needs the corrected Theorem (N-01/N-02). With the grid form, `N` must also be taken large with
   respect to `W/r`: a block lying inside the strip loses all its heavy squares. The formal proof
   uses the sequence form instead. The points of the separated sequence `Γ` within distance
   `|W| + 1` of the strip's axis number `O(R)` in a disc of radius `R`, against `ν(D(z,R)) ≥ m π R²`,
   so removing them does not change the lower density; the remaining points have their unit discs
   off the strip. The new sampling constant depends on `W`.
3. **(C) "We can also pick an arbitrary big `N`"** (complements N-14). This means every multiple of
   `N` and every `N' ≥ N₁` for some `N₁`, not every `N' ≥ N`.
   * Multiples: a `kN`-block is the disjoint union of `k²` `N`-blocks, and `n` and `ν` add up
     (`heavyCount_mul`, `measure_bigSquare_mul`). So `inf n/ν` over `kN`-blocks is at least the
     infimum over `N`-blocks.
   * All large `N'`: an `N'`-block contains `⌊N'/N⌋²` disjoint `N`-blocks, and the rest has
     `ν`-mass `≤ 2 M N N' r²`, against `ν(S') ≥ m (N' r)²`.

   Counterexample to "every `N' ≥ N`":
   * Take `φ = |z|²` (`Δφ = 4`), the unit grid, and call `(j,k)` light iff `j` and `k` are both
     even (put mass `1` on the other squares, `δ = 1`).
   * Every `2×2` block contains exactly one light square: `n(S)/ν(S) = 3/16 = 0.1875 > 1/(2π)`.
   * The `3×3` blocks with an even corner contain four light squares:
     `n(S)/ν(S) = 5/36 ≈ 0.139 < 1/(2π) ≈ 0.159`.
   * So (1) holds for `N = 2` and fails for `N = 3`. It holds again for all large `N` (the limit
     ratio is `3/16`).
4. **(T) p. 562 and p. 566, references.**
   * The text says "by Janson and Peetre in the Fock space [JPR87]", while [JPR87] (p. 565: "S.
     Janson, J. Peetre and R. Rochberg") and the Corollary's header are Janson–Peetre–Rochberg.
   * The text of p. 562 says "Logvinenko and Sereda" and "the Logvinenko-Sereda theorem", while the
     reference is printed as "[VL74] Y. F. Sereda and V. N. Logvinenko" (p. 566), with the label
     built from neither surname's initial in the text's order.
   * The TeX source has the author field `Y.F.~Sereda V.N.~Logvinenko` (no "and"), which explains
     the label. I checked no external source for the original author order.

## 7. Requests

1. **Statement problem: `corollary_JPR` has an unused hypothesis.** `hE : MeasurableSet E` is not
   needed. Both directions are proved for arbitrary `E`
   (`isReverseCarlesonMeasure_of_isRelativelyDense`,
   `isRelativelyDense_of_isReverseCarlesonMeasure`). The pinned theorem is their conjunction, and
   `lake build` reports
   `warning: SamplingMeasures/Corollary.lean:247:72: Variable name `hE` is not explicitly
   referenced.` Per the task, the hypothesis was neither dropped nor given a fake use. Coordinator
   decision needed: either unpin `hE`, which is a generalisation (the Corollary for every
   `E ⊆ ℂ`, with `|·|` the outer measure; the proof is the same one-liner), or accept the warning.
   The paper's "measurable" is a harmless habit: `IsRelativelyDense` and `volume.restrict E` make
   sense for every `E`.
2. **Root file.** `SamplingMeasures/Main.lean` (and `Corollary`, `Strip`) should be imported in
   `SamplingMeasures.lean`. I did not touch the root file.
3. The duplicate lemmas `IsSamplingMeasure.isCarlesonMeasure` and
   `IsSamplingMeasure.isReverseCarlesonMeasure`, which I had written, were removed in favour of
   those of `Necessity.lean`, as instructed by the coordinator.

## 8. Implementation notes

* `IsBoundedLapWeight.ofReal_mul_le_measure_ball` (my helper): the first scaffold statement had
  no hypothesis on `R`, and it is false for `R < 0`, where `D(z,R) = ∅` but `m π R² > 0`. The
  hypothesis `0 ≤ R` was added. No pinned statement was affected.
* Strip count: done by counting squares in rotated coordinates (§3.3) instead of the area of
  strip ∩ disc, which would need `volume` to be invariant under `z ↦ ū z`.
* `lake build` lint notes: `positivity` uses local hypotheses (`hN0 : 0 < ⌈…⌉₊`) without
  "referencing" them, so the unused-variables linter (with `analyzeTactics`) flags those `have`s.
  They are used explicitly instead (`pow_pos (mul_pos hN0 hr) 2`). `show` that changes the goal is
  flagged by the style linter; `change` is used instead.
* Statement check: there is no `scaffold-reviewed` tag. `python3 scripts/check_statements.py
  99da575` (the stub state of the project) reports "OK: no statement changed". Against my own
  scaffold commit `99d61f0` it reports three changes, all to my helpers: the two removed
  duplicates (Requests 3) and the `0 ≤ R` above.
* `main` (M05/M06 proved, `d25d4a9`) was merged into this branch at the coordinator's request; the
  merge commit was amended only to add the attribution lines.
