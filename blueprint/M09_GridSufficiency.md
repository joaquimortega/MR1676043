# M09 — `GridSufficiency.lean`: the corrected Theorem, grid form

**Paper pages.** p. 561 (the Theorem, condition (1)); pp. 564–565 (the "if" argument of the paper,
which is wrong: N-01). The statement proved here is the "if" direction of the corrected Theorem in
its grid form (NOTEBOOK N-02): (1) for **every** translate of a grid of side `r` (plus
`μ(D(z,1)) ≤ C`) implies that `μ` is sampling. The argument is not in the paper: it is the
referee's Proposition R (`reviews/rv0_counterexample.md` §1.5), simplified so that no Lebesgue
density point is needed (the averaging is done over the whole set `A` of good vertices, which only
needs positive *outer* measure).

**Status.** Fully proved: no `sorry` in the four files of this module (§8). `#print axioms` of
the pinned theorems shows `sorryAx` only through the stubs `Profile.lean` (M05) and
`GridNecessity.lean` (M08) of this branch; with the proved `Profile.lean` of `main`,
`isSamplingMeasure_of_forall_densityCondition` depends only on `propext`, `Classical.choice`,
`Quot.sound`, and `sampling_measure_iff_grid` only on `GridNecessity` in addition.

**Files.**

* `SamplingMeasures/GridSufficiency.lean` — Step 1, Step 3 (density form), assembly, the two
  pinned theorems. Imports `GridNecessity`, `Profile`, `Sufficiency` and the three files below.
* `SamplingMeasures/GridSufficiency/Blocks.lean` — Steps 0 and 2 (imports `Grid` only).
* `SamplingMeasures/GridSufficiency/Counting.lean` — Step 3, counting form (imports `Grid` only;
  no `ν`).
* `SamplingMeasures/GridSufficiency/Discs.lean` — Step 4 (imports `Discretization` for
  `countMeasure_apply`; no `μ`).

The three auxiliary files do not import the stubbed modules `Profile`, `GridNecessity`, so
`#print axioms` of their lemmas shows whether they are sorry-free.

**Depends on.**

* M00 `Defs.lean`: `gridSquare`, `bigSquare`, `heavyCount`, `DensityCondition`,
  `IsBoundedLapWeight`, `IsSeparated`, `lowerDensity`, `criticalDensity`, `countMeasure`,
  `IsSamplingMeasure`.
* M03 `Carleson.lean`: `isCarlesonMeasure_iff`.
* M04 `Grid.lean`: `heavyCount_mul`, `measure_bigSquare_mul`, `bigSquare_eq`, `volume_bigSquare`,
  `volume_gridSquare`, `measurableSet_gridSquare`, `measurableSet_bigSquare`,
  `gridSquare_eq_biUnion_div`, `gridSquare_subset_ball_gridCenter`, `gridCover`,
  `mem_gridCover_of_mem`, `card_gridCover_le_ceil`, `mem_gridSquare_gridIndex`,
  `gridSquare_subset_ball_of_nonempty_inter_sub`, `pairwise_disjoint_gridSquare`,
  `bigSquare_div_eq_gridSquare`. `Discretization.lean`: `countMeasure_apply`.
* M05 `Profile.lean` (black box): `lightUnion`, `measure_lightUnion_inter_ball_le`,
  `exists_le_measure_ball_of_notMem_lightUnion`. `Sufficiency.lean`:
  `isSamplingMeasure_of_concentration`.
* M08 `GridNecessity.lean` (black box): `densityCondition_of_isSamplingMeasure`.

**Provides** (namespace `SM`).

* Pinned: `isSamplingMeasure_of_forall_densityCondition`, `sampling_measure_iff_grid`.
* `exists_concentration_of_forall_densityCondition`: (1) for every translate of the grid of side
  `r` ⟹ condition (b) of the sequence form (uniformly separated `Γ`, `D⁻(Γ) > 1/(2π)`, mass at
  all scales at the points of `Γ`). It does not need `μ(D(z,1)) ≤ C`.

## 0. Notation and overview

`crit = 1/(2π)` (real number), `criticalDensity = ofReal crit`. For a vertex `t ∈ ℂ` the grid of
side `r` with vertex `t` has squares `gridSquare r t j k`; an `N`-block is
`bigSquare r t N j k` and `n_t(N, δ; j, k) = heavyCount μ r t δ N j k`. `Q₀ = gridSquare r 0 0 0
= [0, r)²`. `m vol ≤ ν ≤ M vol` (`hφ.measure_ge`, `hφ.measure_le`, `0 < m ≤ M`).

Route (each step is a section below):

0. Common parameters. `goodSet ν μ r n` = vertices `t` for which (1) holds with `N = n!`,
   `δ = 1/n`, margin `1 + 1/n`. Every `t` lies in some `goodSet ν μ r n`, `n ≥ 1`; by countable
   subadditivity of the outer measure one of them meets `Q₀` in a set `A` of positive outer
   measure `a`. Fix `n`, `τ = 1/n ∈ (0, 1]`; `N = n!`; the threshold is `δ = τ`.
1. `ε > 0` such that every square of side `r` of mass `≥ δ` meets `P = (lightUnion μ ε)ᶜ`.
2. `σ > 0` with `2σ ≤ r` and `144 σ r / τ < a`; `Γ` a maximal `σ`-separated subset of `P`.
3. For every `K`-block `S = bigSquare r 0 K j k` (`K` a multiple of `N`), some `t ∈ A` has
   `(1 + τ/2) crit ν(S_t) ≤ #(Γ ∩ S⁺)`, `S_t = bigSquare r t K j k`,
   `S⁺ = bigSquare r 0 (K + 3) (j - 1) (k - 1)`.
4. Cells `gridSquare ((K + 3) r) 0 a b` and blocks: `D⁻(Γ) ≥ (1 + τ/2)(1 - τ/8) crit > crit`.

Then `Γ` is `σ`-separated, `Γ ⊆ P` gives the concentration property
(`exists_le_measure_ball_of_notMem_lightUnion`), and `isSamplingMeasure_of_concentration` gives
the pinned theorem.

**Differences with the task outline** (all harmless, recorded here):
* the line-neighbourhood bound is `12 σ r` (three strips of width `2σ` per coordinate, a crude
  but simple count), not `4 σ r`; consequently `θ = τ/12` needs `144 σ r / τ < a`;
* `S⁺` is `bigSquare r 0 (K + 3) (j - 1) (k - 1)` (one little square on the left/bottom, two on
  the right/top); the period of the cells is `P = K + 3` and the cells are the squares of the
  grid of side `P r` with vertex `0`;
* Step 4 is organised with one disc and the finite set of cells meeting `D(z, R - √2 P r)`,
  with one absorption (`ofReal_one_sub_mul_le`, with `2η`) instead of subtractions in `ℝ≥0∞`;
  the final constant is `(1 + τ/2)(1 - τ/8) > 1`.

## 1. Step 0 (`Blocks.lean`)

### 1.1 `heavyCount_anti`
`δ₁ ≤ δ₂ → heavyCount μ r z₀ δ₂ N j k ≤ heavyCount μ r z₀ δ₁ N j k`.
Proof: unfold `heavyCount`; `Finset.card_le_card` of `Finset.monotone_filter_right` (or
`Finset.filter_subset_filter`-type lemma): `ofReal δ₁ ≤ ofReal δ₂ ≤ μ s`
(`ENNReal.ofReal_le_ofReal`).
Needs `classical` / `open Classical` since `heavyCount` is defined under `open Classical in`.

### 1.2 `pos_of_densityCondition`
If `N = 0` then `heavyCount μ r z₀ δ 0 j k = 0` (`Finset.range 0 = ∅`), so every quotient is
`0 / x = 0` (`ENNReal.zero_div`), the infimum is `0` and `criticalDensity < 0` is false.

### 1.3 `exists_margin_of_densityCondition`
`h : crit < I` with `I = ⨅ j k, n(S_{jk}) / ν(S_{jk})`. `exists_between h` gives `x` with
`criticalDensity < x < I`; `x ≠ ⊤` (as `x < I ≤ ⊤`). `ENNReal.ofReal_lt_iff_lt_toReal` gives
`crit < x.toReal`. Put `τ = x.toReal / crit - 1 > 0`; then `crit (1 + τ) = x.toReal` and
`ofReal (crit (1 + τ)) = x` (`ENNReal.ofReal_toReal`). For `j, k`: `x ≤ I ≤ n(S) / ν(S)`
(`(iInf_le _ j).trans (iInf_le _ k)`; `iInf₂_le` times out). If `ν S = 0` the product is `0`.
Otherwise `ENNReal.le_div_iff_mul_le (Or.inl hν0) (Or.inr (ENNReal.natCast_ne_top _))` gives
`x * ν S ≤ n(S)`.

### 1.4 `blockDensity_mul`
`heavyCount_mul` and `measure_bigSquare_mul` write both sides of the `(q N)`-block as double sums
over `a, b < q` of the `N`-blocks `(j + a N, k + b N)`; `Nat.cast_sum`, `Finset.mul_sum` and
`Finset.sum_le_sum` twice.

### 1.5 `goodSet`, `exists_mem_goodSet`
`goodSet ν μ r n = {t | ∀ j k, ofReal (crit (1 + 1/n)) ν(bigSquare r t n! j k) ≤
heavyCount μ r t (1/n) n! j k}`.
Given (1) at `t` with `N`, `δ > 0`: `N ≥ 1` (1.2), margin `τ` (1.3). Choose
`n = max N (⌈1/δ⌉₊ + ⌈1/τ⌉₊ + 1)` (any `n ≥ max(N, 1/δ, 1/τ, 1)`). Then `N ∣ n!`
(`Nat.dvd_factorial`), write `n! = q N` (`Nat.div_mul_cancel`). For a block:
`ofReal (crit (1 + 1/n)) ν(S) ≤ ofReal (crit (1 + τ)) ν(S)` (`1/n ≤ τ`; `gcongr`)
`≤ heavyCount … δ (q N)` (1.4 with `c = ofReal (crit (1+τ))`) `≤ heavyCount … (1/n) (q N)` (1.1,
`1/n ≤ δ`).

### 1.6 `exists_volume_goodSet_pos`
`Q₀ ⊆ ⋃ n : ℕ, goodSet ν μ r (n + 1) ∩ Q₀` (1.5: `n ≥ 1`, write `n = (n - 1) + 1`).
`volume Q₀ = ofReal (r²) > 0` (`volume_gridSquare`). `measure_iUnion_le` (valid for arbitrary
sets: outer measure) gives `0 < ∑' n, volume (goodSet (n+1) ∩ Q₀)`; if all terms were `0` the sum
would be `0` (`ENNReal.tsum_eq_zero`). So some `n + 1` works.

## 2. Step 2: `exists_maximal_separated` (`Blocks.lean`)
`zorn_subset` on `S = {G | G ⊆ P ∧ ∀ a ∈ G, ∀ b ∈ G, a ≠ b → σ ≤ dist a b}`; a chain `c ⊆ S` has
the upper bound `⋃₀ c` (two points of the union lie in a common member of the chain:
`IsChain.total`; for the empty chain the union is `∅ ∈ S`). Let `Γ` be maximal. If `p ∈ P` had
`σ ≤ dist p γ` for all `γ ∈ Γ`, then `insert p Γ ∈ S` (use `dist_comm`), so by maximality
`insert p Γ ⊆ Γ`, `p ∈ Γ` and `σ ≤ dist p p = 0`, contradicting `σ > 0`.

## 3. Step 1: `exists_inter_compl_lightUnion_nonempty` (`GridSufficiency.lean`)
Let `n = ⌈r⌉₊ ≥ 1` (`r > 0`), so `r / n ≤ 1`. Put `ε = δ / (36 n²) > 0`. A square
`s = gridSquare r z₀ j k` is the union of the `n²` squares `s_{ab} = gridSquare (r/n) z₀ (n j + a)
(n k + b)` (`gridSquare_eq_biUnion_div`), each contained in `ball (gridCenter …) 1`
(`gridSquare_subset_ball_gridCenter`, `r / n ≤ 1`). Hence (`measure_biUnion_finset_le` twice,
`measure_lightUnion_inter_ball_le`)
`μ (s ∩ L) ≤ ∑_{a,b<n} μ (L ∩ ball c_{ab} 1) ≤ n² · ofReal (18 ε) = ofReal (δ / 2)`.
If `s ∩ Lᶜ = ∅` then `s ⊆ L` and `ofReal δ ≤ μ s = μ (s ∩ L) ≤ ofReal (δ/2) < ofReal δ`
(`ENNReal.ofReal_lt_ofReal_iff`, `δ > 0`), contradiction. (No measurability is needed.)

## 4. Step 3 (`Counting.lean` and `exists_translate_density_le`)

### 4.1 `lineNbhd`, `measurableSet_lineNbhd`
`lineNbhd r σ γ = {t | ⌊((γ - t).re - σ)/r⌋ ≠ ⌊((γ - t).re + σ)/r⌋ ∨ (same with im)}`. These are
exactly the two conditions that make `gridCover r t γ σ` (a product of two `Finset.Icc` with these
endpoints) have more than one element. Measurable: `Int.measurable_floor.comp` /
`Measurable.floor` of measurable real functions of `t`; `{t | f t ≠ g t}` for measurable
`f g : ℂ → ℤ` is `(measurableSet_eq_fun hf hg).compl`; `MeasurableSet.union`.

### 4.2 `card_gridCover_le_one`, `card_gridCover_le_four`
If `t ∉ lineNbhd`, the two `Icc` are `Icc x x` (singletons), card `1 · 1`. If `2σ ≤ r`:
`card_gridCover_le_ceil` gives `≤ (⌈2σ/r⌉₊ + 1)²` and `⌈2σ/r⌉₊ ≤ 1` (`Nat.ceil_le`,
`div_le_one hr`), so `≤ 4`.

### 4.3 `volume_re_im_mem`, `volume_floor_ne_le`, `volume_lineNbhd_inter_le`
* `volume {z | z.re ∈ s ∧ z.im ∈ u} = volume s * volume u`: as `volume_rect` in `Grid.lean`, the
  set is `Complex.measurableEquivRealProd ⁻¹' (s ×ˢ u)` (`ext z; simp`);
  `Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv` (no measurability needed),
  `Measure.volume_eq_prod`, `Measure.prod_prod`.
* 1D bound: put `x' = x` and `u ∈ [0, r)`. If `⌊(x - u - σ)/r⌋ ≠ ⌊(x - u + σ)/r⌋` then with
  `m = ⌊(x - u + σ)/r⌋`: `m r ≤ x - u + σ` and `m > ⌊(x - u - σ)/r⌋` (floor monotone, `≠`), hence
  `m r > x - u - σ`. So `u ∈ Ioc (x - m r - σ) (x - m r + σ)`. Moreover
  `m ∈ Icc (⌊x/r⌋ - 1) (⌊x/r⌋ + 1)`: `m r ≤ x + σ ≤ x + r` gives `m - 1 ≤ x/r`, so
  `m - 1 ≤ ⌊x/r⌋`; `m r > x - u - σ > x - 2r` gives `⌊x/r⌋ ≤ x/r < m + 2`, so `⌊x/r⌋ ≤ m + 1`.
  The set is contained in `⋃_{m ∈ Icc (⌊x/r⌋-1) (⌊x/r⌋+1)} Ioc (x - m r - σ) (x - m r + σ)`, of
  measure `≤ 3 · 2σ` (`measure_biUnion_finset_le`, `Real.volume_Ioc`, `Int.card_Icc`).
* 2D: `lineNbhd ∩ Q₀ ⊆ {z | z.re ∈ E₁ ∧ z.im ∈ Ico 0 r} ∪ {z | z.re ∈ Ico 0 r ∧ z.im ∈ E₂}` with
  `E₁ = {u ∈ Ico 0 r | ⌊(γ.re - u - σ)/r⌋ ≠ ⌊(γ.re - u + σ)/r⌋}` (note `(γ - t).re = γ.re - t.re`),
  `E₂` likewise. Volume `≤ 6σ · r + r · 6σ = 12 σ r` (`measure_union_le`, `Real.volume_Ico`).

### 4.4 `heavyCount_le_card_add` (fibre count)
Let `H = (range K ×ˢ range K).filter (heavy)`, so `heavyCount = H.card`. For `ab ∈ H` choose (by
`hF`) `g ab ∈ F` and `p ab ∈ gridSquare r t (j + a) (k + b)` with `dist (p ab) (g ab) ≤ σ`; for
`ab ∉ H` let `g ab` be arbitrary (use `if h : ab ∈ H then choose … else γ₀`, or `Classical.choose`
on an `∀ ab ∈ H, ∃ …` statement via `choose`). `Finset.card_eq_sum_card_fiberwise` (maps `H` into
`F`) gives `H.card = ∑_{γ ∈ F} #{ab ∈ H | g ab = γ}`. For fixed `γ` the map
`ab ↦ (j + a, k + b)` is injective and sends the fibre into `gridCover r t γ σ`
(`mem_gridCover_of_mem`), so `#fibre ≤ #gridCover ≤ if t ∈ lineNbhd r σ γ then 4 else 1`
(`Finset.card_le_card_of_injOn`, 4.2). Then
`∑_{γ ∈ F} (if t ∈ lineNbhd then 4 else 1) = F.card + 3 #(F.filter (t ∈ lineNbhd ·))`
(`Finset.sum_ite`, `Finset.card_filter`, or write `4 = 1 + 3` and `Finset.sum_add_distrib`,
`Finset.sum_boole`).

### 4.5 `exists_mem_card_filter_lineNbhd_le` (Markov over the translates)
If `F = ∅` take any `t ∈ A` (`A` nonempty because `volume A > 0`); both sides are `0`. Otherwise
`#F > 0`. Let `g t = ∑_{γ ∈ F} (lineNbhd r σ γ).indicator 1 t : ℝ≥0∞`; `g t` is the cast of the
filter card (`Finset.card_filter`, `Nat.cast_sum`, `Set.indicator_apply`). With
`ν₀ = volume.restrict Q₀`: `∫⁻ g ∂ν₀ = ∑_{γ ∈ F} volume (lineNbhd γ ∩ Q₀) ≤ #F · ofReal (12σr)`
(`lintegral_finsetSum` with measurability from 4.1, `lintegral_indicator_one`,
`Measure.restrict_apply`, 4.3). Markov (`mul_meas_ge_le_lintegral₀`, `g` measurable) with
`c = ofReal (θ #F) > 0`: `c · ν₀ {c ≤ g} ≤ #F · ofReal (12σr)`, i.e.
`volume ({c ≤ g} ∩ Q₀) ≤ ofReal (12σr/θ)` (`Measure.restrict_apply` with the measurable set
`{c ≤ g}`; `#F · ofReal (12σr) = c · ofReal (12σr/θ)` and `ENNReal.mul_le_mul_iff_right`). By
contradiction: if every `t ∈ A` had
`θ #F < #filter`, then `A ⊆ {c ≤ g} ∩ Q₀`, and `volume A ≤ ofReal (12σr/θ) < volume A`
(monotonicity of the outer measure; `A` need not be measurable).

### 4.6 `mem_bigSquare_of_dist_lt`
`p ∈ bigSquare r t K j k` gives (`bigSquare_eq`) `r j ≤ p.re - t.re < r (j + K)`, and
`t ∈ Q₀` gives `0 ≤ t.re < r`, so `r j ≤ p.re < r (j + K + 1)`. `|γ.re - p.re| ≤ dist γ p < σ ≤ r`
(`Complex.abs_re_le_norm`). Hence `r (j - 1) ≤ γ.re < r (j - 1 + (K + 3))`; same for `im`;
conclude with `bigSquare_eq` (vertex `0`), `push_cast`, `linarith`.

### 4.7 `exists_translate_heavyCount_le`
If `Γ ∩ S⁺` is infinite its `encard` is `⊤` and `ofReal (1 + 3θ) * ⊤ = ⊤` (`ENNReal.mul_top`,
`1 + 3θ > 0`); take any `t ∈ A`. Otherwise let `F = hfin.toFinset`. By 4.5 pick `t ∈ A` with
`#filter ≤ θ #F`. Hypothesis of 4.4: for a heavy square `s` of the block, `hP` gives `p ∈ s ∩ P`,
`hΓ` gives `γ ∈ Γ` with `dist p γ < σ`, and `γ ∈ S⁺` by 4.6 (`s ⊆ S_t`:
`gridSquare_subset_bigSquare`), so `γ ∈ F`. Then
`heavyCount ≤ #F + 3 #filter ≤ (1 + 3θ) #F` (real arithmetic after `Nat.cast`), and
`#F = encard (Γ ∩ S⁺)` (`Set.Finite.encard_eq_coe_toFinset_card`); convert to `ℝ≥0∞`
(`ENNReal.ofReal_natCast`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_le_ofReal`).

### 4.8 `exists_translate_density_le` (`GridSufficiency.lean`)
Apply 4.7 with `θ = τ/12` (`12σr/θ = 144σr/τ`) to get `t ∈ A ⊆ Q₀` with
`n_t(S_t) ≤ ofReal (1 + τ/4) #(Γ ∩ S⁺)`. With `hAK`:
`ofReal (crit (1 + τ/2)) ν(S_t) · ofReal (1 + τ/4) ≤ ofReal (crit (1 + τ)) ν(S_t) ≤ n_t(S_t)
≤ ofReal (1 + τ/4) #(Γ ∩ S⁺)`, because `(1 + τ/2)(1 + τ/4) ≤ 1 + τ` for `0 ≤ τ ≤ 2`
(`nlinarith`); cancel `ofReal (1 + τ/4) ∉ {0, ⊤}` (`ENNReal.mul_le_mul_right`).

## 5. Step 4 (`Discs.lean`)

Notation: `P = K + 3` (as a real `(K : ℝ) + 3`), `s = P r` (side of the cells),
`cell a b = gridSquare s 0 a b`, `T_ab = bigSquare r t_ab K (P a + 1) (P b + 1)`, `d = √2 s`.

### 5.1 `ofReal_one_sub_mul_le`
Hypothesis `0 ≤ η` (needed: for `η < 0`, `ofReal η = 0` but `ofReal (1 - η) > 1`). If `η ≥ 1`
the left side is `0`. Otherwise `ofReal (1 - η) * x + ofReal η * x = x`
(`← add_mul`, `ENNReal.ofReal_add`, `1 - η + η = 1`) `≤ y + ofReal η * x`; cancel the finite
`ofReal η * x` (`ENNReal.le_of_add_le_add_right`, `ENNReal.mul_ne_top`).

### 5.2 `bigSquare_mul_eq_gridSquare`
`bigSquare_div_eq_gridSquare hn (n * r)` and `n * r / n = r` (`mul_div_cancel_left₀`).

### 5.3 `bigSquare_subset_cell`
`bigSquare_eq`: `z ∈ T` means `r (P a + 1) ≤ (z - t).re < r (P a + 1 + K)`; with
`0 ≤ t.re < r`: `r P a ≤ z.re < r (P a + K + 2) ≤ P r (a + 1)`. Same for `im`. `push_cast`,
`nlinarith`/`linarith` after expanding (`r * ((K + 3) * a)` terms: give `linarith` the products
explicitly, e.g. `have : r * (((K:ℝ) + 3) * a) = ((K:ℝ) + 3) * r * a := by ring`).

### 5.4 `measure_cell_le`
`ν cell ≤ ν (cell ∩ T) + ν (cell \ T) = ν T + ν (cell \ T)` (`measure_le_inter_add_sdiff`,
`inter_eq_right`). `ν (cell \ T) ≤
ofReal M * volume (cell \ T)` (`hφ.measure_le`, measurable). `volume (cell \ T) = volume cell -
volume T` (`measure_diff` with `T ⊆ cell` (5.3), `T` measurable, finite) `= ofReal ((P r)²) -
ofReal ((K r)²) = ofReal ((P² - K²) r²)` (`measure_sdiff` — the new name of `measure_diff` —
and `ENNReal.ofReal_sub`), and `P² - K² = 3 (2K + 3) ≤ 6P`.
So `ν (cell \ T) ≤ ofReal (6 M P r²) = ofReal (6M/(mP)) · ofReal (m P² r²) ≤ ofReal (6M/(mP)) ·
ν cell` (`hφ.measure_ge`, `volume_gridSquare`). Real identity:
`6 M P r² = 6M/(mP) · (m (P r)²)` (`field_simp`).

### 5.5 `measure_ball_le_add`
If `R = 0` then `d = 0` and it is trivial (`ball z 0 = ∅` or `R - d = R`). Let `R > 0`.
`ν (ball R) ≤ ν (ball (R-d)) + ν (ball R \ ball (R-d))`; `ν (ball R \ ball (R-d)) ≤ ofReal M ·
volume (…)`; `volume (ball R \ ball (R - d)) = π R² - π (R - d)²` (`measure_sdiff`,
`Complex.volume_ball`: `volume (ball a r) = ofReal r ^ 2 * NNReal.pi`, `R - d ≥ 0`)
`≤ 2 π R d`; and `ofReal (2 M π R d) = ofReal (2Md/(mR)) · ofReal (m π R²) ≤ ofReal (2Md/(mR)) ·
ν (ball R)` (`hφ.measure_ge`). It is convenient to bound `volume (ball R \ ball (R - d))` via
`ENNReal.ofReal` of reals: `volume (ball z ρ) = ofReal (π ρ²)` for `ρ ≥ 0`.

### 5.6 `discCells`, `gridSquare_subset_ball_of_mem_discCells`, `ball_subset_biUnion_discCells`
`discCells s z R = (gridCover s 0 z R).filter (cell meets ball z (R - √2 s))`.
First: `gridSquare_subset_ball_of_nonempty_inter_sub` (from the filter condition). Second: for
`w ∈ ball z (R - √2 s)`, `ab = gridIndex s 0 w`, `w ∈ cell ab` (`mem_gridSquare_gridIndex`),
`ab ∈ gridCover s 0 z R` (`mem_gridCover_of_mem` with `dist w z ≤ R`, since `√2 s ≥ 0`), and the
filter condition holds with the point `w`.

### 5.7 `sum_encard_discCells_le`
`(Γ ∩ A).encard = countMeasure Γ A` for measurable `A` (`countMeasure_apply`). The cells are
pairwise disjoint (`pairwise_disjoint_gridSquare`, `Pairwise.set_pairwise`) and measurable, so
`∑_{ab ∈ discCells} countMeasure Γ (cell ab) = countMeasure Γ (⋃ cell ab)`
(`measure_biUnion_finset`) `≤ countMeasure Γ (ball z R)` (`measure_mono`, 5.6).

### 5.8 `le_encard_inter_ball`
`choose t ht hT` from `h (P a + 1) (P b + 1)` (as a function of `ab : ℤ × ℤ`). The enlarged
block is the cell: `bigSquare r 0 (K + 3) (P a + 1 - 1) (P b + 1 - 1) = cell a b` (5.2 with
`n = K + 3`, `add_sub_cancel_right`, `push_cast`). Let `J = discCells s z R`. Then
1. `ν (ball R) ≤ ν (ball (R - d)) + ofReal η ν (ball R)` (5.5, `2Md/(mR) ≤ η`, `gcongr`);
2. `ν (ball (R - d)) ≤ ∑_J ν (cell)` (5.6, `measure_biUnion_finset_le`);
3. `∑_J ν (cell) ≤ ∑_J ν (T_ab) + ofReal η ∑_J ν (cell)` (5.4, `hη`, `Finset.sum_le_sum`,
   `Finset.mul_sum`, `Finset.sum_add_distrib`);
4. `∑_J ν (cell) = ν (⋃_J cell) ≤ ν (ball R)` (`measure_biUnion_finset`, 5.6).
Hence `ν (ball R) ≤ ∑_J ν (T_ab) + ofReal (2η) ν (ball R)` (`ENNReal.ofReal_add`, `η ≥ 0`
because `6M/(mP) > 0`), and `ν (ball R) < ⊤` (`hφ.measure_le`, `Complex.volume_ball`). By 5.1:
`ofReal (1 - 2η) ν (ball R) ≤ ∑_J ν (T_ab)`. Multiply by `ofReal c`:
`ofReal c ofReal (1-2η) ν (ball R) ≤ ∑_J ofReal c ν (T_ab) ≤ ∑_J #(Γ ∩ cell) ≤ #(Γ ∩ ball R)`
(`Finset.mul_sum`, `hT`, 5.7).

### 5.9 `le_lowerDensity_of_blocks`
`η > 0` (from `hη`, `m, M > 0`). `R₀ = max d (2 M d / (m η))`. For `R ≥ R₀`: `R > 0` (if `d > 0`;
`d = √2 (K + 3) r > 0`), `2 M d / (m R) ≤ η` (`div_le_iff₀`). For every `z`,
`c' := ofReal c ofReal (1 - 2η) ≤ #(Γ ∩ ball z R) / ν (ball z R)` by
`ENNReal.le_div_iff_mul_le (Or.inl hν0) (Or.inl hνtop)` (`ν (ball z R) ≥ m π R² > 0`, finite)
and 5.8. `le_iInf`, then `Filter.le_liminf_of_le` (the cobounded side condition is automatic in
the complete lattice `ℝ≥0∞`) with `Filter.eventually_atTop.2 ⟨R₀, …⟩`.

## 6. Assembly (`GridSufficiency.lean`)

### 6.1 `criticalDensity_lt_mul`
`ENNReal.ofReal_mul` (crit (1+τ/2) ≥ 0) and `ENNReal.ofReal_lt_ofReal_iff`: need
`crit < crit (1 + τ/2)(1 - τ/8)`, i.e. `1 < (1 + τ/2)(1 - τ/8) = 1 + 3τ/8 - τ²/16`, true for
`0 < τ ≤ 1` (`nlinarith`; `crit > 0` by `Real.pi_pos`).

### 6.2 `exists_sigma`
`ENNReal.lt_iff_exists_real_btwn` (with `0 < a`) gives `x ≥ 0` with `0 < ofReal x < a`, so
`x > 0`. `σ = min (r/2) (x τ / (144 r))`; then `144 σ r / τ ≤ x`.

### 6.3 `exists_blockSize`
`exists_nat_ge (96 M / (m τ))` gives `q`; `q N + 3 ≥ q ≥ 96M/(mτ)` and
`6M/(m (qN+3)) ≤ 6M/(m · 96M/(mτ))`… simpler: `6 M ≤ (τ/16) m (q N + 3)` because
`m (q N + 3) ≥ m q ≥ 96 M / τ` (`div_le_iff₀`). (If `M ≤ 0` it is trivial; with `hφ`, `M > 0`.)

### 6.4 `exists_concentration_of_forall_densityCondition`
Proved in the scaffold from the helpers (see the Lean file): Step 0 (`exists_volume_goodSet_pos`),
Step 1, `exists_sigma`, Step 2, `exists_blockSize`, `blockDensity_mul` (from `goodSet`
membership), `exists_translate_density_le`, `le_lowerDensity_of_blocks` with
`η = τ/16`, `c = crit (1 + τ/2)`, `criticalDensity_lt_mul`; separation `⟨σ, hσ, hsep⟩`;
concentration from `exists_le_measure_ball_of_notMem_lightUnion` and `Γ ⊆ P`.

### 6.5 Pinned theorems
`isSamplingMeasure_of_forall_densityCondition`: 6.4 + `isSamplingMeasure_of_concentration`
(`hC` is used there, for the upper inequality). `sampling_measure_iff_grid`: "⟹" by
`isCarlesonMeasure_iff` (upper inequality of the sampling measure) and
`densityCondition_of_isSamplingMeasure` with `r = r₀`; "⟸" is the first theorem.

## 7. Checks of the mathematics

* The task outline is correct. Points made precise: (a) `N ≥ 1` is forced by (1) because
  `0/0 = 0` in `ℝ≥0∞` (an `N = 0` "block" gives infimum `0`); (b) the margin `τ` exists because
  `ℝ≥0∞` is densely ordered and the infimum may be `∞`; (c) in Step 3 the bad case where
  `Γ ∩ S⁺` is infinite is trivial (it does not happen, `Γ` being separated, but proving finiteness
  is unnecessary); (d) the empty case `F = ∅` must be treated before Markov.
* The arithmetic: `(1 + τ)/(1 + τ/4) ≥ 1 + τ/2` and `(1 + τ/2)(1 - τ/8) > 1` need only
  `0 < τ ≤ 2`.
* The `12 σ r` bound (instead of `4 σ r`) only changes the choice of `σ`.
* No error found in the outline. Its Step 4 margins (`P = k'N + 4`, `1 - (k'N/P)² ≤ 8/P`,
  `(1 + τ/2)(1 - τ/16)² ≥ 1 + τ/4`) are also correct; the formalization uses `P = K + 3` and one
  absorption with `2η`, `η = τ/16`.
* The implication (ii′) ⟹ (b) (`exists_concentration_of_forall_densityCondition`) does not use
  `μ(D(z,1)) ≤ C`; that hypothesis enters only through `isSamplingMeasure_of_concentration`
  (upper inequality), so `hC` of the pinned theorem is needed and used.
* The argument only uses (1) for the translates `t ∈ [0, r)²`, and it would work verbatim for
  (1) on any set of translates of positive outer measure (as in the referee's Proposition R);
  the pinned statement quantifies over all `z₀`.

## 8. Status

Every declaration of §12 is proved (no `sorry`, no `set_option`, no linter warning). Build of
`lake build SamplingMeasures.GridSufficiency`: only the `declaration uses 'sorry'` warnings of the
stubs `Profile.lean` and `GridNecessity.lean`. `python3 scripts/check_statements.py 99da575`
(the commit before this module; there is no `scaffold-reviewed` tag on this branch): no statement
changed.

`#print axioms` (this branch, stubbed `Profile`/`GridNecessity`):
* `exists_translate_heavyCount_le`, `le_lowerDensity_of_blocks`, `exists_volume_goodSet_pos`,
  `exists_maximal_separated`, `exists_translate_density_le`: `propext`, `Classical.choice`,
  `Quot.sound` (they do not depend on the stubs);
* `exists_inter_compl_lightUnion_nonempty`, `exists_concentration_of_forall_densityCondition`,
  `isSamplingMeasure_of_forall_densityCondition`, `sampling_measure_iff_grid`: also `sorryAx`,
  through `measure_lightUnion_inter_ball_le` / `exists_le_measure_ball_of_notMem_lightUnion`
  (stub `Profile.lean`) and, for the last one, `densityCondition_of_isSamplingMeasure` (stub
  `GridNecessity.lean`). Checked by temporarily using `main`'s proved `Profile.lean` (not
  committed): then only `sampling_measure_iff_grid` has `sorryAx` (through `GridNecessity`).

## 9. NOTEBOOK candidates

* (N-02 supplement, p. 561 / pp. 564–565) The proof of the corrected grid form ("for every grid
  of side `r`") does not need a Lebesgue density point (as in `reviews/rv0_counterexample.md`
  §1.5): with common parameters `N = n!`, `δ = τ = 1/n` for a set `A ⊆ [0, r)²` of vertices of
  positive *outer* measure, a maximal `σ`-separated subset `Γ` of the points where `μ` has mass
  at all scales, and the bound `n_t(S_t) ≤ #(Γ ∩ S⁺) + 3 #{γ ∈ Γ ∩ S⁺ : a line of the grid at
  `t` passes within `σ` of `γ`}`, Markov's inequality over `t ∈ [0, r)²` (each `γ` is near a line
  for `t` in a set of measure `≤ 12 σ r`) gives a good `t ∈ A` once `144 σ r / τ < |A|`; `A` need
  not be measurable.
* (N-02 supplement) The "if" direction of the grid form holds under the weaker hypothesis "(1)
  holds for the grids with vertex in a set of positive outer measure", and (ii′) ⟹ (b) needs no
  bound on `μ(D(z,1))`.

## 10. Requests

None.

## 11. Implementation notes

* `ofReal_one_sub_mul_le` has the extra hypothesis `0 ≤ η` (5.1).
* The three choices of parameters of the assembly (`criticalDensity_lt_mul`, `exists_sigma`,
  `exists_blockSize`) are `private` (used only in `GridSufficiency.lean`).
* Lean notes for this Mathlib: `iInf₂_le j k` on `⨅ (j : ℤ) (k : ℤ), …` times out at `whnf`;
  use `(iInf_le _ j).trans (iInf_le _ k)`. `measure_diff` is deprecated (`measure_sdiff`);
  `lintegral_finset_sum` is `lintegral_finsetSum`; `zero_le` takes no explicit argument;
  `push_neg` is deprecated (`push Not`); `if_pos`/`if_neg` are deprecated (use `split_ifs`).
  `rw [Finset.mem_filter]` on a `Finset.filter` defined under `open Classical in` needs
  `classical` in the proof.
* The unused-variables linter flags a `have` that `linarith`/`nlinarith` use only implicitly;
  pass such facts in the hint list (`linarith [h0]`) or drop them.

## 12. Lean statements

Verbatim (docstrings included; `variable {ν μ : Measure ℂ} {r : ℝ} {z₀ : ℂ}` in `Blocks.lean`).

### `SamplingMeasures/GridSufficiency/Blocks.lean`

```lean
/-- Lowering the threshold can only increase the number of heavy squares. -/
theorem heavyCount_anti {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) (N : ℕ) (j k : ℤ) :
    heavyCount μ r z₀ δ₂ N j k ≤ heavyCount μ r z₀ δ₁ N j k

/-- The density condition (1) forces `N ≥ 1`: for `N = 0` the quotient is `0 / 0 = 0`. -/
theorem pos_of_densityCondition {N : ℕ} {δ : ℝ} (h : DensityCondition ν μ r z₀ N δ) : 0 < N

/-- The density condition (1) holds with a real margin: there is `τ > 0` with
`(1 + τ) / (2π) · ν(S) ≤ n(S)` for every big square `S`. -/
theorem exists_margin_of_densityCondition {N : ℕ} {δ : ℝ} (h : DensityCondition ν μ r z₀ N δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ j k : ℤ,
      ENNReal.ofReal (1 / (2 * Real.pi) * (1 + τ)) * ν (bigSquare r z₀ N j k) ≤
        heavyCount μ r z₀ δ N j k

/-- The inequality `c ν(S) ≤ n(S)` for all the `N`-blocks implies it for all the `(q N)`-blocks
(additivity of `ν` and of `heavyCount` over blocks). -/
theorem blockDensity_mul {N : ℕ} {δ : ℝ} {c : ℝ≥0∞}
    (h : ∀ j k : ℤ, c * ν (bigSquare r z₀ N j k) ≤ heavyCount μ r z₀ δ N j k) (q : ℕ) (j k : ℤ) :
    c * ν (bigSquare r z₀ (q * N) j k) ≤ heavyCount μ r z₀ δ (q * N) j k

/-- The vertices `t` of the grids of side `r` for which the density condition (1) holds with
the common parameters `N = n!`, `δ = 1/n` and margin `1 + 1/n`:
`(1 + 1/n) / (2π) · ν(S) ≤ n_{1/n}(S)` for every `(n!)`-block `S` of the grid with vertex `t`. -/
def goodSet (ν μ : Measure ℂ) (r : ℝ) (n : ℕ) : Set ℂ :=
  {t | ∀ j k : ℤ,
    ENNReal.ofReal (1 / (2 * Real.pi) * (1 + 1 / (n : ℝ))) * ν (bigSquare r t n.factorial j k) ≤
      heavyCount μ r t (1 / (n : ℝ)) n.factorial j k}

/-- If (1) holds for the grid with vertex `t` (some `N`, `δ > 0`), then `t ∈ goodSet ν μ r n` for
some `n ≥ 1`. -/
theorem exists_mem_goodSet {t : ℂ} {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : DensityCondition ν μ r t N δ) : ∃ n : ℕ, 1 ≤ n ∧ t ∈ goodSet ν μ r n

/-- If (1) holds for every translate of the grid of side `r`, one of the sets `goodSet ν μ r n`,
`n ≥ 1`, meets the square `[0, r)²` in a set of positive outer measure. -/
theorem exists_volume_goodSet_pos (hr : 0 < r)
    (h : ∀ t : ℂ, ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ DensityCondition ν μ r t N δ) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 < volume (goodSet ν μ r n ∩ gridSquare r 0 0 0)

/-- Every set `P` has a maximal `σ`-separated subset `Γ`: the points of `Γ` are at mutual
distance `≥ σ` and every point of `P` is at distance `< σ` from `Γ`. -/
theorem exists_maximal_separated (P : Set ℂ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ Γ ⊆ P, (∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → σ ≤ dist a b) ∧ ∀ p ∈ P, ∃ γ ∈ Γ, dist p γ < σ

```

### `SamplingMeasures/GridSufficiency/Counting.lean`

```lean
/-- The set of the vertices `t` such that a line of the grid of side `r` with vertex `t` passes
within `σ` of `γ` (more precisely: such that the interval `[x - σ, x + σ]` crosses a vertical
line, `x = Re (γ - t)`, or the same for the imaginary part).  Outside this set the squares of the
grid with vertex `t` that meet `closedBall γ σ` reduce to one (`card_gridCover_le_one`). -/
def lineNbhd (r σ : ℝ) (γ : ℂ) : Set ℂ :=
  {t | ⌊((γ - t).re - σ) / r⌋ ≠ ⌊((γ - t).re + σ) / r⌋ ∨
    ⌊((γ - t).im - σ) / r⌋ ≠ ⌊((γ - t).im + σ) / r⌋}

/-- `lineNbhd r σ γ` is measurable (floors of measurable functions). -/
theorem measurableSet_lineNbhd (r σ : ℝ) (γ : ℂ) : MeasurableSet (lineNbhd r σ γ)

/-- Outside `lineNbhd r σ γ`, at most one square of the grid with vertex `t` meets
`closedBall γ σ`. -/
theorem card_gridCover_le_one {r σ : ℝ} {t γ : ℂ} (h : t ∉ lineNbhd r σ γ) :
    (gridCover r t γ σ).card ≤ 1

/-- If `2σ ≤ r`, at most four squares of a grid of side `r` meet a closed disc of radius `σ`. -/
theorem card_gridCover_le_four {r σ : ℝ} (hr : 0 < r) (hσ : 2 * σ ≤ r) (t γ : ℂ) :
    (gridCover r t γ σ).card ≤ 4

/-- The area of a "rectangle" `{z | Re z ∈ s, Im z ∈ u}`. -/
theorem volume_re_im_mem (s u : Set ℝ) :
    volume {z : ℂ | z.re ∈ s ∧ z.im ∈ u} = volume s * volume u

/-- For a fixed point `x`, the `t ∈ [0, r)` such that `[x - t - σ, x - t + σ]` crosses a point of
`r ℤ` form a set of length `≤ 6 σ` (three intervals of length `2σ`). -/
theorem volume_floor_ne_le {r σ : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hσr : σ ≤ r) (x : ℝ) :
    volume {u : ℝ | u ∈ Ico 0 r ∧ ⌊(x - u - σ) / r⌋ ≠ ⌊(x - u + σ) / r⌋} ≤
      ENNReal.ofReal (6 * σ)

/-- The vertices `t ∈ [0, r)²` for which a line of the grid passes within `σ` of `γ` form a set
of measure `≤ 12 σ r`. -/
theorem volume_lineNbhd_inter_le {r σ : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hσr : σ ≤ r) (γ : ℂ) :
    volume (lineNbhd r σ γ ∩ gridSquare r 0 0 0) ≤ ENNReal.ofReal (12 * σ * r)

open Classical in
/-- **Counting the heavy squares of a block.** If every heavy square of the block
`S_t = bigSquare r t K j k` contains a point within `σ` of the finite set `F`, then
`n_t(S_t) ≤ #F + 3 #{γ ∈ F | t ∈ lineNbhd r σ γ}`. -/
theorem heavyCount_le_card_add {μ : Measure ℂ} {r σ δ : ℝ} (hr : 0 < r) (hσ : 2 * σ ≤ r)
    {t : ℂ} {K : ℕ} {j k : ℤ} (F : Finset ℂ)
    (hF : ∀ a < K, ∀ b < K, ENNReal.ofReal δ ≤ μ (gridSquare r t (j + a) (k + b)) →
      ∃ γ ∈ F, ∃ p ∈ gridSquare r t (j + a) (k + b), dist p γ ≤ σ) :
    heavyCount μ r t δ K j k ≤ F.card + 3 * (F.filter fun γ ↦ t ∈ lineNbhd r σ γ).card

open Classical in
/-- **Averaging over the translates (Markov).** If `A ⊆ [0, r)²` has outer measure
`> 12 σ r / θ`, then for every finite `F` some `t ∈ A` has
`#{γ ∈ F | t ∈ lineNbhd r σ γ} ≤ θ #F`. -/
theorem exists_mem_card_filter_lineNbhd_le {r σ θ : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hσr : σ ≤ r)
    (hθ : 0 < θ) {A : Set ℂ} (hA : A ⊆ gridSquare r 0 0 0)
    (hvol : ENNReal.ofReal (12 * σ * r / θ) < volume A) (F : Finset ℂ) :
    ∃ t ∈ A, ((F.filter fun γ ↦ t ∈ lineNbhd r σ γ).card : ℝ) ≤ θ * F.card

/-- A point within `σ < r` of a block `bigSquare r t K j k` with `t ∈ [0, r)²` lies in the
enlarged block `bigSquare r 0 (K + 3) (j - 1) (k - 1)` of the reference grid. -/
theorem mem_bigSquare_of_dist_lt {r σ : ℝ} (hσr : σ ≤ r) {t : ℂ}
    (ht : t ∈ gridSquare r 0 0 0) {K : ℕ} {j k : ℤ} {p γ : ℂ} (hp : p ∈ bigSquare r t K j k)
    (hpγ : dist p γ < σ) : γ ∈ bigSquare r 0 (K + 3) (j - 1) (k - 1)

/-- **Step 3, counting form.** Let `A ⊆ [0, r)²` have outer measure `> 12 σ r / θ`, let every
heavy square (threshold `δ`) of the grids with vertex in `A` meet `P`, and let every point of `P`
be within `σ` of `Γ`.  Then for every block (indices `j, k`, side `K`) some `t ∈ A` has
`n_t(S_t) ≤ (1 + 3θ) #(Γ ∩ S⁺)`, where `S_t = bigSquare r t K j k` and
`S⁺ = bigSquare r 0 (K + 3) (j - 1) (k - 1)`. -/
theorem exists_translate_heavyCount_le {μ : Measure ℂ} {r σ δ θ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (hσr : 2 * σ ≤ r) (hθ : 0 < θ) {A : Set ℂ} (hA : A ⊆ gridSquare r 0 0 0)
    (hvol : ENNReal.ofReal (12 * σ * r / θ) < volume A) {P Γ : Set ℂ}
    (hP : ∀ t ∈ A, ∀ j k : ℤ, ENNReal.ofReal δ ≤ μ (gridSquare r t j k) →
      (gridSquare r t j k ∩ P).Nonempty)
    (hΓ : ∀ p ∈ P, ∃ γ ∈ Γ, dist p γ < σ) (K : ℕ) (j k : ℤ) :
    ∃ t ∈ A, (heavyCount μ r t δ K j k : ℝ≥0∞) ≤
      ENNReal.ofReal (1 + 3 * θ) * (Γ ∩ bigSquare r 0 (K + 3) (j - 1) (k - 1)).encard

```

### `SamplingMeasures/GridSufficiency/Discs.lean`

```lean
/-- Absorption in `ℝ≥0∞`: `x ≤ y + η x` with `x < ∞` gives `(1 - η) x ≤ y`. -/
theorem ofReal_one_sub_mul_le {x y : ℝ≥0∞} {η : ℝ} (hη : 0 ≤ η)
    (h : x ≤ y + ENNReal.ofReal η * x) (hx : x ≠ ⊤) : ENNReal.ofReal (1 - η) * x ≤ y

/-- The big square of `n²` little squares of side `r` with indices `(n a, n b)` is the square of
index `(a, b)` of the grid of side `n r`. -/
theorem bigSquare_mul_eq_gridSquare {n : ℕ} (hn : n ≠ 0) (r : ℝ) (z₀ : ℂ) (a b : ℤ) :
    bigSquare r z₀ n (n * a) (n * b) = gridSquare (n * r) z₀ a b

/-- A translate by `t ∈ [0, r)²` of the block of indices `((K + 3) a + 1, (K + 3) b + 1)` lies in
the cell `gridSquare ((K + 3) r) 0 a b`. -/
theorem bigSquare_subset_cell {r : ℝ} {t : ℂ} (ht : t ∈ gridSquare r 0 0 0) (K : ℕ) (a b : ℤ) :
    bigSquare r t K (((K : ℤ) + 3) * a + 1) (((K : ℤ) + 3) * b + 1) ⊆
      gridSquare (((K : ℝ) + 3) * r) 0 a b

/-- The part of a cell outside the translated block has small `ν`-mass:
`ν(cell) ≤ ν(S_t) + (6 M / (m (K + 3))) ν(cell)`. -/
theorem measure_cell_le {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ} (hφ : IsBoundedLapWeight φ ν m M)
    {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t ∈ gridSquare r 0 0 0) (K : ℕ) (a b : ℤ) :
    ν (gridSquare (((K : ℝ) + 3) * r) 0 a b) ≤
      ν (bigSquare r t K (((K : ℤ) + 3) * a + 1) (((K : ℤ) + 3) * b + 1)) +
        ENNReal.ofReal (6 * M / (m * ((K : ℝ) + 3))) *
          ν (gridSquare (((K : ℝ) + 3) * r) 0 a b)

/-- The annulus `D(z, R) \ D(z, R - d)` has small `ν`-mass:
`ν(D(z, R)) ≤ ν(D(z, R - d)) + (2 M d / (m R)) ν(D(z, R))`. -/
theorem measure_ball_le_add {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) (z : ℂ) {R d : ℝ} (hd : 0 ≤ d) (hdR : d ≤ R) :
    ν (ball z R) ≤ ν (ball z (R - d)) + ENNReal.ofReal (2 * M * d / (m * R)) * ν (ball z R)

open Classical in
/-- The indices of the squares of the grid of side `s` (vertex `0`) that meet
`ball z (R - √2 s)`; these squares lie in `ball z R` and cover `ball z (R - √2 s)`. -/
def discCells (s : ℝ) (z : ℂ) (R : ℝ) : Finset (ℤ × ℤ) :=
  (gridCover s 0 z R).filter fun ab ↦ (gridSquare s 0 ab.1 ab.2 ∩ ball z (R - √2 * s)).Nonempty

/-- The cells of `discCells s z R` lie in `ball z R`. -/
theorem gridSquare_subset_ball_of_mem_discCells {s : ℝ} {z : ℂ} {R : ℝ} {ab : ℤ × ℤ}
    (h : ab ∈ discCells s z R) : gridSquare s 0 ab.1 ab.2 ⊆ ball z R

/-- The cells of `discCells s z R` cover `ball z (R - √2 s)`. -/
theorem ball_subset_biUnion_discCells {s : ℝ} (hs : 0 < s) (z : ℂ) (R : ℝ) :
    ball z (R - √2 * s) ⊆ ⋃ ab ∈ discCells s z R, gridSquare s 0 ab.1 ab.2

/-- The points of `Γ` in disjoint cells inside `D(z, R)` are points of `Γ` in `D(z, R)`. -/
theorem sum_encard_discCells_le {s : ℝ} (Γ : Set ℂ) (z : ℂ) (R : ℝ) :
    ∑ ab ∈ discCells s z R, ((Γ ∩ gridSquare s 0 ab.1 ab.2).encard : ℝ≥0∞) ≤
      (Γ ∩ ball z R).encard

/-- **Step 4, one disc.** Under the block hypothesis, for `R ≥ √2 (K + 3) r` with
`2 M √2 (K + 3) r / (m R) ≤ η`: `c (1 - 2η) ν(D(z, R)) ≤ #(Γ ∩ D(z, R))`. -/
theorem le_encard_inter_ball {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {r : ℝ} (hr : 0 < r) {K : ℕ} {c η : ℝ}
    (hη : 6 * M / (m * ((K : ℝ) + 3)) ≤ η) {Γ : Set ℂ}
    (h : ∀ j k : ℤ, ∃ t ∈ gridSquare r 0 0 0, ENNReal.ofReal c * ν (bigSquare r t K j k) ≤
      (Γ ∩ bigSquare r 0 (K + 3) (j - 1) (k - 1)).encard)
    {R : ℝ} (hR : √2 * (((K : ℝ) + 3) * r) ≤ R)
    (hRη : 2 * M * (√2 * (((K : ℝ) + 3) * r)) / (m * R) ≤ η) (z : ℂ) :
    ENNReal.ofReal c * ENNReal.ofReal (1 - 2 * η) * ν (ball z R) ≤ (Γ ∩ ball z R).encard

/-- **Step 4.** Under the block hypothesis, `c (1 - 2η) ≤ D⁻(Γ)`. -/
theorem le_lowerDensity_of_blocks {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {r : ℝ} (hr : 0 < r) {K : ℕ} {c η : ℝ}
    (hη : 6 * M / (m * ((K : ℝ) + 3)) ≤ η) {Γ : Set ℂ}
    (h : ∀ j k : ℤ, ∃ t ∈ gridSquare r 0 0 0, ENNReal.ofReal c * ν (bigSquare r t K j k) ≤
      (Γ ∩ bigSquare r 0 (K + 3) (j - 1) (k - 1)).encard) :
    ENNReal.ofReal c * ENNReal.ofReal (1 - 2 * η) ≤ lowerDensity ν Γ

```

### `SamplingMeasures/GridSufficiency.lean`

```lean
/-- For every `δ > 0` there is `ε > 0` such that every square of side `r` (of any grid) of
`μ`-mass `≥ δ` contains a point outside `lightUnion μ ε`. -/
theorem exists_inter_compl_lightUnion_nonempty (μ : Measure ℂ) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z₀ : ℂ) (j k : ℤ), ENNReal.ofReal δ ≤ μ (gridSquare r z₀ j k) →
      (gridSquare r z₀ j k ∩ (lightUnion μ ε)ᶜ).Nonempty

/-- **Step 3.** Let `A ⊆ [0, r)²` have outer measure `> 144 σ r / τ`, let (1) hold with margin
`1 + τ` for the `K`-blocks of the grids with vertex in `A`, let every heavy square of these grids
meet `P` and every point of `P` be within `σ` of `Γ`.  Then every block of the reference grid has
a translate `S_t`, `t ∈ [0, r)²`, with `(1 + τ/2)/(2π) ν(S_t) ≤ #(Γ ∩ S⁺)`. -/
theorem exists_translate_density_le {ν μ : Measure ℂ} {r σ δ τ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (hσr : 2 * σ ≤ r) (hτ : 0 < τ) (hτ1 : τ ≤ 1) {A : Set ℂ} (hA : A ⊆ gridSquare r 0 0 0)
    (hvol : ENNReal.ofReal (144 * σ * r / τ) < volume A) {K : ℕ}
    (hAK : ∀ t ∈ A, ∀ j k : ℤ, ENNReal.ofReal (1 / (2 * Real.pi) * (1 + τ)) *
      ν (bigSquare r t K j k) ≤ heavyCount μ r t δ K j k)
    {P Γ : Set ℂ} (hP : ∀ t ∈ A, ∀ j k : ℤ, ENNReal.ofReal δ ≤ μ (gridSquare r t j k) →
      (gridSquare r t j k ∩ P).Nonempty)
    (hΓ : ∀ p ∈ P, ∃ γ ∈ Γ, dist p γ < σ) (j k : ℤ) :
    ∃ t ∈ gridSquare r 0 0 0, ENNReal.ofReal (1 / (2 * Real.pi) * (1 + τ / 2)) *
      ν (bigSquare r t K j k) ≤ (Γ ∩ bigSquare r 0 (K + 3) (j - 1) (k - 1)).encard

/-- The final margin: `1/(2π) < (1 + τ/2)/(2π) · (1 - τ/8)` for `0 < τ ≤ 1`. -/
private theorem criticalDensity_lt_mul {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    criticalDensity <
      ENNReal.ofReal (1 / (2 * Real.pi) * (1 + τ / 2)) * ENNReal.ofReal (1 - 2 * (τ / 16))

/-- Choice of `σ`: `0 < σ`, `2σ ≤ r` and `144 σ r / τ < a`. -/
private theorem exists_sigma {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ σ : ℝ, 0 < σ ∧ 2 * σ ≤ r ∧ ENNReal.ofReal (144 * σ * r / τ) < a

/-- Choice of the size of the blocks: `6 M / (m (q N + 3)) ≤ τ / 16`. -/
private theorem exists_blockSize {m M τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ q : ℕ, 6 * M / (m * (((q * N : ℕ) : ℝ) + 3)) ≤ τ / 16

/-- **(ii′) ⟹ (b)**: if the density condition (1) holds for every translate of the grid of side
`r`, there is a uniformly separated `Γ` with `D⁻(Γ) > 1/(2π)` at whose points `μ` has mass at
all scales, uniformly. -/
theorem exists_concentration_of_forall_densityCondition {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {μ : Measure ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z₀ : ℂ, ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ DensityCondition ν μ r z₀ N δ) :
    ∃ Γ : Set ℂ, IsSeparated Γ ∧ criticalDensity < lowerDensity ν Γ ∧
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η)

/-- If the density condition (1) holds for every translate of the grid of side `r` (the integer
`N` and the threshold `δ` may depend on the translate), then `μ` is a sampling measure. -/
theorem isSamplingMeasure_of_forall_densityCondition {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ} {C : ℝ≥0}
    (hC : ∀ z : ℂ, μ (ball z 1) ≤ C) {r : ℝ} (hr : 0 < r)
    (h : ∀ z₀ : ℂ, ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ DensityCondition ν μ r z₀ N δ) :
    IsSamplingMeasure φ p μ

/-- **Corrected Theorem, grid form** (NOTEBOOK N-02): the Theorem of p. 561 with "for every grid
of side `r`" in place of "a grid".  A measure `μ` is a sampling measure for `𝓕^p_φ` if and only
if `μ(D(z, 1)) ≤ C` for all `z` and there is `r > 0` such that for every grid of squares of side
`r` there are an integer `N` and a `δ > 0` with `inf_S n(S) / ∫_S Δφ > 1 / (2π)`. -/
theorem sampling_measure_iff_grid {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℂ) :
    IsSamplingMeasure φ p μ ↔
      (∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ z₀ : ℂ, ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ DensityCondition ν μ r z₀ N δ

```


