# M04 — `Grid.lean`, `Discretization.lean`: the grid and the discretization of a measure

**Paper pages.** p. 561 (the grid of squares of side `r`, the big squares `S`, `n(S)`);
pp. 564–565 (splitting `μ = μ₁ + μ₂` into heavy and light squares, the discretized measure
`μ₁* = ∑_n μ₁(s_n) δ_{a_n}`, the comparison of `∫ F dμ₁` with `∫ F dμ₁*`, the weights
`δ ≤ μ₁(s) ≤ C`); p. 562 (the remark on refinements of the grid, only as far as the geometry is
concerned).

**Depends on.**

* M00 `Defs.lean`: `gridSquare`, `bigSquare`, `heavyCount`, `countMeasure`, `weightedIntegral`,
  `IsBoundedLapWeight`, `MemFock`.
* `Grid.lean` imports **only** `Defs.lean` (pure geometry and measure theory; no weight).
* `Discretization.lean`: M01 `measurable_ofReal_norm_rpow_mul_exp`,
  `weightedIntegral_countMeasure`, `weightedIntegral_restrict_add_compl`; M02 `lemma_lipschitz`;
  M03 `lintegral_setLIntegral_ball_le`, `weightedIntegral_restrict_le_of_inter_ball_le`.

**Provides** (everything is in `namespace SM`; `s_{jk}` denotes `gridSquare r z₀ j k`).

* *Index map*: `gridIndex`, `mem_gridSquare_iff`, `mem_gridSquare_iff_floor`,
  `mem_gridSquare_iff_gridIndex`, `mem_gridSquare_gridIndex`, `eq_of_mem_gridSquare`,
  `pos_of_mem_gridSquare`, `gridSquare_eq_empty_of_nonpos`, `mem_gridSquare_add_vertex`,
  `gridSquare_add_lattice`.
* *Partition*: `measurableSet_gridSquare`, `gridSquare_disjoint`, `pairwise_disjoint_gridSquare`,
  `iUnion_gridSquare`.
* *Metric*: `dist_le_of_mem_gridSquare`, `gridSquare_subset_closedBall`,
  `gridSquare_subset_ball_of_nonempty_inter`, `gridSquare_subset_ball_of_nonempty_inter_sub`,
  `gridCenter`, `gridCenter_sub_re`, `gridCenter_sub_im`, `gridCenter_mem_gridSquare`,
  `dist_gridCenter_le`, `gridSquare_subset_ball_gridCenter`.
* *Volumes*: `volume_rect`, `volume_rect_sub`, `volume_gridSquare'`, `volume_gridSquare`.
* *Big squares*: `mem_bigSquare_iff`, `gridSquare_subset_bigSquare`, `mem_bigSquare_iff_gridIndex`,
  `bigSquare_eq`, `measurableSet_bigSquare`, `volume_bigSquare`, `dist_le_of_mem_bigSquare`,
  `ball_subset_bigSquare`, `bigSquare_one`, `measure_bigSquare`.
* *Refinement*: `bigSquare_div_eq_gridSquare`, `gridSquare_eq_biUnion_div`,
  `measure_gridSquare_eq_sum_div`, `gridSquare_div_subset`, `gridSquare_div_subset_iff`,
  `gridSquare_eq_union_half`, `measure_gridSquare_eq_add_half`, `gridSquare_half_subset`.
* *Squares meeting a disc*: `gridCover`, `mem_gridCover_of_mem`,
  `mem_gridCover_of_nonempty_inter`, `closedBall_subset_biUnion_gridCover`, `card_gridCover_le`,
  `card_gridCover_one_le`, `card_gridCover_le_ceil`, `card_gridCover_dyadic_le`,
  `measure_closedBall_le_sum_gridCover`, `measure_closedBall_le_card_mul`,
  `measure_closedBall_le_of_gridSquare_le`, `measure_ball_one_le_of_gridSquare_le`,
  `measure_gridSquare_le_of_ball_le`, `encard_inter_closedBall_le`.
* *Sums over the squares*: `lintegral_eq_tsum_gridSquare`, `measure_eq_tsum_gridSquare`.
* *Unions of squares*: `gridUnion`, `measurableSet_gridUnion`, `gridUnion_eq_empty_of_nonpos`,
  `mem_gridUnion_iff`, `compl_gridUnion`, `gridSquare_subset_gridUnion`,
  `disjoint_gridSquare_gridUnion`, `restrict_gridUnion_gridSquare_of_mem`,
  `restrict_gridUnion_gridSquare_of_notMem`.
* *Chosen points*: `gridPoints`, `injOn_gridPoints`, `gridPoints_inter_gridSquare_subsingleton`,
  `tsum_gridSquare_mul_le`, `le_tsum_gridSquare_mul`.
* *Heavy squares*: `heavySet`, `mem_heavySet`, `notMem_heavySet`, `heavyCount_le`,
  `heavyCount_eq_sum`, `heavyCount_one`, `sum_range_mul`, `sum_range_mul_sum_range_mul`,
  `heavyCount_mul`, `measure_bigSquare_mul`, `heavyCount_eq_encard`,
  `encard_gridPoints_inter_bigSquare`.
* *Discretization* (`Discretization.lean`): `ofReal_le_add_of_abs_sub_le`,
  `lintegral_discretization`, **`weightedIntegral_discretization`** (the general form, to be used
  by M06 and M08), `abs_weightedIntegral_sub_tsum_le` (pinned; a special case),
  `measure_gridUnion_inter_closedBall_le`, `measure_gridUnion_inter_ball_le`,
  `weightedIntegral_restrict_gridUnion_le`, `weightedIntegral_restrict_gridUnion_add_compl`,
  `heavy_weight_bounds`, `countMeasure_apply`, `countMeasure_gridPoints_closedBall_le`,
  `countMeasure_gridPoints_ball_one_le`, `tsum_gridSquare_mul_le_weightedIntegral_countMeasure`,
  `le_tsum_gridSquare_mul_weightedIntegral_countMeasure`.

**Status.** Every declaration of both files is **fully proved** (no `sorry`); both files build
with no warning. `Grid.lean` has about 880 lines, `Discretization.lean` about 320.

## 0. Overview

### 0.1. The grid

`gridSquare r z₀ j k = {z : r j ≤ Re(z − z₀) < r (j+1), r k ≤ Im(z − z₀) < r (k+1)}` (M00). For
`r > 0` these half-open squares split the plane; for `r ≤ 0` they are all empty
(`gridSquare_eq_empty_of_nonpos`). **Convention on `0 < r`.** A lemma carries the hypothesis
`hr : 0 < r` only when it is false or unprovable without it (covering, index map, volumes need
`0 ≤ r`); lemmas with a hypothesis `z ∈ gridSquare r z₀ j k` do not, since membership implies
`0 < r` (`pos_of_mem_gridSquare`).

The paper is not explicit about the grid ("We split the plane into a grid of squares of side
length `r`"); everything it uses is collected here:

| Paper | Lean |
|---|---|
| the squares split the plane | `pairwise_disjoint_gridSquare`, `iUnion_gridSquare`, `lintegral_eq_tsum_gridSquare` |
| the big square `S` of side `N r` | `bigSquare_eq`, `volume_bigSquare`, `measure_bigSquare` |
| `n(S)` | `heavyCount_le`, `heavyCount_eq_sum`, `heavyCount_eq_encard`, `encard_gridPoints_inter_bigSquare` |
| `μ₂(s)/|s| ≤ δ/r²` ⟹ `μ₂` Carleson with small constant (p. 564) | `measure_gridUnion_inter_ball_le`, `weightedIntegral_restrict_gridUnion_le` |
| `μ₁* = ∑ μ₁(s_n) δ_{a_n}`, `a_n` the centres (p. 564) | `gridCenter`, `dist_gridCenter_le`; the sum `∑' jk, μ (s_{jk}) * F (pts j k)` |
| `∫ F dμ₁ ≲ ∫ F dμ₁* + r ∫ F dm` and conversely (pp. 564–565) | `weightedIntegral_discretization` |
| `δ < μ₁(s) < C` or `μ₁(s) = 0` (p. 565) | `heavy_weight_bounds`, `restrict_gridUnion_gridSquare_of_notMem` |
| "`Γ` is a sampling sequence iff `μ₁*` is a sampling measure" (p. 565) | `tsum_gridSquare_mul_le_weightedIntegral_countMeasure`, `le_tsum_gridSquare_mul_weightedIntegral_countMeasure`, `countMeasure_gridPoints_ball_one_le` |
| refinements of the grid (p. 562) | `bigSquare_div_eq_gridSquare`, `gridSquare_div_subset`, `measure_gridSquare_eq_sum_div` |

### 0.2. The discretization inequality and its interface (change with respect to README §4)

README §4 pins `abs_weightedIntegral_sub_tsum_le` and allows the author of M04 to adjust it. The
scaffold contains **two** statements:

* `weightedIntegral_discretization` — the general form, **the one to use**. It differs from the
  pinned form in three ways, each of which only weakens a hypothesis:
  1. `C : ℝ≥0∞` instead of `C : ℝ≥0` (as in `weightedIntegral_le_of_ball_le`);
  2. `f` entire (`Differentiable ℂ f`) instead of `MemFock φ p f` (the finiteness of `‖f‖^p` is
     not used: all the terms live in `ℝ≥0∞`);
  3. the points `pts j k` are constrained only for the squares of **positive mass**:
     `∀ j k, μ (gridSquare r z₀ j k) ≠ 0 → ∀ z ∈ gridSquare r z₀ j k, dist z (pts j k) ≤ ρ`.
     For a measure such as `μ.restrict P`, `pts` only matters on the squares that meet `P`.
* `abs_weightedIntegral_sub_tsum_le` — the pinned statement, verbatim, as a two-line corollary.

The route is the paper's (pp. 564–565), with one precision: the oscillation estimate is applied
with the disc centred at the integration variable `z ∈ s`, not at the point `p_s`,
`|F(z) − F(p_s)| ≤ K_L |z − p_s| ∫_{D(z,1)} F dm`, so that the error term is exactly
`K_L ρ ∫ (∫_{D(z,1)} F dm) dμ(z)` and the Fubini bound of M03 applies with the constant
`C = sup_z μ(D(z,1))` of the measure being discretized. The constant of the error term is
`K C ρ` with `K = K(M, p)`: it does not depend on `r`, nor on the grid, nor on `μ` beyond `C`.
(That the constant in "`∫ F dm ≲ ∫ F dμ₁*`" *does* depend on `r` is the gap N-01.)

### 0.3. Lean notes (for implementers of the later modules)

* `∫⁻ z, ∫⁻ w, … ∂μ` attaches `∂μ` to the inner integral (see M03 §0.1). Parenthesise.
* In this Mathlib `Set α` is a structure: `Set.mem_setOf_eq` is deprecated in favour of
  `Set.mem_ofPred_eq`, and `rw [mem_ofPred_eq]` on a goal `z ∈ bigSquare …` may expose
  `(bigSquare …).Mem z`; prefer `change` or `simp only […]`. Membership in `{z | P z}` is still
  definitionally `P z` (`Iff.rfl`, `obtain ⟨h1, h2, h3, h4⟩ := hz` work for
  `hz : z ∈ gridSquare r z₀ j k`).
* Deprecated: `ENNReal.tsum_le_tsum`, `ENNReal.tsum_add`,
  `ENNReal.tsum_comp_le_tsum_of_injective` (use the root-namespace `tsum_le_tsum`, `tsum_add`,
  `tsum_comp_le_tsum_of_injective`; the last one needs the function `g` explicitly, otherwise
  unification times out). `ENNReal.tsum_mul_left` is still current.
* `mul_le_mul_left (h : b ≤ c) a : b * a ≤ c * a` (the names of the ordered-monoid lemmas follow
  the new convention); `gcongr` avoids guessing.
* `gcongr` on `(a - b) / r ≤ (c - d) / r` goes too deep (it tries `a ≤ c` and `d ≤ b`); use
  `div_le_div_iff_of_pos_right hr` and `linarith`.
* `linarith` multiplies out `r * (↑j + 1)`; it proves all the inequalities between
  `r * j`, `r * (j + 1)`, `r * (j + N)` and coordinates directly.
* `lake env lean file.lean` does not apply the linter options of `lakefile.toml`; only
  `lake build SamplingMeasures.File` shows the linter warnings.
* `heavyCount` is defined under `open Classical in`; state lemmas about it under
  `open Classical in` too (`heavyCount_eq_sum`, `heavyCount_one`) and, inside proofs, use
  `classical` and `unfold heavyCount; congr` to identify a `Finset.filter` written by hand with
  the one of the definition (`encard_gridPoints_inter_bigSquare`).

## 1. Membership and the index map (`Grid.lean`) — all proved

**`mem_gridSquare_iff`**: unfolding (`Iff.rfl`).

**`pos_of_mem_gridSquare`**: if `z ∈ s_{jk}` then `r j ≤ Re(z − z₀) < r (j + 1) = r j + r`, so
`0 < r` (`linarith`). **`gridSquare_eq_empty_of_nonpos`**: contrapositive.

**`mem_gridSquare_iff_floor`** (`0 < r`): `z ∈ s_{jk} ⟺ ⌊Re(z − z₀)/r⌋ = j ∧ ⌊Im(z − z₀)/r⌋ = k`.
By `Int.floor_eq_iff : ⌊a⌋ = n ↔ ↑n ≤ a ∧ a < n + 1`, `le_div_iff₀ hr : a ≤ b / r ↔ a * r ≤ b`
and `div_lt_iff₀ hr : b / r < a ↔ b < a * r`, then `mul_comm`.

**`gridIndex r z₀ z = (⌊Re(z − z₀)/r⌋, ⌊Im(z − z₀)/r⌋)`**, and
**`mem_gridSquare_iff_gridIndex`** (`0 < r`): `z ∈ s_{jk} ⟺ gridIndex r z₀ z = (j, k)`; in
particular `z ∈ s_{gridIndex z}` (**`mem_gridSquare_gridIndex`**). This is *the* index map: the
unique `(j, k)` with `z ∈ s_{jk}`.

**`eq_of_mem_gridSquare`**: `z ∈ s_{jk}` and `z ∈ s_{j'k'}` imply `(j, k) = (j', k')` (no
hypothesis on `r`: membership gives `0 < r`, then both pairs equal `gridIndex r z₀ z`).

**`mem_gridSquare_add_vertex`**: `z ∈ gridSquare r (z₀ + t) j k ⟺ z − t ∈ gridSquare r z₀ j k`
(`z − (z₀ + t) = (z − t) − z₀`): translating the vertex translates the grid.

**`gridSquare_add_lattice`**: for integers `a, b`,
`gridSquare r (z₀ + r (a + b i)) j k = gridSquare r z₀ (j + a) (k + b)` (the point is written
`⟨r * a, r * b⟩ : ℂ`): the grid only depends on `z₀` modulo `r (ℤ + iℤ)`, up to a shift of the
indices. Proof: `Re(z − z₀ − r(a + b i)) = Re(z − z₀) − r a`, and
`r (j + a) ≤ x ⟺ r j ≤ x − r a` (`linarith` after `Int.cast_add`).

## 2. Measurability, disjointness, covering — all proved

**`measurableSet_gridSquare`**: `z ↦ Re(z − z₀)` and `z ↦ Im(z − z₀)` are measurable
(`Complex.measurable_re.comp (measurable_sub_const z₀)`), and the square is the intersection of
the four sets `{c ≤ g}`, `{g < c}` (`measurableSet_le`, `measurableSet_lt`).

**`gridSquare_disjoint`**: `(j,k) ≠ (j',k')` ⟹ `s_{jk} ∩ s_{j'k'} = ∅`, by
`eq_of_mem_gridSquare`. **`pairwise_disjoint_gridSquare`**: the same as
`Pairwise (Function.onFun Disjoint fun jk : ℤ × ℤ ↦ gridSquare r z₀ jk.1 jk.2)`, the form needed
by `lintegral_iUnion` and `measure_iUnion` (no hypothesis on `r`).

**`iUnion_gridSquare`** (`0 < r`): `⋃_{jk} s_{jk} = ℂ` (`z ∈ s_{gridIndex z}`).

## 3. Metric facts — all proved

**`dist_le_of_mem_gridSquare`**: `z, w ∈ s_{jk}` ⟹ `|z − w| ≤ √2 r`. Both real parts of
`z − z₀`, `w − z₀` lie in `[r j, r j + r)`, so `|Re(z − w)| ≤ r`; same for the imaginary parts;
then `Complex.norm_le_sqrt_two_mul_max : ‖z‖ ≤ √2 * max |z.re| |z.im|`.

**`gridSquare_subset_closedBall`**: `z ∈ s_{jk}` ⟹ `s_{jk} ⊆ D̄(z, √2 r)`.

**`gridSquare_subset_ball_of_nonempty_inter`**: if `s_{jk}` meets `D(w, ρ)` then
`s_{jk} ⊆ D(w, ρ + √2 r)` (triangle inequality). **`…_sub`**: the same with `ρ − √2 r` and `ρ`
(the form of README §4: "a disc `D(w, ρ)` contains the squares that meet `D(w, ρ − √2 r)`").

**`gridCenter r z₀ j k = z₀ + (r (j + 1/2) + r (k + 1/2) i)`** (written `z₀ + ⟨_, _⟩`), with
**`gridCenter_sub_re`**, **`gridCenter_sub_im`** (the coordinates of `gridCenter − z₀`),
**`gridCenter_mem_gridSquare`** (`0 < r`), and

**`dist_gridCenter_le`**: `z ∈ s_{jk}` ⟹ `|z − gridCenter| ≤ (√2/2) r`
(`|Re(z − c)| ≤ r/2`, `|Im(z − c)| ≤ r/2`, and `norm_le_sqrt_two_mul_max`).

**`gridSquare_subset_ball_gridCenter`**: for `r ≤ 1`, `s_{jk} ⊆ D(gridCenter, 1)`, because
`(√2/2) r ≤ √2/2 < 1` (`√2 < 2` by `Real.sqrt_lt' two_pos`).

## 4. Volumes — all proved

**`volume_rect`**: `|{z : a ≤ Re z < b, c ≤ Im z < d}| = ofReal (b − a) * ofReal (d − c)`. The set
is the preimage of `Ico a b ×ˢ Ico c d` under `Complex.measurableEquivRealProd`, which preserves
volume (`Complex.volume_preserving_equiv_real_prod.measure_preimage`); then
`Measure.volume_eq_prod`, `Measure.prod_prod`, `Real.volume_Ico`.

**`volume_rect_sub`**: the same for `{z : a ≤ Re(z − z₀) < b, c ≤ Im(z − z₀) < d}` (it is the
rectangle with corners shifted by `z₀`).

**`volume_gridSquare'`**: `|s_{jk}| = (ofReal r)^2` for every real `r` (`0` when `r ≤ 0`).
**`volume_gridSquare`**: `= ofReal (r^2)` for `0 ≤ r` (`ENNReal.ofReal_pow`; false for `r < 0`).

## 5. Big squares — all proved

`bigSquare r z₀ N j k = ⋃_{a < N} ⋃_{b < N} s_{j+a, k+b}` (M00).

**`mem_bigSquare_iff`**: unfolding. **`gridSquare_subset_bigSquare`**: `a, b < N` ⟹
`s_{j+a,k+b} ⊆ bigSquare`.

**`mem_bigSquare_iff_gridIndex`** (`0 < r`): `z ∈ bigSquare r z₀ N j k` iff
`j ≤ (gridIndex z).1 < j + N` and `k ≤ (gridIndex z).2 < k + N`. (⟹) `gridIndex z = (j+a, k+b)`
with `a, b < N`. (⟸) `a = (gridIndex z).1 − j ≥ 0` is a natural number
(`Int.eq_ofNat_of_zero_le`), `< N`; same for `b`; `omega`.

**`bigSquare_eq`** (every real `r`): `bigSquare r z₀ N j k` is the half-open square
`{z : r j ≤ Re(z − z₀) < r (j + N), r k ≤ Im(z − z₀) < r (k + N)}` of side `N r` with lower left
corner `z₀ + r (j + k i)`. For `r ≤ 0` both sides are empty (the right one because
`r (j + N) ≤ r j`). For `r > 0`: `mem_bigSquare_iff_gridIndex`, then
`Int.le_floor : n ≤ ⌊a⌋ ↔ ↑n ≤ a`, `Int.floor_lt : ⌊a⌋ < n ↔ a < ↑n`, and `le_div_iff₀`,
`div_lt_iff₀` as in §1.

**`measurableSet_bigSquare`** (finite union). **`volume_bigSquare`** (`0 ≤ r`):
`|bigSquare r z₀ N j k| = ofReal ((N r)^2)` (`bigSquare_eq`, `volume_rect_sub`).

**`dist_le_of_mem_bigSquare`**: two points of a big square are at distance `≤ √2 N r`.
**`ball_subset_bigSquare`**: `D(c, N r / 2) ⊆ bigSquare r z₀ N j k` for the centre
`c = z₀ + r ((j + N/2) + (k + N/2) i)` (`|Re(z − c)| < N r/2` gives
`r j < Re(z − z₀) < r (j + N)`). Both from `bigSquare_eq`; they are meant for the passage between
discs and big squares in M08–M10.

**`bigSquare_one`**: `bigSquare r z₀ 1 j k = s_{jk}`.

**`measure_bigSquare`**: for every measure `μ`,
`μ(bigSquare r z₀ N j k) = ∑_{a<N} ∑_{b<N} μ(s_{j+a,k+b})` (`measure_biUnion_finset` twice;
the squares are measurable and pairwise disjoint).

## 6. Refinement of the grid — all proved

Same vertex `z₀`, side `r / n` with `n ≠ 0` a natural number.

**`bigSquare_div_eq_gridSquare`**: `bigSquare (r / n) z₀ n (n j) (n k) = gridSquare r z₀ j k`.
That is, the square of side `r` and index `(j, k)` is the union of the `n²` squares of side `r/n`
of indices `(n j + a, n k + b)`, `0 ≤ a, b < n` — its *children* (this is the definition of
`bigSquare`; the union form is **`gridSquare_eq_biUnion_div`**). Proof: by `bigSquare_eq` the
left-hand side is `{(r/n)(n j) ≤ Re(z − z₀) < (r/n)(n j + n), …}` and `(r/n)(n j) = r j`,
`(r/n)(n j + n) = r (j + 1)` (`field_simp`). The children are pairwise disjoint
(`gridSquare_disjoint`, different indices) and measurable, hence

**`measure_gridSquare_eq_sum_div`**: `μ(s_{jk}) = ∑_{a<n} ∑_{b<n} μ(s'_{nj+a, nk+b})`, where `s'`
are the squares of side `r/n`. (Pigeonhole consequence, not stated: a square of mass `≥ δ` has a
child of mass `≥ δ/n²`.)

**`gridSquare_div_subset`** (child ⟹ parent): `gridSquare (r/n) z₀ j k ⊆ gridSquare r z₀ (j / n)
(k / n)`, where `/` is the division of `ℤ` (`Int.ediv`), which for the positive divisor `n` is
`⌊j/n⌋`. Proof: `j = n (j / n) + (j % n)` with `0 ≤ j % n < n` (`Int.mul_ediv_add_emod`,
`Int.emod_nonneg`, `Int.emod_lt_of_pos`), so the square of index `(j, k)` is the child
`(a, b) = (j % n, k % n)` of the square of index `(j / n, k / n)`.

**`gridSquare_div_subset_iff`** (`0 < r`): `gridSquare (r/n) z₀ j k ⊆ gridSquare r z₀ j' k'` iff
`(j / n, k / n) = (j', k')` — the parent is unique (the child is nonempty: it contains its
centre).

**Dyadic case** (`n = 2`): **`gridSquare_eq_union_half`**
(`s_{jk} = s'_{2j,2k} ∪ s'_{2j,2k+1} ∪ s'_{2j+1,2k} ∪ s'_{2j+1,2k+1}`),
**`measure_gridSquare_eq_add_half`** (the masses add up), **`gridSquare_half_subset`**
(`gridSquare (r/2) z₀ j k ⊆ gridSquare r z₀ (j / 2) (k / 2)`). For the dyadic grids
`gridSquare ((1/2)^k) 0 j l` of M05 use `(1/2)^(k+1) = (1/2)^k / 2` (`pow_succ`, `mul_one_div`).

## 7. The squares that meet a disc — all proved

**`gridCover r z₀ w ρ : Finset (ℤ × ℤ)`** is the product of the integer intervals
`[⌊(x − ρ)/r⌋, ⌊(x + ρ)/r⌋]` and `[⌊(y − ρ)/r⌋, ⌊(y + ρ)/r⌋]`, where `x + i y = w − z₀`.

**`mem_gridCover_of_mem`**: if `z ∈ s_{jk}` and `|z − w| ≤ ρ` then `(j, k) ∈ gridCover r z₀ w ρ`.
Indeed `j = ⌊Re(z − z₀)/r⌋` and `x − ρ ≤ Re(z − z₀) ≤ x + ρ` (because
`|Re(z − w)| ≤ |z − w| ≤ ρ`, `Complex.abs_re_le_norm`), so by monotonicity of the floor and of
division by `r > 0`, `⌊(x − ρ)/r⌋ ≤ j ≤ ⌊(x + ρ)/r⌋`. Same for `k`.

**`mem_gridCover_of_nonempty_inter`**: a square that meets `D̄(w, ρ)` has its index in
`gridCover`. **`closedBall_subset_biUnion_gridCover`** (`0 < r`):
`D̄(w, ρ) ⊆ ⋃_{jk ∈ gridCover} s_{jk}`.

**`card_gridCover_le`** (`0 < r`, `0 ≤ ρ`): `#gridCover ≤ (2ρ/r + 2)²` (as real numbers). Each
factor: `#[a, b] = (b + 1 − a).toNat` (`Int.card_Icc`) with `a = ⌊(x − ρ)/r⌋ > (x − ρ)/r − 1`
(`Int.lt_floor_add_one`), `b = ⌊(x + ρ)/r⌋ ≤ (x + ρ)/r` (`Int.floor_le`), `a ≤ b`, so
`b + 1 − a ≤ 2ρ/r + 2`.

**`card_gridCover_one_le`** (`0 < r ≤ 1`): `#gridCover r z₀ w 1 ≤ 16 / r²`
(`2/r + 2 ≤ 4/r`).

**`card_gridCover_le_ceil`** (no hypothesis on `r`, `ρ`): `#gridCover ≤ (⌈2ρ/r⌉₊ + 1)²` (natural
numbers). Each factor: `b − a < (x + ρ)/r − (x − ρ)/r + 1 = 2ρ/r + 1 ≤ ⌈2ρ/r⌉₊ + 1`
(`Nat.le_ceil`), hence `b − a ≤ ⌈2ρ/r⌉₊` (integers) and
`#[a,b] = (b + 1 − a).toNat ≤ ⌈2ρ/r⌉₊ + 1` (`omega`). This is sharp when `2ρ/r` is an integer.

**`card_gridCover_dyadic_le`**: `#gridCover ((1/2)^k) z₀ w 1 ≤ 9 · 4^k`
(`2/(1/2)^k = 2^{k+1}`, and `(2^{k+1} + 1)² ≤ (3 · 2^k)² = 9 · 4^k`). This is the count behind the
constant `18` of `measure_lightUnion_inter_ball_le` (M05): `∑_k 9 · 4^k · ε 8^{-k} = 18 ε`.

**`measure_closedBall_le_sum_gridCover`** (`0 < r`): `μ(D̄(w,ρ)) ≤ ∑_{jk ∈ gridCover} μ(s_{jk})`
(`measure_mono`, `measure_biUnion_finset_le`).

**`measure_closedBall_le_card_mul`** (`0 < r`): if `μ(s_{jk}) ≤ c` for all `j, k`, then
`μ(D̄(w,ρ)) ≤ #gridCover · c`. Hence **`measure_closedBall_le_of_gridSquare_le`**
(`≤ ofReal ((2ρ/r + 2)²) · c`, for `0 ≤ ρ`) and **`measure_ball_one_le_of_gridSquare_le`**
(`μ(D(w,1)) ≤ ofReal (16/r²) · c` for `0 < r ≤ 1`).

**`measure_gridSquare_le_of_ball_le`**: if `μ(D(z,1)) ≤ C` for all `z` and `r ≤ 1`, then
`μ(s_{jk}) ≤ C` (`gridSquare_subset_ball_gridCenter`).

**`encard_inter_closedBall_le`** (`0 < r`): if `Γ` has at most one point in each square
(`∀ j k, (Γ ∩ s_{jk}).Subsingleton`), then `#(Γ ∩ D̄(w,ρ)) ≤ #gridCover r z₀ w ρ` (in `ℕ∞`).
Proof: `gridIndex r z₀` is injective on `Γ ∩ D̄(w,ρ)` (two points with the same index lie in the
same square) and maps it into `gridCover` (`InjOn.encard_image`, `encard_le_encard`,
`encard_coe_eq_coe_finsetCard`).

## 8. Integrals and masses as sums over the squares — all proved

**`lintegral_eq_tsum_gridSquare`** (`0 < r`): for every measure `μ` and every
`G : ℂ → ℝ≥0∞` (no measurability), `∫ G dμ = ∑'_{jk : ℤ × ℤ} ∫_{s_{jk}} G dμ`
(`lintegral_iUnion` with the measurable, pairwise disjoint squares; `iUnion_gridSquare`;
`Measure.restrict_univ`).

**`measure_eq_tsum_gridSquare`** (`0 < r`): for every measure `μ` and every set `A` (no
measurability), `μ(A) = ∑'_{jk} μ(s_{jk} ∩ A)` (the previous lemma for the measure `μ.restrict A`
and `G = 1`; `Measure.restrict_apply` for the measurable squares).

## 9. Unions of squares — all proved

**`gridUnion r z₀ I = ⋃_{jk ∈ I} s_{jk}`** for `I : Set (ℤ × ℤ)`. It is measurable
(**`measurableSet_gridUnion`**, countable union), empty when `r ≤ 0`
(**`gridUnion_eq_empty_of_nonpos`**), and for `0 < r`:
**`mem_gridUnion_iff`**: `z ∈ gridUnion r z₀ I ⟺ gridIndex r z₀ z ∈ I`;
**`compl_gridUnion`**: `(gridUnion r z₀ I)ᶜ = gridUnion r z₀ Iᶜ`.

**`gridSquare_subset_gridUnion`** (`(j,k) ∈ I`), **`disjoint_gridSquare_gridUnion`**
(`(j,k) ∉ I`), and for the restricted measure `μ|_{gridUnion I}`:
**`restrict_gridUnion_gridSquare_of_mem`**: it gives `s_{jk}` the mass `μ(s_{jk})` if
`(j,k) ∈ I`; **`restrict_gridUnion_gridSquare_of_notMem`**: the mass `0` if `(j,k) ∉ I`
(`Measure.restrict_apply (measurableSet_gridSquare …)`).

The measures `μ₁`, `μ₂` of p. 564 are `μ.restrict (gridUnion r z₀ (heavySet μ r z₀ δ))` and
`μ.restrict (gridUnion r z₀ (heavySet μ r z₀ δ)ᶜ)` (§11).

## 10. Points chosen in the squares — all proved

For `pts : ℤ → ℤ → ℂ` and `I : Set (ℤ × ℤ)`,
**`gridPoints pts I = {pts j k : (j, k) ∈ I}`** (the image of `I` under
`fun jk ↦ pts jk.1 jk.2`). Standing hypothesis
`hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2`.

**`injOn_gridPoints`**: `jk ↦ pts jk.1 jk.2` is injective on `I` (points of different squares
are different, `eq_of_mem_gridSquare`).
**`gridPoints_inter_gridSquare_subsingleton`**: `gridPoints pts I` has at most one point in each
square.

**`tsum_gridSquare_mul_le`**: if moreover `μ(s_{jk}) = 0` for `(j,k) ∉ I` and `μ(s_{jk}) ≤ C` for
`(j,k) ∈ I`, then for every `G : ℂ → ℝ≥0∞`
`∑'_{jk} μ(s_{jk}) G(pts j k) ≤ C ∑'_{γ ∈ gridPoints pts I} G(γ)`.
Proof: the support of the summand is in `I` (`tsum_subtype_eq_of_support_subset`), so the sum is
`∑'_{jk : I} μ(s_{jk}) G(pts jk) ≤ ∑'_{jk : I} C G(pts jk) = C ∑'_{jk : I} G(pts jk)`
(`tsum_le_tsum`, `ENNReal.tsum_mul_left`), and
`∑'_{jk : I} G(pts jk) = ∑'_{γ : gridPoints pts I} G γ` by `tsum_image G (injOn_gridPoints hpts)`.

**`le_tsum_gridSquare_mul`**: if `δ ≤ μ(s_{jk})` for `(j,k) ∈ I`, then
`δ ∑'_{γ ∈ gridPoints pts I} G(γ) ≤ ∑'_{jk} μ(s_{jk}) G(pts j k)` (same steps, and
`tsum_comp_le_tsum_of_injective Subtype.val_injective` for the passage from `I` to `ℤ × ℤ`).

## 11. Heavy squares and `heavyCount` — all proved

**`heavySet μ r z₀ δ = {(j,k) : ofReal δ ≤ μ(s_{jk})}`**, with **`mem_heavySet`** (`Iff.rfl`) and
**`notMem_heavySet`** (`(j,k) ∉ heavySet ⟺ μ(s_{jk}) < ofReal δ`).

**`heavyCount_le`**: `n(S) ≤ N²` (`Finset.card_filter_le`, `Finset.card_product`).

**`heavyCount_eq_sum`**: `heavyCount μ r z₀ δ N j k = ∑_{a<N} ∑_{b<N} [ofReal δ ≤ μ(s_{j+a,k+b})]`
(`Finset.card_filter`, `Finset.sum_product`). **`heavyCount_one`**: for `N = 1` it is
`1` or `0` according to whether `s_{jk}` is heavy.

**`sum_range_mul`**: `∑_{i < nN} f i = ∑_{a<n} ∑_{c<N} f (a N + c)` (induction on `n`,
`Finset.sum_range_add`); **`sum_range_mul_sum_range_mul`**: the double version,
`∑_{i<nN} ∑_{i'<nN} g i i' = ∑_{a<n} ∑_{b<n} ∑_{c<N} ∑_{d<N} g (aN + c) (bN + d)`
(`Finset.sum_comm` for the two middle sums). Both are general (any `AddCommMonoid`); they were
not found in Mathlib.

**`heavyCount_mul`** (additivity over blocks):
`heavyCount μ r z₀ δ (n N) j k = ∑_{a<n} ∑_{b<n} heavyCount μ r z₀ δ N (j + a N) (k + b N)`;
**`measure_bigSquare_mul`**: the same for `μ(bigSquare r z₀ (n N) j k)`. Both from
`heavyCount_eq_sum` / `measure_bigSquare` and `sum_range_mul_sum_range_mul`
(`j + ↑(a N + c) = j + a N + c` by `Nat.cast_add`, `Nat.cast_mul`, `add_assoc`).

**`heavyCount_eq_encard`** (`n(S)` as a number of heavy squares):
`heavyCount μ r z₀ δ N j k = #(heavySet μ r z₀ δ ∩ ([j, j+N) × [k, k+N)))` (in `ℕ∞`; integer
intervals `Ico j (j + N) ×ˢ Ico k (k + N)`). Proof: `(a,b) ↦ (j + a, k + b)` is a bijection from
the filtered finite set `B` of the definition onto the set on the right.

**`encard_gridPoints_inter_bigSquare`** (`n(S)` as a number of points): if
`pts j k ∈ s_{jk}` for every heavy `(j,k)`, then
`#(gridPoints pts (heavySet μ r z₀ δ) ∩ bigSquare r z₀ N j k) = heavyCount μ r z₀ δ N j k` (in
`ℕ∞`). Proof: let `B ⊆ range N × range N` be the finite set of the `(a, b)` with
`(j + a, k + b)` heavy, so `heavyCount = #B`. The set on the left is the image of `B` under
`(a,b) ↦ pts (j+a) (k+b)`: a point `pts j' k'` with `(j',k')` heavy lies in `s_{j'k'}`; if it lies
in the big square it lies in some `s_{j+a,k+b}`, `a, b < N`, so `(j',k') = (j+a,k+b)`
(`eq_of_mem_gridSquare`) and `(a,b) ∈ B`; conversely `s_{j+a,k+b} ⊆ bigSquare`. The map is
injective on `B` (different squares), so the cardinalities agree (`InjOn.encard_image`).

## 12. The discretization inequality (`Discretization.lean`) — all proved

### 12.1. `SM.ofReal_le_add_of_abs_sub_le`

If `ofReal |a − b| ≤ E` (in `ℝ≥0∞`) then `ofReal a ≤ ofReal b + E`:
`a ≤ b + |a − b|`, `ENNReal.ofReal_add_le`. (Applied twice, with `(a,b)` and `(b,a)` and
`abs_sub_comm`.)

### 12.2. `SM.lintegral_discretization` (abstract form)

**Statement.** Let `μ` be a measure on `ℂ`, `r > 0`, `pts : ℤ → ℤ → ℂ`, `G, H : ℂ → ℝ≥0∞` with `G`
measurable, and `c ∈ [0, ∞)`. Assume that for every `(j,k)` with `μ(s_{jk}) ≠ 0` and every
`z ∈ s_{jk}`:

`G(z) ≤ G(pts j k) + c H(z)` and `G(pts j k) ≤ G(z) + c H(z)`.

Then

(a) `∫ G dμ ≤ ∑'_{jk} μ(s_{jk}) G(pts j k) + c ∫ H dμ`,
(b) `∑'_{jk} μ(s_{jk}) G(pts j k) ≤ ∫ G dμ + c ∫ H dμ`.

**Proof.** Write `s = s_{jk}`, `q = pts j k`.

*Per square, (a′)*: `∫_s G dμ ≤ μ(s) G(q) + c ∫_s H dμ`. If `μ(s) = 0`, the left-hand side is `0`
(`Measure.restrict_eq_zero`, `lintegral_zero_measure`). Otherwise

`∫_s G dμ ≤ ∫_s (G(q) + c H) dμ = G(q) μ(s) + c ∫_s H dμ`

by `setLIntegral_mono'` (`s` measurable; the hypothesis on `s`), `lintegral_add_left`
(the constant `G(q)` is measurable — `H` need not be), `setLIntegral_const`,
`lintegral_const_mul'` (`c ≠ ∞`; no measurability).

*Per square, (b′)*: `μ(s) G(q) ≤ ∫_s G dμ + c ∫_s H dμ`. If `μ(s) = 0` the left-hand side is `0`.
Otherwise `μ(s) G(q) = ∫_s G(q) dμ ≤ ∫_s (G + c H) dμ = ∫_s G dμ + c ∫_s H dμ`
(`lintegral_add_left hG`: here the measurability of `G` is used).

*Summation.* `∑'_{jk} ∫_{s_{jk}} G dμ = ∫ G dμ` and `∑'_{jk} c ∫_{s_{jk}} H dμ = c ∫ H dμ`
(`lintegral_eq_tsum_gridSquare`, `ENNReal.tsum_mul_left`); sums of inequalities in `ℝ≥0∞` by
`tsum_le_tsum`, and `tsum_add`.

### 12.3. `SM.weightedIntegral_discretization` (general form)

**Statement.** For `M > 0`, `p ≥ 1` there is `K = K(M, p) ∈ [0,∞)` such that: for every weight
`(φ, ν)` with `IsBoundedLapWeight φ ν m M`, every measure `μ` and `C ∈ [0,∞]` with
`μ(D(z,1)) ≤ C` for all `z`, every `r > 0`, `z₀`, every real `ρ ≤ 1/2`, every
`pts : ℤ → ℤ → ℂ` such that `|z − pts j k| ≤ ρ` for all `z ∈ s_{jk}` whenever `μ(s_{jk}) ≠ 0`, and
every entire `f`:

(a) `∫ F dμ ≤ ∑'_{jk} μ(s_{jk}) F(pts j k) + K C ρ ‖f‖^p`,
(b) `∑'_{jk} μ(s_{jk}) F(pts j k) ≤ ∫ F dμ + K C ρ ‖f‖^p`

(all the terms in `ℝ≥0∞`, `F` under `ENNReal.ofReal`, `ρ` as `ENNReal.ofReal ρ`).

**Proof** (pp. 564–565). `K` is the constant of `lemma_lipschitz M p hM hp`. Put
`G = ofReal ∘ F` (measurable, `measurable_ofReal_norm_rpow_mul_exp`),
`H(z) = ∫_{D(z,1)} G dm = weightedIntegral φ p (volume.restrict (ball z 1)) f`, and
`c = K · ofReal ρ ≠ ∞`.

*Pointwise hypothesis of §12.2.* Let `μ(s_{jk}) ≠ 0`, `z ∈ s_{jk}`, `q = pts j k`. Then
`dist z q ≤ ρ ≤ 1/2`, and `lemma_lipschitz` with centre `z` and second point `q` gives

`ofReal |F(z) − F(q)| ≤ K · ofReal (dist z q) · H(z) ≤ K · ofReal ρ · H(z) = c H(z)`

(`ENNReal.ofReal_le_ofReal`, by `gcongr`). By §12.1, `G(z) ≤ G(q) + c H(z)` and
`G(q) ≤ G(z) + c H(z)`.

*Error term.* By the Fubini bound `lintegral_setLIntegral_ball_le hC hG`,
`∫ H dμ ≤ C ∫ G dm = C ‖f‖^p`, so `c ∫ H dμ ≤ K · ofReal ρ · (C ‖f‖^p) = K C · ofReal ρ · ‖f‖^p`
(`ring` in the commutative semiring `ℝ≥0∞`).

§12.2 (a), (b) and `add_le_add le_rfl` conclude.

*Remarks.* (1) `ρ ≥ 0` is not assumed: if `ρ < 0` the hypothesis on `pts` forces all the squares
to have mass `0` (a nonempty square contains points at distance `≥ 0 > ρ`), and the proof goes
through unchanged. (2) If `‖f‖^p = ∞` the statement is still meaningful and true. (3) `r` is not
assumed small: the smallness is in `ρ ≤ 1/2` (for the centres, `ρ = (√2/2) r`, i.e.
`r ≤ √2/2`; for arbitrary points of the squares, `ρ = √2 r`, i.e. `r ≤ √2/4`).

### 12.4. `SM.abs_weightedIntegral_sub_tsum_le` (pinned)

The statement of README §4, verbatim. It is §12.3 with `C : ℝ≥0` coerced to `ℝ≥0∞`, the
hypothesis on `pts` for all the squares (`fun j k _ ↦ hpts j k`) and `hf.1 : Differentiable ℂ f`.

## 13. Light squares (`Discretization.lean`) — all proved

**`measure_gridUnion_inter_closedBall_le`**: if `μ(s_{jk}) ≤ δ` for all `(j,k) ∈ I` then
`μ(gridUnion r z₀ I ∩ D̄(w, ρ)) ≤ #gridCover r z₀ w ρ · δ`. For `r ≤ 0` the union is empty.
For `r > 0`: the measure `μ' = μ.restrict (gridUnion r z₀ I)` gives every square a mass `≤ δ`
(§9: `μ(s_{jk}) ≤ δ` if `(j,k) ∈ I`, `0` otherwise), so `measure_closedBall_le_card_mul` applies
to `μ'`, and `μ'(D̄(w,ρ)) = μ(D̄(w,ρ) ∩ gridUnion)` (`Measure.restrict_apply`).

**`measure_gridUnion_inter_ball_le`** (p. 564): if moreover `r ≤ 1`,
`μ(gridUnion r z₀ I ∩ D(z, 1)) ≤ ofReal (16/r²) · δ` (`card_gridCover_one_le`).
This is "(i) heavy/light splitting" with the explicit constant `c = 16`:
*if every square of `I` has mass `≤ δ` (in particular `< δ`), the restriction of `μ` to their
union gives every unit disc a mass `≤ 16 δ / r²`.*

**`weightedIntegral_restrict_gridUnion_le`**: for `M > 0`, `p ≥ 1` there is `K = K(M,p)` with
`∫ F d(μ|_{gridUnion r z₀ I}) ≤ K · (ofReal (16/r²) · δ) · ‖f‖^p` for every weight, `r ≤ 1`,
`I`, `δ` as above and every entire `f` (`weightedIntegral_restrict_le_of_inter_ball_le` of M03
with `A = gridUnion r z₀ I`, `ε = ofReal (16/r²) δ`). This is the paper's "`μ₂` is a Carleson
measure with a Carleson constant that goes to `0` as `δ → 0`", with the dependence on `r`:
the constant is `16 K δ / r²`.

**`weightedIntegral_restrict_gridUnion_add_compl`** (`0 < r`):
`∫ F d(μ|_{gridUnion I}) + ∫ F d(μ|_{gridUnion Iᶜ}) = ∫ F dμ` (`compl_gridUnion`,
`weightedIntegral_restrict_add_compl`): the splitting `μ = μ₁ + μ₂` of p. 564.

## 14. Heavy squares and the sequence of the chosen points (`Discretization.lean`) — all proved

**`heavy_weight_bounds`** (p. 565; "(ii)"): let `μ(D(z,1)) ≤ C` for all `z` and `r ≤ 1`, and let
`μ₁ = μ.restrict (gridUnion r z₀ (heavySet μ r z₀ δ))`. For every heavy `(j,k)`:
`ofReal δ ≤ μ₁(s_{jk}) ≤ C` (indeed `μ₁(s_{jk}) = μ(s_{jk})`, which is `≥ δ` by definition and
`≤ μ(D(gridCenter, 1)) ≤ C`). So `C' = C`. For the non-heavy squares `μ₁(s_{jk}) = 0`
(`restrict_gridUnion_gridSquare_of_notMem`).

**`countMeasure_apply`**: `countMeasure Γ A = #(Γ ∩ A)` for measurable `A`
(`Measure.sum_apply`, `Measure.dirac_apply'`, `tsum_subtype`, `Set.indicator_indicator`,
`ENNReal.tsum_set_one`).

**`countMeasure_gridPoints_closedBall_le`**: under `hpts` of §10,
`countMeasure (gridPoints pts I) (D̄(w,ρ)) ≤ #gridCover r z₀ w ρ`
(`encard_inter_closedBall_le`; for `I = ∅` both sides are trivial, otherwise `0 < r` follows from
`hpts`). **`countMeasure_gridPoints_ball_one_le`**: for `r ≤ 1`,
`countMeasure (gridPoints pts I) (D(w,1)) ≤ ofReal (16/r²)`. With
`weightedIntegral_le_of_ball_le` this gives the upper sampling inequality (Carleson) for the
sequence `gridPoints pts I`.

**`tsum_gridSquare_mul_le_weightedIntegral_countMeasure`** and
**`le_tsum_gridSquare_mul_weightedIntegral_countMeasure`**: §10 with `G = ofReal ∘ F` and
`weightedIntegral_countMeasure` (M01):

`δ ∑_{γ ∈ Γ} F(γ) ≤ ∑'_{jk} μ(s_{jk}) F(pts j k) ≤ C ∑_{γ ∈ Γ} F(γ)`, `Γ = gridPoints pts I`,

the first inequality when `δ ≤ μ(s_{jk})` on `I`, the second when `μ(s_{jk}) ≤ C` on `I` and
`μ(s_{jk}) = 0` off `I`. This is "the sequence `Γ` made out of the centers of the squares where
`μ₁` has mass is a sampling sequence if and only if `μ₁*` is a sampling measure" (p. 565), in
quantitative form.

## 15. How the later modules use M04 (recipes)

**M05, `lightUnion`.** `lightUnion μ ε = ⋃_k gridUnion ((1/2)^k) 0 I_k` with
`I_k = {jl | μ (gridSquare ((1/2)^k) 0 jl.1 jl.2) < ofReal (ε (1/8)^k)}`. Measurable by
`measurableSet_gridUnion` (or directly). For the mass: `ball w 1 ⊆ closedBall w 1`,
`measure_gridUnion_inter_closedBall_le` (with `δ = ofReal (ε (1/8)^k)`, hypothesis from `<`) and
`card_gridCover_dyadic_le` give `μ(gridUnion … I_k ∩ D(w,1)) ≤ 9 · 4^k · ofReal (ε 8^{-k})`;
sum over `k`: `18 ε`. For `exists_le_measure_ball_of_notMem_lightUnion`: if `z ∉ lightUnion` then
for every `k` the square of level `k` containing `z` (index `gridIndex ((1/2)^k) 0 z`,
`mem_gridSquare_gridIndex`) has mass `≥ ε 8^{-k}` and is contained in `D̄(z, √2 2^{-k})`
(`gridSquare_subset_closedBall`), which is inside `D(z, η)` for `k` large.

**M06, necessity of (b).** `μ' = μ.restrict (lightUnion μ ε)ᶜ`, grid of side `σ ≤ √2/4`,
`I = {jk | (s_{jk} \ lightUnion μ ε).Nonempty}`, `pts j k` a point of `s_{jk} \ lightUnion` for
`(j,k) ∈ I` (arbitrary otherwise). If `μ'(s_{jk}) ≠ 0` then `(j,k) ∈ I`, so
`dist z (pts j k) ≤ √2 σ ≤ 1/2` on `s_{jk}` (`dist_le_of_mem_gridSquare`):
`weightedIntegral_discretization` (a) applies to `μ'` (with `C` the bound for `μ`, as
`μ' ≤ μ`). Then `tsum_gridSquare_mul_le_weightedIntegral_countMeasure` (`μ'(s_{jk}) = 0` off `I`;
`μ'(s_{jk}) ≤ μ(s_{jk}) ≤ C` by `measure_gridSquare_le_of_ball_le`) bounds the sum by
`C ∑_{Γ₀} F`, `Γ₀ = gridPoints pts I`; `countMeasure_gridPoints_ball_one_le` and
`weightedIntegral_le_of_ball_le` give the upper inequality for `Γ₀`.

**M08, necessity of (1).** `I = heavySet μ r z₀ δ`, `μ₁ = μ.restrict (gridUnion r z₀ I)`,
`μ₂ = μ.restrict (gridUnion r z₀ Iᶜ)`, `pts = gridCenter r z₀`, `ρ = (√2/2) r`:
`weightedIntegral_restrict_gridUnion_add_compl` (splitting);
`weightedIntegral_restrict_gridUnion_le` for `Iᶜ` with `δ` replaced by `ofReal δ`
(`notMem_heavySet` gives `<`, hence `≤`); `weightedIntegral_discretization` (a) for `μ₁`
(`dist_gridCenter_le`); `heavy_weight_bounds` and
`tsum_gridSquare_mul_le_weightedIntegral_countMeasure` (`hI` from
`restrict_gridUnion_gridSquare_of_notMem`); `countMeasure_gridPoints_ball_one_le`. The sequence
is `Γ = gridPoints (gridCenter r z₀) (heavySet μ r z₀ δ)` and
`encard_gridPoints_inter_bigSquare` identifies `#(Γ ∩ S)` with `heavyCount`;
`volume_bigSquare`, `measurableSet_bigSquare`, `bigSquare_eq`, `ball_subset_bigSquare`,
`dist_le_of_mem_bigSquare` serve the comparison of discs and big squares. Only the upper bound
`μ₁(s) ≤ C` of the weights is needed for "`μ` sampling ⟹ `Γ` sampling"; the lower bound
`δ ≤ μ₁(s)` is what the paper uses in the converse (flawed, N-01) direction.

**M09.** `mem_gridSquare_add_vertex`, `gridSquare_add_lattice` for the translates of the grid;
`heavyCount_eq_sum`, `mem_heavySet` for `n_t(S_t)`; `encard_inter_closedBall_le` for counting
separated points.

**M10.** `measure_bigSquare (volume.restrict E)`, `volume_gridSquare`, `volume_bigSquare`,
`heavyCount_eq_sum` for the Corollary.

## 16. Lean statements

Verbatim from the scaffold. Both files start with the copyright header, the imports
(`Grid.lean`: `import SamplingMeasures.Defs`; `Discretization.lean`:
`import SamplingMeasures.Carleson`, `import SamplingMeasures.Grid`), a module docstring,
`open MeasureTheory Metric Set Filter`, `open scoped ENNReal NNReal Topology`,
`noncomputable section`, `namespace SM`.

### 16.1. `SamplingMeasures/Grid.lean`

<!-- BEGIN LEAN:Grid -->
```lean
variable {r : ℝ} {z₀ : ℂ} {j k : ℤ}

/-! ## Membership and the index map -/

theorem mem_gridSquare_iff {z : ℂ} :
    z ∈ gridSquare r z₀ j k ↔ r * j ≤ (z - z₀).re ∧ (z - z₀).re < r * (j + 1) ∧
      r * k ≤ (z - z₀).im ∧ (z - z₀).im < r * (k + 1)

/-- A square of the grid of side `r` is empty unless `0 < r`. -/
theorem pos_of_mem_gridSquare {z : ℂ} (hz : z ∈ gridSquare r z₀ j k) : 0 < r

/-- For `r ≤ 0` the squares are empty. -/
theorem gridSquare_eq_empty_of_nonpos (hr : r ≤ 0) (z₀ : ℂ) (j k : ℤ) :
    gridSquare r z₀ j k = ∅

/-- Membership in a square in terms of integer parts. -/
theorem mem_gridSquare_iff_floor (hr : 0 < r) {z : ℂ} :
    z ∈ gridSquare r z₀ j k ↔ ⌊(z - z₀).re / r⌋ = j ∧ ⌊(z - z₀).im / r⌋ = k

/-- The index `(j, k)` of the square of the grid of side `r` and vertex `z₀` that contains `z`
(for `0 < r`): `j = ⌊Re (z - z₀) / r⌋`, `k = ⌊Im (z - z₀) / r⌋`. -/
def gridIndex (r : ℝ) (z₀ z : ℂ) : ℤ × ℤ :=
  (⌊(z - z₀).re / r⌋, ⌊(z - z₀).im / r⌋)

/-- `z` belongs to exactly one square of the grid, the one of index `gridIndex r z₀ z`. -/
theorem mem_gridSquare_iff_gridIndex (hr : 0 < r) {z : ℂ} :
    z ∈ gridSquare r z₀ j k ↔ gridIndex r z₀ z = (j, k)

theorem mem_gridSquare_gridIndex (hr : 0 < r) (z₀ z : ℂ) :
    z ∈ gridSquare r z₀ (gridIndex r z₀ z).1 (gridIndex r z₀ z).2

/-- The index of a square is determined by any of its points. -/
theorem eq_of_mem_gridSquare {j' k' : ℤ} {z : ℂ} (hz : z ∈ gridSquare r z₀ j k)
    (hz' : z ∈ gridSquare r z₀ j' k') : (j, k) = (j', k')

/-- Translating the vertex of the grid by `t` translates the squares by `t`. -/
theorem mem_gridSquare_add_vertex {t z : ℂ} :
    z ∈ gridSquare r (z₀ + t) j k ↔ z - t ∈ gridSquare r z₀ j k

/-- Translating the vertex of the grid by a point of the lattice `r (ℤ + i ℤ)` gives the same
grid, with shifted indices. -/
theorem gridSquare_add_lattice (r : ℝ) (z₀ : ℂ) (a b j k : ℤ) :
    gridSquare r (z₀ + ⟨r * a, r * b⟩) j k = gridSquare r z₀ (j + a) (k + b)

/-! ## Measurability, disjointness, covering -/

theorem measurableSet_gridSquare (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    MeasurableSet (gridSquare r z₀ j k)

/-- Two squares of the same grid with different indices are disjoint. -/
theorem gridSquare_disjoint {j' k' : ℤ} (h : (j, k) ≠ (j', k')) :
    Disjoint (gridSquare r z₀ j k) (gridSquare r z₀ j' k')

/-- The squares of a grid are pairwise disjoint. -/
theorem pairwise_disjoint_gridSquare (r : ℝ) (z₀ : ℂ) :
    Pairwise (Function.onFun Disjoint fun jk : ℤ × ℤ ↦ gridSquare r z₀ jk.1 jk.2)

/-- The squares of a grid of side `r > 0` cover the plane. -/
theorem iUnion_gridSquare (hr : 0 < r) (z₀ : ℂ) :
    ⋃ jk : ℤ × ℤ, gridSquare r z₀ jk.1 jk.2 = univ

/-! ## Metric facts -/

/-- Two points of a square of side `r` are at distance at most `√2 r`. -/
theorem dist_le_of_mem_gridSquare {z w : ℂ} (hz : z ∈ gridSquare r z₀ j k)
    (hw : w ∈ gridSquare r z₀ j k) : dist z w ≤ √2 * r

/-- A square of side `r` is contained in the closed disc of radius `√2 r` centred at any of its
points. -/
theorem gridSquare_subset_closedBall {z : ℂ} (hz : z ∈ gridSquare r z₀ j k) :
    gridSquare r z₀ j k ⊆ closedBall z (√2 * r)

/-- A square that meets `ball w ρ` is contained in `ball w (ρ + √2 r)`. -/
theorem gridSquare_subset_ball_of_nonempty_inter {w : ℂ} {ρ : ℝ}
    (h : (gridSquare r z₀ j k ∩ ball w ρ).Nonempty) :
    gridSquare r z₀ j k ⊆ ball w (ρ + √2 * r)

/-- A square that meets `ball w (ρ - √2 r)` is contained in `ball w ρ`. -/
theorem gridSquare_subset_ball_of_nonempty_inter_sub {w : ℂ} {ρ : ℝ}
    (h : (gridSquare r z₀ j k ∩ ball w (ρ - √2 * r)).Nonempty) :
    gridSquare r z₀ j k ⊆ ball w ρ

/-- The centre `z₀ + r ((j + 1/2) + (k + 1/2) i)` of the square `gridSquare r z₀ j k`. -/
def gridCenter (r : ℝ) (z₀ : ℂ) (j k : ℤ) : ℂ :=
  z₀ + ⟨r * (j + 1 / 2), r * (k + 1 / 2)⟩

theorem gridCenter_sub_re (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    (gridCenter r z₀ j k - z₀).re = r * (j + 1 / 2)

theorem gridCenter_sub_im (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    (gridCenter r z₀ j k - z₀).im = r * (k + 1 / 2)

theorem gridCenter_mem_gridSquare (hr : 0 < r) (z₀ : ℂ) (j k : ℤ) :
    gridCenter r z₀ j k ∈ gridSquare r z₀ j k

/-- Every point of a square of side `r` is at distance at most `(√2 / 2) r` from its centre. -/
theorem dist_gridCenter_le {z : ℂ} (hz : z ∈ gridSquare r z₀ j k) :
    dist z (gridCenter r z₀ j k) ≤ √2 / 2 * r

/-- A square of side `r ≤ 1` is contained in the unit disc centred at its centre. -/
theorem gridSquare_subset_ball_gridCenter (hr1 : r ≤ 1) (z₀ : ℂ) (j k : ℤ) :
    gridSquare r z₀ j k ⊆ ball (gridCenter r z₀ j k) 1

/-! ## Volumes -/

/-- The area of a half-open rectangle. -/
theorem volume_rect (a b c d : ℝ) :
    volume {z : ℂ | a ≤ z.re ∧ z.re < b ∧ c ≤ z.im ∧ z.im < d} =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c)

/-- The area of a half-open rectangle, in coordinates centred at `z₀`. -/
theorem volume_rect_sub (z₀ : ℂ) (a b c d : ℝ) :
    volume {z : ℂ | a ≤ (z - z₀).re ∧ (z - z₀).re < b ∧ c ≤ (z - z₀).im ∧ (z - z₀).im < d} =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c)

/-- The area of a square of the grid of side `r` (for every real `r`; it is `0` if `r ≤ 0`). -/
theorem volume_gridSquare' (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    volume (gridSquare r z₀ j k) = ENNReal.ofReal r ^ 2

/-- The area of a square of the grid of side `r` is `r²`. -/
theorem volume_gridSquare (hr : 0 ≤ r) (z₀ : ℂ) (j k : ℤ) :
    volume (gridSquare r z₀ j k) = ENNReal.ofReal (r ^ 2)

/-! ## Big squares -/

theorem mem_bigSquare_iff {N : ℕ} {z : ℂ} :
    z ∈ bigSquare r z₀ N j k ↔ ∃ a < N, ∃ b < N, z ∈ gridSquare r z₀ (j + a) (k + b)

theorem gridSquare_subset_bigSquare {N a b : ℕ} (ha : a < N) (hb : b < N) (r : ℝ) (z₀ : ℂ)
    (j k : ℤ) : gridSquare r z₀ (j + a) (k + b) ⊆ bigSquare r z₀ N j k

/-- Membership in a big square in terms of the index map. -/
theorem mem_bigSquare_iff_gridIndex (hr : 0 < r) {N : ℕ} {z : ℂ} :
    z ∈ bigSquare r z₀ N j k ↔
      (j ≤ (gridIndex r z₀ z).1 ∧ (gridIndex r z₀ z).1 < j + N) ∧
        k ≤ (gridIndex r z₀ z).2 ∧ (gridIndex r z₀ z).2 < k + N

/-- `bigSquare r z₀ N j k` is the half-open square of side `N r` with lower left corner
`z₀ + r (j + k i)`. -/
theorem bigSquare_eq (r : ℝ) (z₀ : ℂ) (N : ℕ) (j k : ℤ) :
    bigSquare r z₀ N j k = {z | r * j ≤ (z - z₀).re ∧ (z - z₀).re < r * (j + N) ∧
      r * k ≤ (z - z₀).im ∧ (z - z₀).im < r * (k + N)}

theorem measurableSet_bigSquare (r : ℝ) (z₀ : ℂ) (N : ℕ) (j k : ℤ) :
    MeasurableSet (bigSquare r z₀ N j k)

/-- The area of a big square made out of `N²` squares of side `r` is `(N r)²`. -/
theorem volume_bigSquare (hr : 0 ≤ r) (z₀ : ℂ) (N : ℕ) (j k : ℤ) :
    volume (bigSquare r z₀ N j k) = ENNReal.ofReal ((N * r) ^ 2)

/-- Two points of a big square of side `N r` are at distance at most `√2 N r`. -/
theorem dist_le_of_mem_bigSquare {N : ℕ} {z w : ℂ} (hz : z ∈ bigSquare r z₀ N j k)
    (hw : w ∈ bigSquare r z₀ N j k) : dist z w ≤ √2 * (N * r)

/-- The disc of radius `N r / 2` centred at the centre `z₀ + r ((j + N/2) + (k + N/2) i)` of a
big square is contained in it. -/
theorem ball_subset_bigSquare (r : ℝ) (z₀ : ℂ) (N : ℕ) (j k : ℤ) :
    ball (z₀ + ⟨r * (j + N / 2), r * (k + N / 2)⟩) (N * r / 2) ⊆ bigSquare r z₀ N j k

theorem bigSquare_one (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    bigSquare r z₀ 1 j k = gridSquare r z₀ j k

/-- The mass of a big square is the sum of the masses of its little squares. -/
theorem measure_bigSquare (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (N : ℕ) (j k : ℤ) :
    μ (bigSquare r z₀ N j k) =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, μ (gridSquare r z₀ (j + a) (k + b))

/-! ## Refinement of the grid -/

/-- **Refinement.** For `n ≠ 0`, the square of side `r` and index `(j, k)` is the union of the
`n²` squares of side `r / n` (same vertex `z₀`) of indices `(n j + a, n k + b)`,
`0 ≤ a, b < n`. -/
theorem bigSquare_div_eq_gridSquare {n : ℕ} (hn : n ≠ 0) (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    bigSquare (r / n) z₀ n (n * j) (n * k) = gridSquare r z₀ j k

/-- **Refinement**, as a union: the children of the square of index `(j, k)`. -/
theorem gridSquare_eq_biUnion_div {n : ℕ} (hn : n ≠ 0) (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    gridSquare r z₀ j k = ⋃ a ∈ Finset.range n, ⋃ b ∈ Finset.range n,
      gridSquare (r / n) z₀ (n * j + a) (n * k + b)

/-- **Refinement**, for a measure: the mass of a square is the sum of the masses of its `n²`
children. -/
theorem measure_gridSquare_eq_sum_div (μ : Measure ℂ) {n : ℕ} (hn : n ≠ 0) (r : ℝ) (z₀ : ℂ)
    (j k : ℤ) :
    μ (gridSquare r z₀ j k) = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      μ (gridSquare (r / n) z₀ (n * j + a) (n * k + b))

/-- **Refinement**, from a child to its parent: the square of side `r / n` and index `(j, k)` is
contained in the square of side `r` and index `(j / n, k / n)` (integer division rounding down,
that is `⌊j / n⌋`, `⌊k / n⌋`). -/
theorem gridSquare_div_subset {n : ℕ} (hn : n ≠ 0) (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    gridSquare (r / n) z₀ j k ⊆ gridSquare r z₀ (j / n) (k / n)

/-- The parent of a square of side `r / n` is unique. -/
theorem gridSquare_div_subset_iff (hr : 0 < r) {n : ℕ} (hn : n ≠ 0) (z₀ : ℂ) (j k j' k' : ℤ) :
    gridSquare (r / n) z₀ j k ⊆ gridSquare r z₀ j' k' ↔ (j / n, k / n) = (j', k')

/-- **Dyadic refinement**: a square of side `r` is the union of four squares of side `r / 2`. -/
theorem gridSquare_eq_union_half (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    gridSquare r z₀ j k =
      gridSquare (r / 2) z₀ (2 * j) (2 * k) ∪ gridSquare (r / 2) z₀ (2 * j) (2 * k + 1) ∪
        gridSquare (r / 2) z₀ (2 * j + 1) (2 * k) ∪
          gridSquare (r / 2) z₀ (2 * j + 1) (2 * k + 1)

/-- **Dyadic refinement**, for a measure. -/
theorem measure_gridSquare_eq_add_half (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    μ (gridSquare r z₀ j k) =
      μ (gridSquare (r / 2) z₀ (2 * j) (2 * k)) + μ (gridSquare (r / 2) z₀ (2 * j) (2 * k + 1)) +
        (μ (gridSquare (r / 2) z₀ (2 * j + 1) (2 * k)) +
          μ (gridSquare (r / 2) z₀ (2 * j + 1) (2 * k + 1)))

/-- **Dyadic refinement**, from a child to its parent. -/
theorem gridSquare_half_subset (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    gridSquare (r / 2) z₀ j k ⊆ gridSquare r z₀ (j / 2) (k / 2)

/-! ## The squares that meet a disc -/

/-- A finite set of indices that contains the index of every square of the grid of side `r`
meeting `closedBall w ρ` (see `mem_gridCover_of_nonempty_inter`); it has at most
`(2ρ / r + 2)²` elements (`card_gridCover_le`). -/
def gridCover (r : ℝ) (z₀ w : ℂ) (ρ : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc ⌊((w - z₀).re - ρ) / r⌋ ⌊((w - z₀).re + ρ) / r⌋ ×ˢ
    Finset.Icc ⌊((w - z₀).im - ρ) / r⌋ ⌊((w - z₀).im + ρ) / r⌋

theorem mem_gridCover_of_mem {z w : ℂ} {ρ : ℝ} (hz : z ∈ gridSquare r z₀ j k)
    (hzw : dist z w ≤ ρ) : (j, k) ∈ gridCover r z₀ w ρ

/-- The index of a square that meets `closedBall w ρ` belongs to `gridCover r z₀ w ρ`. -/
theorem mem_gridCover_of_nonempty_inter {w : ℂ} {ρ : ℝ}
    (h : (gridSquare r z₀ j k ∩ closedBall w ρ).Nonempty) : (j, k) ∈ gridCover r z₀ w ρ

theorem closedBall_subset_biUnion_gridCover (hr : 0 < r) (z₀ w : ℂ) (ρ : ℝ) :
    closedBall w ρ ⊆ ⋃ jk ∈ gridCover r z₀ w ρ, gridSquare r z₀ jk.1 jk.2

/-- At most `(2ρ / r + 2)²` squares of side `r` meet a closed disc of radius `ρ`. -/
theorem card_gridCover_le (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ) (z₀ w : ℂ) :
    ((gridCover r z₀ w ρ).card : ℝ) ≤ (2 * ρ / r + 2) ^ 2

/-- At most `16 / r²` squares of side `r ≤ 1` meet a closed disc of radius `1`. -/
theorem card_gridCover_one_le (hr : 0 < r) (hr1 : r ≤ 1) (z₀ w : ℂ) :
    ((gridCover r z₀ w 1).card : ℝ) ≤ 16 / r ^ 2

/-- `gridCover r z₀ w ρ` has at most `(⌈2ρ / r⌉ + 1)²` elements: at most that many squares of
side `r` meet a closed disc of radius `ρ` (a sharper form of `card_gridCover_le`, exact when
`2ρ / r` is an integer). -/
theorem card_gridCover_le_ceil (r : ℝ) (z₀ w : ℂ) (ρ : ℝ) :
    (gridCover r z₀ w ρ).card ≤ (⌈2 * ρ / r⌉₊ + 1) ^ 2

/-- At most `9 · 4^k` squares of side `2^{-k}` meet a closed disc of radius `1`. -/
theorem card_gridCover_dyadic_le (k : ℕ) (z₀ w : ℂ) :
    (gridCover ((1 / 2 : ℝ) ^ k) z₀ w 1).card ≤ 9 * 4 ^ k

/-- The mass of a disc is at most the sum of the masses of the squares of `gridCover`. -/
theorem measure_closedBall_le_sum_gridCover (hr : 0 < r) (μ : Measure ℂ) (z₀ w : ℂ) (ρ : ℝ) :
    μ (closedBall w ρ) ≤ ∑ jk ∈ gridCover r z₀ w ρ, μ (gridSquare r z₀ jk.1 jk.2)

/-- If every square of the grid of side `r` has mass `≤ c`, a closed disc has mass at most `c`
times the number of elements of `gridCover`. -/
theorem measure_closedBall_le_card_mul {μ : Measure ℂ} (hr : 0 < r) {c : ℝ≥0∞}
    (h : ∀ j k, μ (gridSquare r z₀ j k) ≤ c) (w : ℂ) (ρ : ℝ) :
    μ (closedBall w ρ) ≤ (gridCover r z₀ w ρ).card * c

/-- If every square of the grid of side `r` has mass `≤ c`, every closed disc of radius `ρ` has
mass `≤ (2ρ / r + 2)² c`. -/
theorem measure_closedBall_le_of_gridSquare_le {μ : Measure ℂ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {c : ℝ≥0∞} (h : ∀ j k, μ (gridSquare r z₀ j k) ≤ c) (w : ℂ) :
    μ (closedBall w ρ) ≤ ENNReal.ofReal ((2 * ρ / r + 2) ^ 2) * c

/-- If every square of the grid of side `r ≤ 1` has mass `≤ c`, every disc of radius `1` has
mass `≤ (16 / r²) c`. -/
theorem measure_ball_one_le_of_gridSquare_le {μ : Measure ℂ} (hr : 0 < r) (hr1 : r ≤ 1)
    {c : ℝ≥0∞} (h : ∀ j k, μ (gridSquare r z₀ j k) ≤ c) (w : ℂ) :
    μ (ball w 1) ≤ ENNReal.ofReal (16 / r ^ 2) * c

/-- If every disc of radius `1` has mass `≤ C`, every square of side `r ≤ 1` has mass `≤ C`. -/
theorem measure_gridSquare_le_of_ball_le {μ : Measure ℂ} (hr1 : r ≤ 1) {C : ℝ≥0∞}
    (hC : ∀ z : ℂ, μ (ball z 1) ≤ C) (z₀ : ℂ) (j k : ℤ) : μ (gridSquare r z₀ j k) ≤ C

/-- A set with at most one point in each square of the grid has at most `#(gridCover r z₀ w ρ)`
points in `closedBall w ρ`. -/
theorem encard_inter_closedBall_le (hr : 0 < r) {Γ : Set ℂ}
    (hΓ : ∀ j k, (Γ ∩ gridSquare r z₀ j k).Subsingleton) (w : ℂ) (ρ : ℝ) :
    (Γ ∩ closedBall w ρ).encard ≤ (gridCover r z₀ w ρ).card

/-! ## Integrals and masses as sums over the squares -/

/-- `∫ G dμ = ∑_s ∫_s G dμ`, the sum over the squares `s` of a grid of side `r > 0`. -/
theorem lintegral_eq_tsum_gridSquare (hr : 0 < r) (z₀ : ℂ) (μ : Measure ℂ) (G : ℂ → ℝ≥0∞) :
    ∫⁻ z, G z ∂μ = ∑' jk : ℤ × ℤ, ∫⁻ z in gridSquare r z₀ jk.1 jk.2, G z ∂μ

/-- `μ(A) = ∑_s μ(s ∩ A)`, the sum over the squares `s` of a grid of side `r > 0` (`A` is any
set). -/
theorem measure_eq_tsum_gridSquare (hr : 0 < r) (z₀ : ℂ) (μ : Measure ℂ) (A : Set ℂ) :
    μ A = ∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2 ∩ A)

/-! ## Unions of squares -/

/-- The union of the squares of the grid with index in `I`. -/
def gridUnion (r : ℝ) (z₀ : ℂ) (I : Set (ℤ × ℤ)) : Set ℂ :=
  ⋃ jk ∈ I, gridSquare r z₀ jk.1 jk.2

theorem measurableSet_gridUnion (r : ℝ) (z₀ : ℂ) (I : Set (ℤ × ℤ)) :
    MeasurableSet (gridUnion r z₀ I)

/-- For `r ≤ 0` every union of squares is empty. -/
theorem gridUnion_eq_empty_of_nonpos (hr : r ≤ 0) (z₀ : ℂ) (I : Set (ℤ × ℤ)) :
    gridUnion r z₀ I = ∅

theorem mem_gridUnion_iff (hr : 0 < r) {I : Set (ℤ × ℤ)} {z : ℂ} :
    z ∈ gridUnion r z₀ I ↔ gridIndex r z₀ z ∈ I

/-- The complement of a union of squares is the union of the other squares. -/
theorem compl_gridUnion (hr : 0 < r) (z₀ : ℂ) (I : Set (ℤ × ℤ)) :
    (gridUnion r z₀ I)ᶜ = gridUnion r z₀ Iᶜ

theorem gridSquare_subset_gridUnion {I : Set (ℤ × ℤ)} (h : (j, k) ∈ I) :
    gridSquare r z₀ j k ⊆ gridUnion r z₀ I

theorem disjoint_gridSquare_gridUnion {I : Set (ℤ × ℤ)} (h : (j, k) ∉ I) :
    Disjoint (gridSquare r z₀ j k) (gridUnion r z₀ I)

/-- The restriction of `μ` to a union of squares gives a square of the union its `μ`-mass. -/
theorem restrict_gridUnion_gridSquare_of_mem (μ : Measure ℂ) {I : Set (ℤ × ℤ)}
    (h : (j, k) ∈ I) :
    μ.restrict (gridUnion r z₀ I) (gridSquare r z₀ j k) = μ (gridSquare r z₀ j k)

/-- The restriction of `μ` to a union of squares gives no mass to the other squares. -/
theorem restrict_gridUnion_gridSquare_of_notMem (μ : Measure ℂ) {I : Set (ℤ × ℤ)}
    (h : (j, k) ∉ I) : μ.restrict (gridUnion r z₀ I) (gridSquare r z₀ j k) = 0

/-! ## Points chosen in the squares -/

/-- The set of the points `pts j k`, `(j, k) ∈ I`. -/
def gridPoints (pts : ℤ → ℤ → ℂ) (I : Set (ℤ × ℤ)) : Set ℂ :=
  (fun jk : ℤ × ℤ ↦ pts jk.1 jk.2) '' I

/-- Points chosen in different squares are different. -/
theorem injOn_gridPoints {pts : ℤ → ℤ → ℂ} {I : Set (ℤ × ℤ)}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) :
    InjOn (fun jk : ℤ × ℤ ↦ pts jk.1 jk.2) I

/-- A set of points chosen one in each square has at most one point in each square. -/
theorem gridPoints_inter_gridSquare_subsingleton {pts : ℤ → ℤ → ℂ} {I : Set (ℤ × ℤ)}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) (j k : ℤ) :
    (gridPoints pts I ∩ gridSquare r z₀ j k).Subsingleton

/-- Comparison of a discretized sum with the sum over the chosen points, from above: if the
squares outside `I` have no mass and those of `I` have mass `≤ C`, then
`∑_s μ(s) G(p_s) ≤ C ∑_{s ∈ I} G(p_s)`. -/
theorem tsum_gridSquare_mul_le {μ : Measure ℂ} {I : Set (ℤ × ℤ)} {pts : ℤ → ℤ → ℂ}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2)
    (hI : ∀ jk ∉ I, μ (gridSquare r z₀ jk.1 jk.2) = 0) {C : ℝ≥0∞}
    (hC : ∀ jk ∈ I, μ (gridSquare r z₀ jk.1 jk.2) ≤ C) (G : ℂ → ℝ≥0∞) :
    ∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2) ≤
      C * ∑' γ : gridPoints pts I, G γ

/-- Comparison of a discretized sum with the sum over the chosen points, from below: if the
squares of `I` have mass `≥ δ`, then `δ ∑_{s ∈ I} G(p_s) ≤ ∑_s μ(s) G(p_s)`. -/
theorem le_tsum_gridSquare_mul {μ : Measure ℂ} {I : Set (ℤ × ℤ)} {pts : ℤ → ℤ → ℂ}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) {δ : ℝ≥0∞}
    (hδ : ∀ jk ∈ I, δ ≤ μ (gridSquare r z₀ jk.1 jk.2)) (G : ℂ → ℝ≥0∞) :
    δ * ∑' γ : gridPoints pts I, G γ ≤
      ∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2)

/-! ## Heavy squares and `heavyCount` -/

/-- The indices of the *heavy* squares of the grid: those of `μ`-mass at least `δ`. -/
def heavySet (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) : Set (ℤ × ℤ) :=
  {jk | ENNReal.ofReal δ ≤ μ (gridSquare r z₀ jk.1 jk.2)}

theorem mem_heavySet {μ : Measure ℂ} {δ : ℝ} :
    (j, k) ∈ heavySet μ r z₀ δ ↔ ENNReal.ofReal δ ≤ μ (gridSquare r z₀ j k)

theorem notMem_heavySet {μ : Measure ℂ} {δ : ℝ} :
    (j, k) ∉ heavySet μ r z₀ δ ↔ μ (gridSquare r z₀ j k) < ENNReal.ofReal δ

/-- `n(S) ≤ N²`. -/
theorem heavyCount_le (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) (N : ℕ) (j k : ℤ) :
    heavyCount μ r z₀ δ N j k ≤ N ^ 2

open Classical in
/-- `n(S)` as a double sum of indicators of heavy squares. -/
theorem heavyCount_eq_sum (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) (N : ℕ) (j k : ℤ) :
    heavyCount μ r z₀ δ N j k = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      if ENNReal.ofReal δ ≤ μ (gridSquare r z₀ (j + a) (k + b)) then 1 else 0

open Classical in
/-- For `N = 1` the big square is a little square and `n(S) ∈ {0, 1}`. -/
theorem heavyCount_one (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) (j k : ℤ) :
    heavyCount μ r z₀ δ 1 j k = if ENNReal.ofReal δ ≤ μ (gridSquare r z₀ j k) then 1 else 0

/-- Splitting a sum over `range (n * N)` into `n` blocks of length `N`. -/
theorem sum_range_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n N : ℕ) :
    ∑ i ∈ Finset.range (n * N), f i =
      ∑ a ∈ Finset.range n, ∑ c ∈ Finset.range N, f (a * N + c)

/-- Splitting a double sum over `range (n * N) × range (n * N)` into `n²` blocks. -/
theorem sum_range_mul_sum_range_mul {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) (n N : ℕ) :
    ∑ i ∈ Finset.range (n * N), ∑ i' ∈ Finset.range (n * N), g i i' =
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range N, ∑ d ∈ Finset.range N,
        g (a * N + c) (b * N + d)

/-- **Additivity over blocks**: the big square of `(n N)²` little squares is made of `n²` big
squares of `N²` little squares, and `n(S)` adds up. -/
theorem heavyCount_mul (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) (n N : ℕ) (j k : ℤ) :
    heavyCount μ r z₀ δ (n * N) j k = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      heavyCount μ r z₀ δ N (j + a * N) (k + b * N)

/-- **Additivity over blocks** for the mass of big squares. -/
theorem measure_bigSquare_mul (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (n N : ℕ) (j k : ℤ) :
    μ (bigSquare r z₀ (n * N) j k) = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      μ (bigSquare r z₀ N (j + a * N) (k + b * N))

/-- **`n(S)` as a number of heavy squares**: the number of heavy indices in the block
`[j, j + N) × [k, k + N)`. -/
theorem heavyCount_eq_encard (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) (N : ℕ) (j k : ℤ) :
    (heavyCount μ r z₀ δ N j k : ℕ∞) =
      (heavySet μ r z₀ δ ∩ (Ico j (j + N) ×ˢ Ico k (k + N))).encard

/-- **`n(S)` as a number of points.** If a point `pts j k` is chosen in every heavy square, then
`n(S)` is the number of chosen points in the big square `S`. -/
theorem encard_gridPoints_inter_bigSquare {μ : Measure ℂ} {δ : ℝ} {pts : ℤ → ℤ → ℂ}
    (hpts : ∀ jk ∈ heavySet μ r z₀ δ, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) (N : ℕ)
    (j k : ℤ) :
    (gridPoints pts (heavySet μ r z₀ δ) ∩ bigSquare r z₀ N j k).encard =
      heavyCount μ r z₀ δ N j k
```
<!-- END LEAN:Grid -->

### 16.2. `SamplingMeasures/Discretization.lean`

<!-- BEGIN LEAN:Discretization -->
```lean
variable {r : ℝ} {z₀ : ℂ}

/-! ## The discretization inequality -/

/-- `a ≤ b + |a - b|` in `ℝ≥0∞`: if `ofReal |a - b| ≤ E` then `ofReal a ≤ ofReal b + E`. -/
theorem ofReal_le_add_of_abs_sub_le {a b : ℝ} {E : ℝ≥0∞} (h : ENNReal.ofReal |a - b| ≤ E) :
    ENNReal.ofReal a ≤ ENNReal.ofReal b + E

/-- **Abstract discretization.** Let `G` be measurable and suppose that on every square `s` of
the grid with `μ(s) ≠ 0` the function `G` differs from its value at the point `p_s` by at most
`c H`.  Then `∫ G dμ` and `∑_s μ(s) G(p_s)` differ by at most `c ∫ H dμ`. -/
theorem lintegral_discretization {μ : Measure ℂ} (hr : 0 < r) {pts : ℤ → ℤ → ℂ}
    {G H : ℂ → ℝ≥0∞} (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ j k, μ (gridSquare r z₀ j k) ≠ 0 → ∀ z ∈ gridSquare r z₀ j k,
      G z ≤ G (pts j k) + c * H z ∧ G (pts j k) ≤ G z + c * H z) :
    (∫⁻ z, G z ∂μ ≤
        (∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2)) + c * ∫⁻ z, H z ∂μ) ∧
      ((∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2)) ≤
        (∫⁻ z, G z ∂μ) + c * ∫⁻ z, H z ∂μ)

/-- **Discretization on a grid** (pp. 564–565), general form.  Let `μ(D(z,1)) ≤ C` for all `z`
(`C = ∞` allowed), `r > 0`, `ρ ≤ 1/2`, and let `pts j k` be a point at distance `≤ ρ` from every
point of the square of index `(j, k)`, for every square of positive mass (for the other squares
`pts j k` is arbitrary).  Then, for every entire `f`,
`∫ |f|^p e^{-pφ} dμ` and `∑_s μ(s) |f(p_s)|^p e^{-pφ(p_s)}` differ by at most `K C ρ ‖f‖^p`, with
`K` depending only on `M` and `p`. -/
theorem weightedIntegral_discretization (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ (μ : Measure ℂ) (C : ℝ≥0∞), (∀ z : ℂ, μ (ball z 1) ≤ C) →
      ∀ (r : ℝ) (z₀ : ℂ), 0 < r → ∀ (ρ : ℝ), ρ ≤ 1 / 2 → ∀ pts : ℤ → ℤ → ℂ,
        (∀ j k, μ (gridSquare r z₀ j k) ≠ 0 →
          ∀ z ∈ gridSquare r z₀ j k, dist z (pts j k) ≤ ρ) →
        ∀ f : ℂ → ℂ, Differentiable ℂ f →
          (weightedIntegral φ p μ f ≤
              (∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) *
                ENNReal.ofReal (‖f (pts jk.1 jk.2)‖ ^ p * Real.exp (-p * φ (pts jk.1 jk.2)))) +
              K * C * ENNReal.ofReal ρ * weightedIntegral φ p volume f) ∧
          ((∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) *
                ENNReal.ofReal (‖f (pts jk.1 jk.2)‖ ^ p * Real.exp (-p * φ (pts jk.1 jk.2)))) ≤
              weightedIntegral φ p μ f +
                K * C * ENNReal.ofReal ρ * weightedIntegral φ p volume f)

/-- Discretization on a grid (pp. 564–565): replacing `μ` on each little square by its mass at a
point within distance `1/2` of the square changes `∫ F dμ` by at most `K r' sup μ(D(z,1)) ‖f‖^p`,
where `r'` bounds the distance from the point to the points of the square.  (The special case
of `weightedIntegral_discretization` pinned in `blueprint/README.md`.) -/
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
              weightedIntegral φ p μ f +
                K * C * ENNReal.ofReal ρ * weightedIntegral φ p volume f)

/-! ## Light squares -/

/-- **Light squares, masses, general form.**  If the squares of side `r` with index in `I` have
mass `≤ δ`, then their union meets `closedBall w ρ` in a set of mass at most `δ` times the number
of elements of `gridCover r z₀ w ρ`. -/
theorem measure_gridUnion_inter_closedBall_le {μ : Measure ℂ} {I : Set (ℤ × ℤ)}
    {δ : ℝ≥0∞} (hI : ∀ jk ∈ I, μ (gridSquare r z₀ jk.1 jk.2) ≤ δ) (w : ℂ) (ρ : ℝ) :
    μ (gridUnion r z₀ I ∩ closedBall w ρ) ≤ (gridCover r z₀ w ρ).card * δ

/-- **Light squares, masses** (p. 564).  If the squares of side `r ≤ 1` with index in `I` have
mass `≤ δ`, then their union meets every unit disc in a set of mass `≤ (16 / r²) δ`. -/
theorem measure_gridUnion_inter_ball_le {μ : Measure ℂ} (hr1 : r ≤ 1)
    {I : Set (ℤ × ℤ)} {δ : ℝ≥0∞} (hI : ∀ jk ∈ I, μ (gridSquare r z₀ jk.1 jk.2) ≤ δ) (z : ℂ) :
    μ (gridUnion r z₀ I ∩ ball z 1) ≤ ENNReal.ofReal (16 / r ^ 2) * δ

/-- **Light squares, Carleson inequality** (p. 564): the restriction of `μ` to a union of squares
of side `r ≤ 1` and mass `≤ δ` is a Carleson measure with constant `K (16 / r²) δ`, where `K`
depends only on `M` and `p`. -/
theorem weightedIntegral_restrict_gridUnion_le (M p : ℝ) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ ν m M →
      ∀ (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ), r ≤ 1 → ∀ (I : Set (ℤ × ℤ)) (δ : ℝ≥0∞),
        (∀ jk ∈ I, μ (gridSquare r z₀ jk.1 jk.2) ≤ δ) →
        ∀ f : ℂ → ℂ, Differentiable ℂ f →
          weightedIntegral φ p (μ.restrict (gridUnion r z₀ I)) f ≤
            K * (ENNReal.ofReal (16 / r ^ 2) * δ) * weightedIntegral φ p volume f

/-- Splitting `∫ |f|^p e^{-pφ} dμ` into the parts over a union of squares and over the union of
the other squares (`μ = μ₁ + μ₂`, p. 564). -/
theorem weightedIntegral_restrict_gridUnion_add_compl (hr : 0 < r) (φ : ℂ → ℝ) (p : ℝ)
    (μ : Measure ℂ) (z₀ : ℂ) (I : Set (ℤ × ℤ)) (f : ℂ → ℂ) :
    weightedIntegral φ p (μ.restrict (gridUnion r z₀ I)) f +
        weightedIntegral φ p (μ.restrict (gridUnion r z₀ Iᶜ)) f =
      weightedIntegral φ p μ f

/-! ## Heavy squares and the sequence of the chosen points -/

/-- **Weights on the heavy squares** (p. 565).  Let `μ(D(z,1)) ≤ C` and `r ≤ 1`.  For the
restriction `μ₁` of `μ` to the union of the heavy squares (mass `≥ δ`) of the grid, every heavy
square `s` has `δ ≤ μ₁(s) ≤ C`. -/
theorem heavy_weight_bounds {μ : Measure ℂ} (hr1 : r ≤ 1) {C : ℝ≥0∞}
    (hC : ∀ z : ℂ, μ (ball z 1) ≤ C) (z₀ : ℂ) (δ : ℝ) {j k : ℤ}
    (h : (j, k) ∈ heavySet μ r z₀ δ) :
    ENNReal.ofReal δ ≤ μ.restrict (gridUnion r z₀ (heavySet μ r z₀ δ)) (gridSquare r z₀ j k) ∧
      μ.restrict (gridUnion r z₀ (heavySet μ r z₀ δ)) (gridSquare r z₀ j k) ≤ C

/-- The mass given by `∑_{γ ∈ Γ} δ_γ` to a measurable set `A` is the number of points of `Γ` in
`A`. -/
theorem countMeasure_apply (Γ : Set ℂ) {A : Set ℂ} (hA : MeasurableSet A) :
    countMeasure Γ A = (Γ ∩ A).encard

/-- A set of points chosen one in each square of side `r` (for the squares with index in `I`)
has at most `#(gridCover r z₀ w ρ)` points in `closedBall w ρ`. -/
theorem countMeasure_gridPoints_closedBall_le {I : Set (ℤ × ℤ)} {pts : ℤ → ℤ → ℂ}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) (w : ℂ) (ρ : ℝ) :
    countMeasure (gridPoints pts I) (closedBall w ρ) ≤ (gridCover r z₀ w ρ).card

/-- A set of points chosen one in each square of side `r ≤ 1` has at most `16 / r²` points in
every unit disc. -/
theorem countMeasure_gridPoints_ball_one_le (hr1 : r ≤ 1) {I : Set (ℤ × ℤ)}
    {pts : ℤ → ℤ → ℂ} (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) (w : ℂ) :
    countMeasure (gridPoints pts I) (ball w 1) ≤ ENNReal.ofReal (16 / r ^ 2)

/-- **The discretized measure and the sequence of the chosen points, upper bound** (p. 565).
If the squares outside `I` have no `μ`-mass, those of `I` have mass `≤ C`, and `pts j k` lies in
the square of index `(j, k)` for `(j, k) ∈ I`, then
`∑_s μ(s) |f(p_s)|^p e^{-pφ(p_s)} ≤ C ∑_{γ ∈ Γ} |f(γ)|^p e^{-pφ(γ)}`, `Γ = {p_s : s ∈ I}`. -/
theorem tsum_gridSquare_mul_le_weightedIntegral_countMeasure {μ : Measure ℂ}
    {I : Set (ℤ × ℤ)} {pts : ℤ → ℤ → ℂ}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2)
    (hI : ∀ jk ∉ I, μ (gridSquare r z₀ jk.1 jk.2) = 0) {C : ℝ≥0∞}
    (hC : ∀ jk ∈ I, μ (gridSquare r z₀ jk.1 jk.2) ≤ C) (φ : ℂ → ℝ) (p : ℝ) (f : ℂ → ℂ) :
    ∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) *
        ENNReal.ofReal (‖f (pts jk.1 jk.2)‖ ^ p * Real.exp (-p * φ (pts jk.1 jk.2))) ≤
      C * weightedIntegral φ p (countMeasure (gridPoints pts I)) f

/-- **The discretized measure and the sequence of the chosen points, lower bound** (p. 565).
If the squares of `I` have mass `≥ δ` and `pts j k` lies in the square of index `(j, k)` for
`(j, k) ∈ I`, then `δ ∑_{γ ∈ Γ} |f(γ)|^p e^{-pφ(γ)} ≤ ∑_s μ(s) |f(p_s)|^p e^{-pφ(p_s)}`,
`Γ = {p_s : s ∈ I}`. -/
theorem le_tsum_gridSquare_mul_weightedIntegral_countMeasure {μ : Measure ℂ}
    {I : Set (ℤ × ℤ)} {pts : ℤ → ℤ → ℂ}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) {δ : ℝ≥0∞}
    (hδ : ∀ jk ∈ I, δ ≤ μ (gridSquare r z₀ jk.1 jk.2)) (φ : ℂ → ℝ) (p : ℝ) (f : ℂ → ℂ) :
    δ * weightedIntegral φ p (countMeasure (gridPoints pts I)) f ≤
      ∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) *
        ENNReal.ofReal (‖f (pts jk.1 jk.2)‖ ^ p * Real.exp (-p * φ (pts jk.1 jk.2)))
```
<!-- END LEAN:Discretization -->

## 17. NOTEBOOK candidates

**D1 (p. 565, imprecision).** *Printed:* "since for any little square `s` of the grid
`δ < μ₁(s) < C` or `μ₁(s) = 0`". *Correction:* `δ ≤ μ₁(s) ≤ C` or `μ₁(s) = 0`.
*Justification:* the heavy squares are defined by `μ(s) ≥ δ` (p. 561: "such that `μ(s) ≥ δ`";
p. 564: "restricted to the squares `s` such that `μ(s) ≥ δ`"), so `μ₁(s) = δ` occurs (a point
mass `δ` in a square); and `μ₁(s) = μ(s) ≤ C` with equality possible (`μ = C δ_a`). Moreover the
upper bound uses that a square is contained in a disc of radius `1`, i.e. `r < √2` (true in the
context: `r < 1/2`). Formal statement: `SM.heavy_weight_bounds` (`r ≤ 1`). Verified in the PDF
and in the TeX (`$\delta<\mu_1(s)<C$`). Harmless for the argument.

**D2 (p. 564, clarification).** *Printed:* "for any square `s` on the grid we know that
`μ₂(s)/|s| ≤ δ/r²`. Thus if we pick `δ` very small (with respect to `r`) we see that `μ₂` is a
Carleson measure with a Carleson constant that goes to `0` as `δ → 0`", and the display has the
term `𝒪(δ) ∫ F dm`. *Comment:* the step from the masses of the squares to the unit discs is a
count: a unit disc meets at most `(2/r + 2)² ≤ 16/r²` squares (`r ≤ 1`), so
`μ₂(D(z,1)) ≤ 16 δ / r²` and the Carleson constant of `μ₂` is `≤ 16 K δ / r²`, `K = K(M,p)`: the
`𝒪(δ)` is `𝒪(δ/r²)`, with a constant independent of `μ`. To absorb, `δ ≤ c r² / K_μ` where
`K_μ` is the sampling constant of `μ`. Formal statements: `SM.measure_gridUnion_inter_ball_le`,
`SM.weightedIntegral_restrict_gridUnion_le`.

**D3 (pp. 564–565, clarification; complements N-01 and N-04).** In
"`∫ F dμ₁ ≲ ∫ F dμ₁* + ∫ r ∫_{D(z,1)} F dm dμ₁(z) ≲ ∫ F dμ₁* + r ∫ F dm`" the two constants are:
`1` in front of `∫ F dμ₁*` and `K C` in front of `r ∫ F dm`, where `K = K(M,p)` is the constant
of the oscillation estimate and `C = sup_z μ(D(z,1))` (Fubini, as on p. 563); the centres `a_n`
are at distance `≤ r/√2` from the points of `s_n`, so the estimate holds as soon as
`r ≤ √2/2` (the paper asks `r < 1/2`). Precisely:
`|∫ F dμ₁ − ∫ F dμ₁*| ≤ K C (√2/2) r ‖f‖^p` (`SM.weightedIntegral_discretization`). For the
argument to work the oscillation estimate must have the disc centred at the *integration
variable* `z ∈ s_n` (as printed: `∫_{D(z,1)}`), not at `a_n`.

**D4 (p. 565, clarification).** "the sequence `Γ` made out of the centers of the squares where
`μ₁` has mass is a sampling sequence if and only if `μ₁*` is a sampling measure": true, with
`δ ∑_Γ F ≤ ∫ F dμ₁* ≤ C ∑_Γ F` (for `r ≤ 1`); moreover `Γ`, a set of centres of squares of the
grid, is `r`-separated and has at most `16/r²` points in a unit disc. Formal:
`SM.le_tsum_gridSquare_mul_weightedIntegral_countMeasure`,
`SM.tsum_gridSquare_mul_le_weightedIntegral_countMeasure`,
`SM.countMeasure_gridPoints_ball_one_le`.

**D5 (p. 561, clarification).** "We split the plane into a grid of squares of side length `r`":
for the squares to split the plane they are taken half-open, `[rj, r(j+1)) × [rk, r(k+1))`
translated by a vertex `z₀` (`SM.gridSquare`); the big squares `S` are then the half-open squares
of side `N r` with a vertex at a vertex of the grid (`SM.bigSquare_eq`), not only those of a
coarser grid of side `N r`. With closed squares a point mass on an edge would be counted twice.

**D6 (p. 562, remark on refinements; not formalized).** "if this density condition (1) holds for
some `r`, `N`, `δ` it also holds for an arbitrary small `r` (eventually decreasing `δ` and
increasing `N`)". What the geometry gives (`SM.bigSquare_div_eq_gridSquare`,
`SM.measure_gridSquare_eq_sum_div`): for the refinement of side `r/n` *of the same grid*, a
square of side `r` with `μ(s) ≥ δ` contains a square of side `r/n` with mass `≥ δ/n²`, so with
`δ' = δ/n²` the number of heavy fine squares in a union of coarse squares is at least the number
of heavy coarse squares in it. A big square of the fine grid is in general not a union of coarse
squares (its corner is a vertex of the fine grid only); a fine big square of side `L N r`
contains `(L − 1)²` disjoint coarse big squares of side `N r`, and the uncovered part has area
`≤ (2L − 1) N² r²`, so the ratio in (1) is multiplied by a factor
`≥ (1 + M (2L − 1)/(m (L − 1)²))⁻¹`, which tends to `1` as `L → ∞`; this is why `N` has to be
increased (`N' = n L N`, `L` large, using the strict inequality in (1)). So the remark holds for the refinements `r/n` of the given grid; it says nothing about
other grids (N-01, N-02).

## 18. Requests

1. **Interface of the discretization (README §4, M04; for M06 and M08).** Use
   `weightedIntegral_discretization` (§0.2, §12.3): `C : ℝ≥0∞`, `f` entire, points constrained
   only on the squares of positive mass. The pinned `abs_weightedIntegral_sub_tsum_le` is kept
   verbatim as a corollary; README may point to the general form.
2. **Moved hypotheses.** `weightedIntegral_restrict_gridUnion_le`,
   `measure_gridUnion_inter_ball_le`, `measure_gridUnion_inter_closedBall_le`,
   `countMeasure_gridPoints_closedBall_le`, `countMeasure_gridPoints_ball_one_le` have no
   hypothesis `0 < r` (it is not needed: for `r ≤ 0` the unions are empty, and `hpts` on a
   nonempty `I` forces `0 < r`).
3. **Candidates for `Bridge.lean`** (general facts, placed here because M04 needs them):
   `countMeasure_apply` (`Discretization.lean`); the coordinator may move it next to
   `weightedIntegral_countMeasure`.
4. **General lemmas not found in Mathlib** (kept in `Grid.lean`): `sum_range_mul`,
   `sum_range_mul_sum_range_mul`, `volume_rect`, `volume_rect_sub`.
5. **M05**: the constant `18` of `measure_lightUnion_inter_ball_le` is obtained from
   `card_gridCover_dyadic_le` (`9 · 4^k` squares of side `2^{-k}` meet a *closed* unit disc) and
   `measure_gridUnion_inter_closedBall_le`; see §15.
6. No change of `Defs.lean` is requested. A remark: `heavyCount` and `DensityCondition` are
   stated for every real `r` and `δ`; for `r ≤ 0` all squares are empty, `heavyCount` is `0` when
   `δ > 0` and `N²` when `δ ≤ 0` (`ofReal δ = 0 ≤ μ ∅`), and `ν (bigSquare …) = 0`; the main
   statements always have `0 < r`, `0 < δ`.
