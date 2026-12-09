# M05 — `Profile.lean`: points where a measure has mass at all scales

**Paper pages.** None directly: the profile set is a tool for the "only if" direction of the
corrected Theorem in its sequence form (NOTEBOOK N-02), which is not in the paper. The argument
is the one checked in `reviews/rv0_counterexample.md`, §3(b), steps 1–2.

**Status.** Fully proved (no `sorry`); the file builds with no warning.
`#print axioms` of `measurableSet_lightUnion`, `measure_lightUnion_inter_ball_le`,
`exists_le_measure_ball_of_notMem_lightUnion`: `propext`, `Classical.choice`, `Quot.sound`.

**Depends on.** `Profile.lean` imports **only** `Grid.lean` (M04):

* M00 `Defs.lean`: `gridSquare`.
* M04 `Grid.lean`: `gridUnion`, `measurableSet_gridUnion`, `restrict_gridUnion_gridSquare_of_mem`,
  `restrict_gridUnion_gridSquare_of_notMem`, `measure_closedBall_le_card_mul`,
  `card_gridCover_dyadic_le`, `gridIndex`, `mem_gridSquare_gridIndex`,
  `gridSquare_subset_closedBall`.

**Provides** (namespace `SM`).

* Pinned (README §4): `lightUnion` (definition), `measurableSet_lightUnion`,
  `measure_lightUnion_inter_ball_le`, `exists_le_measure_ball_of_notMem_lightUnion`. Used by M06
  (`Necessity.lean`) and M09 (`GridSufficiency.lean`).
* Helpers: `lightSet` (definition), `lightUnion_eq`, `measure_gridUnion_lightSet_inter_ball_le`.

## 0. Overview

For a measure `μ` on `ℂ` and `ε ∈ ℝ`, a dyadic square of level `k ≥ 0` (side `2^{-k}`, grid with a
vertex at `0`) is *light* if its `μ`-mass is `< ε 8^{-k}`; `L = lightUnion μ ε` is the union of all
light squares of all levels. Two facts:

1. **`L` is small in every unit disc**, for every measure `μ` (no local finiteness):
   `μ(L ∩ D(w,1)) ≤ 18 ε`. At most `9 · 4^k` squares of level `k` meet `D̄(w,1)`, each light one has
   mass `< ε 8^{-k}`, and `∑_k 9 · 4^k · ε 8^{-k} = 9 ε ∑_k 2^{-k} = 18 ε`.
2. **Outside `L`, `μ` has mass at every scale, uniformly**: for `ε > 0` and `η > 0` there is
   `δ > 0` with `μ(D(z, η)) ≥ δ` for all `z ∉ L`. Indeed for `k` with `√2 · 2^{-k} < η`, the square
   of level `k` containing `z` is not light (else `z ∈ L`), so it has mass `≥ ε 8^{-k} =: δ`, and it
   lies in `D̄(z, √2 · 2^{-k}) ⊆ D(z, η)`. The choice of `k`, hence `δ`, does not depend on `z`.

In M06, `ε` is chosen so small that erasing `μ` on `L` keeps the reverse Carleson inequality
(fact 1), and a sampling sequence is then extracted from `ℂ ∖ L` (fact 2 gives the concentration).

## 1. Definitions

**`lightUnion μ ε`** (pinned):
`⋃ (k : ℕ) (j l : ℤ) (_ : μ (gridSquare ((1/2)^k) 0 j l) < ofReal (ε (1/8)^k)), gridSquare ((1/2)^k) 0 j l`.

**`lightSet μ ε k : Set (ℤ × ℤ)`**: the indices `(j, l)` of the light squares of level `k`,
`{jl | μ (gridSquare ((1/2)^k) 0 jl.1 jl.2) < ofReal (ε (1/8)^k)}`.

## 2. Proofs

### 2.1. `SM.lightUnion_eq`

`lightUnion μ ε = ⋃ k, gridUnion ((1/2)^k) 0 (lightSet μ ε k)`. Both sides unfold to
`∃ k j l, (light) ∧ z ∈ gridSquare …`: `ext z; simp [lightUnion, lightSet, gridUnion]`.

### 2.2. `SM.measurableSet_lightUnion`

`lightUnion_eq`, then `MeasurableSet.iUnion` of the `measurableSet_gridUnion` (countable unions of
the measurable half-open squares).

### 2.3. `SM.measure_gridUnion_lightSet_inter_ball_le`

`μ(gridUnion ((1/2)^k) 0 (lightSet μ ε k) ∩ D(w,1)) ≤ ofReal (9 ε) · 2⁻¹^k`. Write `r = (1/2)^k`,
`U = gridUnion r 0 (lightSet μ ε k)`, `a = ofReal (ε (1/8)^k)`.

1. `D(w,1) ⊆ D̄(w,1)` (`ball_subset_closedBall`, `measure_mono`).
2. The measure `μ|_U` gives every square of level `k` a mass `≤ a`: `μ(s)` (`< a`, so `≤ a`) if
   the index is in `lightSet` (`restrict_gridUnion_gridSquare_of_mem`), `0` otherwise
   (`restrict_gridUnion_gridSquare_of_notMem`). Hence (`measure_closedBall_le_card_mul`, `r > 0`)
   `μ|_U(D̄(w,1)) ≤ #gridCover r 0 w 1 · a`, and `μ|_U(D̄(w,1)) = μ(U ∩ D̄(w,1))`
   (`Measure.restrict_apply measurableSet_closedBall`, `inter_comm`). This is the proof of
   `measure_gridUnion_inter_closedBall_le` (M04), which lives in `Discretization.lean`; it is
   repeated here (6 lines) so that `Profile.lean` keeps importing only `Grid.lean`.
3. `#gridCover r 0 w 1 ≤ 9 · 4^k` (`card_gridCover_dyadic_le`; cast with `gcongr`).
4. Arithmetic: `(9 · 4^k : ℕ) · ofReal (ε (1/8)^k) = ofReal (9 · 4^k · ε (1/8)^k)`
   (`ENNReal.ofReal_natCast`, `ENNReal.ofReal_mul` with the nonnegative first factor),
   `9 · 4^k · ε (1/8)^k = 9 ε (1/2)^k` (`(1/2)^k = 4^k (1/8)^k` by `← mul_pow`, `norm_num`; then
   `ring`), `ofReal (9 ε (1/2)^k) = ofReal (9 ε) · ofReal ((1/2)^k)` (**`ENNReal.ofReal_mul'`**, which
   needs only the *second* factor nonnegative — so no case distinction on the sign of `ε`), and
   `ofReal ((1/2)^k) = 2⁻¹^k` (`ENNReal.ofReal_pow`, `ENNReal.ofReal_inv_of_pos`,
   `ENNReal.ofReal_ofNat`).

### 2.4. `SM.measure_lightUnion_inter_ball_le` (pinned)

`μ(L ∩ D(w,1)) = μ(⋃_k (U_k ∩ D(w,1)))` (`lightUnion_eq`, `iUnion_inter`)
`≤ ∑'_k μ(U_k ∩ D(w,1))` (`measure_iUnion_le`) `≤ ∑'_k ofReal (9 ε) 2⁻¹^k` (`tsum_le_tsum`, §2.3)
`= ofReal (9 ε) · (1 − 2⁻¹)⁻¹ = ofReal (9 ε) · 2` (`ENNReal.tsum_mul_left`,
`ENNReal.tsum_geometric`, `ENNReal.one_sub_inv_two`, `inv_inv`) `= ofReal (18 ε)`
(`ENNReal.ofReal_mul' zero_le_two`, `ENNReal.ofReal_ofNat`).

For `ε ≤ 0` the statement is trivially true (`L = ∅`, both sides `0`), and the proof above covers
this case without a split: every term is `ofReal (9 ε) · … = 0`.

### 2.5. `SM.exists_le_measure_ball_of_notMem_lightUnion` (pinned)

Order of the choices: `η > 0` (given) ⟹ `k` ⟹ `δ = ε (1/8)^k`; then `z`.

1. `k` with `(1/2)^k < η / √2` (`exists_pow_lt_of_lt_one`, `0 < η/√2`, `1/2 < 1`), i.e.
   `(1/2)^k · √2 < η` (`lt_div_iff₀`).
2. `δ = ε (1/8)^k > 0` (`positivity`, uses `0 < ε`).
3. For `z ∉ L`: `z ∈ s := gridSquare ((1/2)^k) 0 (gridIndex …).1 (gridIndex …).2`
   (`mem_gridSquare_gridIndex`). If `μ(s) < ofReal δ`, then `z ∈ L` (the four `mem_iUnion`
   witnesses `k`, the two indices, the strict inequality), a contradiction; so `ofReal δ ≤ μ(s)`.
4. `s ⊆ D̄(z, √2 (1/2)^k)` (`gridSquare_subset_closedBall`) `⊆ D(z, η)`
   (`closedBall_subset_ball`, `linarith` with step 1), so `ofReal δ ≤ μ(s) ≤ μ(D(z, η))`.

## 3. Lean statements

```lean
/-- The union of the *light* dyadic squares: the squares of side `2^{-k}`, `k ≥ 0`, of the grids
with a vertex at `0`, whose `μ`-mass is `< ε 8^{-k}`. -/
def lightUnion (μ : Measure ℂ) (ε : ℝ) : Set ℂ :=
  ⋃ (k : ℕ) (j : ℤ) (l : ℤ)
    (_ : μ (gridSquare ((1 / 2 : ℝ) ^ k) 0 j l) < ENNReal.ofReal (ε * (1 / 8 : ℝ) ^ k)),
    gridSquare ((1 / 2 : ℝ) ^ k) 0 j l

/-- The indices of the light squares of level `k`: the squares of side `2^{-k}` of the grid with
a vertex at `0` whose `μ`-mass is `< ε 8^{-k}`. -/
def lightSet (μ : Measure ℂ) (ε : ℝ) (k : ℕ) : Set (ℤ × ℤ) :=
  {jl | μ (gridSquare ((1 / 2 : ℝ) ^ k) 0 jl.1 jl.2) < ENNReal.ofReal (ε * (1 / 8 : ℝ) ^ k)}

/-- `lightUnion μ ε` is the union over the levels `k` of the unions of the light squares of
level `k`. -/
theorem lightUnion_eq (μ : Measure ℂ) (ε : ℝ) :
    lightUnion μ ε = ⋃ k : ℕ, gridUnion ((1 / 2 : ℝ) ^ k) 0 (lightSet μ ε k)

/-- The union of the light dyadic squares is measurable. -/
theorem measurableSet_lightUnion (μ : Measure ℂ) (ε : ℝ) : MeasurableSet (lightUnion μ ε)

/-- The light squares of level `k` meet a unit disc in a set of mass `≤ 9 ε 2^{-k}` (at most
`9 · 4^k` of them meet the disc, each of mass `< ε 8^{-k}`). -/
theorem measure_gridUnion_lightSet_inter_ball_le (μ : Measure ℂ) (ε : ℝ) (k : ℕ) (w : ℂ) :
    μ (gridUnion ((1 / 2 : ℝ) ^ k) 0 (lightSet μ ε k) ∩ ball w 1) ≤
      ENNReal.ofReal (9 * ε) * 2⁻¹ ^ k

/-- The light squares carry little mass: `μ(L ∩ D(w,1)) ≤ 18 ε` (at most `9 · 4^k` squares of
level `k` meet a unit disc). -/
theorem measure_lightUnion_inter_ball_le (μ : Measure ℂ) (ε : ℝ) (w : ℂ) :
    μ (lightUnion μ ε ∩ ball w 1) ≤ ENNReal.ofReal (18 * ε)

/-- Outside the light squares `μ` has mass at every scale, uniformly. -/
theorem exists_le_measure_ball_of_notMem_lightUnion (μ : Measure ℂ) {ε : ℝ} (hε : 0 < ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, z ∉ lightUnion μ ε → ENNReal.ofReal δ ≤ μ (ball z η)
```

## 4. NOTEBOOK candidates

* (C, accompanies N-02; not a statement of the paper) The bound
  `μ(lightUnion μ ε ∩ D(w,1)) ≤ 18 ε` holds for **every** Borel measure `μ`, without
  `sup_z μ(D(z,1)) < ∞` or local finiteness: only the light squares are counted, and their masses
  are bounded by definition. The constant is `18 = 9 ∑_k 4^k 8^{-k}`, with `9 · 4^k` the number of
  squares of side `2^{-k}` that meet a closed unit disc (`(2^{k+1} + 1)² ≤ 9 · 4^k`).

## 5. Requests

None.

## 6. Implementation notes

* `measure_gridUnion_lightSet_inter_ball_le`, step 2: the M04 recipe (§15) suggests
  `measure_gridUnion_inter_closedBall_le`, which is in `Discretization.lean`; its 6-line proof is
  repeated instead, so that the import of `Profile.lean` stays `SamplingMeasures.Grid` (as in the
  stub; `GridSufficiency.lean` imports `Profile.lean`).
* No case distinction on the sign of `ε` is needed anywhere (`ENNReal.ofReal_mul'`).
