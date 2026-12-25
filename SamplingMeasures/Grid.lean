/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingMeasures.Defs

/-!
# M04 — Geometry and measure theory of the grid

The grid of half-open squares `gridSquare r z₀ j k = z₀ + r · ([j, j + 1) × [k, k + 1))` of
p. 561, for `0 < r`:

* index maps: `gridIndex r z₀ z` is the unique `(j, k)` with `z ∈ gridSquare r z₀ j k`
  (`mem_gridSquare_iff_gridIndex`); the squares are measurable, pairwise disjoint and cover `ℂ`;
* metric facts: two points of a square are at distance `≤ √2 r`, every point of a square is at
  distance `≤ (√2 / 2) r` from its centre `gridCenter r z₀ j k`;
* volumes of rectangles (`volume_re_im_mem`, `volume_rect`), of `gridSquare` and of `bigSquare`;
  `bigSquare r z₀ N j k` is the half-open square of side `N r` with corner `z₀ + r (j + k i)`
  (`bigSquare_eq`);
* refinement: a square of side `r` is the union of the `n²` squares of side `r / n` of indices
  `(n j + a, n k + b)`, `0 ≤ a, b < n` (`bigSquare_div_eq_gridSquare`, `gridSquare_div_subset`);
* counting: the squares that meet `closedBall w ρ` have their indices in the finite set
  `gridCover r z₀ w ρ`, of cardinality `≤ (2ρ / r + 2)²` (`card_Icc_floor_le`); consequences for
  the mass of a disc and of its intersection with a union of light squares
  (`measure_gridUnion_inter_closedBall_le`);
* integrals over `ℂ` as sums of integrals over the squares (`lintegral_eq_tsum_gridSquare`);
* unions of squares (`gridUnion`), points chosen in the squares (`gridPoints`);
* `heavyCount`: bounds, additivity over blocks, and its interpretation as a number of points.

See `blueprint/M04_Grid.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

@[expose] public noncomputable section

namespace SM

variable {r : ℝ} {z₀ : ℂ} {j k : ℤ}

/-! ## Membership and the index map -/

theorem mem_gridSquare_iff {z : ℂ} :
    z ∈ gridSquare r z₀ j k ↔ r * j ≤ (z - z₀).re ∧ (z - z₀).re < r * (j + 1) ∧
      r * k ≤ (z - z₀).im ∧ (z - z₀).im < r * (k + 1) :=
  Iff.rfl

/-- A square of the grid of side `r` is empty unless `0 < r`. -/
theorem pos_of_mem_gridSquare {z : ℂ} (hz : z ∈ gridSquare r z₀ j k) : 0 < r := by
  obtain ⟨h1, h2, -, -⟩ := hz
  linarith

/-- For `r ≤ 0` the squares are empty. -/
theorem gridSquare_eq_empty_of_nonpos (hr : r ≤ 0) (z₀ : ℂ) (j k : ℤ) :
    gridSquare r z₀ j k = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦ (pos_of_mem_gridSquare hz).not_ge hr

/-- Membership in a square in terms of integer parts. -/
theorem mem_gridSquare_iff_floor (hr : 0 < r) {z : ℂ} :
    z ∈ gridSquare r z₀ j k ↔ ⌊(z - z₀).re / r⌋ = j ∧ ⌊(z - z₀).im / r⌋ = k := by
  rw [mem_gridSquare_iff, Int.floor_eq_iff, Int.floor_eq_iff, le_div_iff₀ hr, div_lt_iff₀ hr,
    le_div_iff₀ hr, div_lt_iff₀ hr]
  simp only [mul_comm r, and_assoc]

/-- The index `(j, k)` of the square of the grid of side `r` and vertex `z₀` that contains `z`
(for `0 < r`): `j = ⌊Re (z - z₀) / r⌋`, `k = ⌊Im (z - z₀) / r⌋`. -/
def gridIndex (r : ℝ) (z₀ z : ℂ) : ℤ × ℤ :=
  (⌊(z - z₀).re / r⌋, ⌊(z - z₀).im / r⌋)

/-- `z` belongs to exactly one square of the grid, the one of index `gridIndex r z₀ z`. -/
theorem mem_gridSquare_iff_gridIndex (hr : 0 < r) {z : ℂ} :
    z ∈ gridSquare r z₀ j k ↔ gridIndex r z₀ z = (j, k) := by
  rw [mem_gridSquare_iff_floor hr, gridIndex, Prod.mk.injEq]

theorem mem_gridSquare_gridIndex (hr : 0 < r) (z₀ z : ℂ) :
    z ∈ gridSquare r z₀ (gridIndex r z₀ z).1 (gridIndex r z₀ z).2 :=
  (mem_gridSquare_iff_gridIndex hr).2 rfl

/-- The index of a square is determined by any of its points. -/
theorem eq_of_mem_gridSquare {j' k' : ℤ} {z : ℂ} (hz : z ∈ gridSquare r z₀ j k)
    (hz' : z ∈ gridSquare r z₀ j' k') : (j, k) = (j', k') := by
  have hr := pos_of_mem_gridSquare hz
  rw [mem_gridSquare_iff_gridIndex hr] at hz hz'
  rw [← hz, ← hz']

/-- Translating the vertex of the grid by `t` translates the squares by `t`. -/
theorem mem_gridSquare_add_vertex {t z : ℂ} :
    z ∈ gridSquare r (z₀ + t) j k ↔ z - t ∈ gridSquare r z₀ j k := by
  rw [mem_gridSquare_iff, mem_gridSquare_iff, show z - (z₀ + t) = z - t - z₀ by ring]

/-- Translating the vertex of the grid by a point of the lattice `r (ℤ + i ℤ)` gives the same
grid, with shifted indices. -/
theorem gridSquare_add_lattice (r : ℝ) (z₀ : ℂ) (a b j k : ℤ) :
    gridSquare r (z₀ + ⟨r * a, r * b⟩) j k = gridSquare r z₀ (j + a) (k + b) := by
  ext z
  simp only [mem_gridSquare_iff, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Int.cast_add]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## Measurability, disjointness, covering -/

theorem measurableSet_gridSquare (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    MeasurableSet (gridSquare r z₀ j k) := by
  have hre : Measurable fun z : ℂ ↦ (z - z₀).re :=
    Complex.measurable_re.comp (measurable_sub_const z₀)
  have him : Measurable fun z : ℂ ↦ (z - z₀).im :=
    Complex.measurable_im.comp (measurable_sub_const z₀)
  exact (measurableSet_le measurable_const hre).inter
    ((measurableSet_lt hre measurable_const).inter
      ((measurableSet_le measurable_const him).inter (measurableSet_lt him measurable_const)))

/-- Two squares of the same grid with different indices are disjoint. -/
theorem gridSquare_disjoint {j' k' : ℤ} (h : (j, k) ≠ (j', k')) :
    Disjoint (gridSquare r z₀ j k) (gridSquare r z₀ j' k') :=
  Set.disjoint_left.2 fun _ hz hz' ↦ h (eq_of_mem_gridSquare hz hz')

/-- The squares of a grid are pairwise disjoint. -/
theorem pairwise_disjoint_gridSquare (r : ℝ) (z₀ : ℂ) :
    Pairwise (Function.onFun Disjoint fun jk : ℤ × ℤ ↦ gridSquare r z₀ jk.1 jk.2) :=
  fun _ _ h ↦ gridSquare_disjoint h

/-- The squares of a grid of side `r > 0` cover the plane. -/
theorem iUnion_gridSquare (hr : 0 < r) (z₀ : ℂ) :
    ⋃ jk : ℤ × ℤ, gridSquare r z₀ jk.1 jk.2 = univ :=
  eq_univ_of_forall fun z ↦ mem_iUnion.2 ⟨gridIndex r z₀ z, mem_gridSquare_gridIndex hr z₀ z⟩

/-! ## Metric facts -/

/-- Two points of a square of side `r` are at distance at most `√2 r`. -/
theorem dist_le_of_mem_gridSquare {z w : ℂ} (hz : z ∈ gridSquare r z₀ j k)
    (hw : w ∈ gridSquare r z₀ j k) : dist z w ≤ √2 * r := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨h1', h2', h3', h4'⟩ := hw
  rw [Complex.dist_eq]
  refine (Complex.norm_le_sqrt_two_mul_max _).trans ?_
  gcongr
  simp only [Complex.sub_re, Complex.sub_im] at *
  exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- A square of side `r` is contained in the closed disc of radius `√2 r` centred at any of its
points. -/
theorem gridSquare_subset_closedBall {z : ℂ} (hz : z ∈ gridSquare r z₀ j k) :
    gridSquare r z₀ j k ⊆ closedBall z (√2 * r) :=
  fun _ hw ↦ mem_closedBall.2 (dist_le_of_mem_gridSquare hw hz)

/-- A square that meets `ball w ρ` is contained in `ball w (ρ + √2 r)`. -/
theorem gridSquare_subset_ball_of_nonempty_inter {w : ℂ} {ρ : ℝ}
    (h : (gridSquare r z₀ j k ∩ ball w ρ).Nonempty) :
    gridSquare r z₀ j k ⊆ ball w (ρ + √2 * r) := by
  obtain ⟨z, hz, hzw⟩ := h
  intro z' hz'
  rw [mem_ball] at hzw ⊢
  linarith [dist_triangle z' z w, dist_le_of_mem_gridSquare hz' hz]

/-- A square that meets `ball w (ρ - √2 r)` is contained in `ball w ρ`. -/
theorem gridSquare_subset_ball_of_nonempty_inter_sub {w : ℂ} {ρ : ℝ}
    (h : (gridSquare r z₀ j k ∩ ball w (ρ - √2 * r)).Nonempty) :
    gridSquare r z₀ j k ⊆ ball w ρ := by
  simpa using gridSquare_subset_ball_of_nonempty_inter h

/-- The centre `z₀ + r ((j + 1/2) + (k + 1/2) i)` of the square `gridSquare r z₀ j k`. -/
def gridCenter (r : ℝ) (z₀ : ℂ) (j k : ℤ) : ℂ :=
  z₀ + ⟨r * (j + 1 / 2), r * (k + 1 / 2)⟩

theorem gridCenter_sub_re (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    (gridCenter r z₀ j k - z₀).re = r * (j + 1 / 2) := by
  simp [gridCenter]

theorem gridCenter_sub_im (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    (gridCenter r z₀ j k - z₀).im = r * (k + 1 / 2) := by
  simp [gridCenter]

theorem gridCenter_mem_gridSquare (hr : 0 < r) (z₀ : ℂ) (j k : ℤ) :
    gridCenter r z₀ j k ∈ gridSquare r z₀ j k := by
  rw [mem_gridSquare_iff, gridCenter_sub_re, gridCenter_sub_im]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Every point of a square of side `r` is at distance at most `(√2 / 2) r` from its centre. -/
theorem dist_gridCenter_le {z : ℂ} (hz : z ∈ gridSquare r z₀ j k) :
    dist z (gridCenter r z₀ j k) ≤ √2 / 2 * r := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hre : (z - gridCenter r z₀ j k).re = (z - z₀).re - r * (j + 1 / 2) := by
    rw [← gridCenter_sub_re r z₀ j k]
    simp
  have him : (z - gridCenter r z₀ j k).im = (z - z₀).im - r * (k + 1 / 2) := by
    rw [← gridCenter_sub_im r z₀ j k]
    simp
  have hmax : max |(z - gridCenter r z₀ j k).re| |(z - gridCenter r z₀ j k).im| ≤ r / 2 := by
    rw [hre, him]
    exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [Complex.dist_eq]
  calc ‖z - gridCenter r z₀ j k‖
      ≤ √2 * max |(z - gridCenter r z₀ j k).re| |(z - gridCenter r z₀ j k).im| :=
        Complex.norm_le_sqrt_two_mul_max _
    _ ≤ √2 * (r / 2) := by gcongr
    _ = √2 / 2 * r := by ring

/-- A square of side `r ≤ 1` is contained in the unit disc centred at its centre. -/
theorem gridSquare_subset_ball_gridCenter (hr1 : r ≤ 1) (z₀ : ℂ) (j k : ℤ) :
    gridSquare r z₀ j k ⊆ ball (gridCenter r z₀ j k) 1 := by
  intro z hz
  rw [mem_ball]
  calc dist z (gridCenter r z₀ j k) ≤ √2 / 2 * r := dist_gridCenter_le hz
    _ ≤ √2 / 2 * 1 := by gcongr
    _ < 1 := by linarith [Real.sqrt_two_lt_three_halves]

/-! ## Volumes -/

/-- The area of a "rectangle" `{z | Re z ∈ s, Im z ∈ u}`. -/
theorem volume_re_im_mem (s u : Set ℝ) :
    volume {z : ℂ | z.re ∈ s ∧ z.im ∈ u} = volume s * volume u := by
  have h : {z : ℂ | z.re ∈ s ∧ z.im ∈ u} = Complex.measurableEquivRealProd ⁻¹' (s ×ˢ u) := by
    ext z
    simp
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod]

/-- The area of a half-open rectangle. -/
theorem volume_rect (a b c d : ℝ) :
    volume {z : ℂ | a ≤ z.re ∧ z.re < b ∧ c ≤ z.im ∧ z.im < d} =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [← Real.volume_Ico, ← Real.volume_Ico, ← volume_re_im_mem]
  simp only [mem_Ico, and_assoc]

/-- The area of a half-open rectangle, in coordinates centred at `z₀`. -/
theorem volume_rect_sub (z₀ : ℂ) (a b c d : ℝ) :
    volume {z : ℂ | a ≤ (z - z₀).re ∧ (z - z₀).re < b ∧ c ≤ (z - z₀).im ∧ (z - z₀).im < d} =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  have h : {z : ℂ | a ≤ (z - z₀).re ∧ (z - z₀).re < b ∧ c ≤ (z - z₀).im ∧ (z - z₀).im < d} =
      {z : ℂ | z₀.re + a ≤ z.re ∧ z.re < z₀.re + b ∧ z₀.im + c ≤ z.im ∧ z.im < z₀.im + d} := by
    ext z
    simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rw [h, volume_rect]
  congr 2 <;> ring

/-- The area of a square of the grid of side `r` (for every real `r`; it is `0` if `r ≤ 0`). -/
theorem volume_gridSquare' (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    volume (gridSquare r z₀ j k) = ENNReal.ofReal r ^ 2 := by
  have h := volume_rect_sub z₀ (r * j) (r * (j + 1)) (r * k) (r * (k + 1))
  have e1 : r * ((j : ℝ) + 1) - r * j = r := by ring
  have e2 : r * ((k : ℝ) + 1) - r * k = r := by ring
  rw [e1, e2, ← sq] at h
  exact h

/-- The area of a square of the grid of side `r` is `r²`. -/
theorem volume_gridSquare (hr : 0 ≤ r) (z₀ : ℂ) (j k : ℤ) :
    volume (gridSquare r z₀ j k) = ENNReal.ofReal (r ^ 2) := by
  rw [volume_gridSquare', ENNReal.ofReal_pow hr]

/-! ## Big squares -/

theorem mem_bigSquare_iff {N : ℕ} {z : ℂ} :
    z ∈ bigSquare r z₀ N j k ↔ ∃ a < N, ∃ b < N, z ∈ gridSquare r z₀ (j + a) (k + b) := by
  simp only [bigSquare, mem_iUnion, Finset.mem_range, exists_prop]

theorem gridSquare_subset_bigSquare {N a b : ℕ} (ha : a < N) (hb : b < N) (r : ℝ) (z₀ : ℂ)
    (j k : ℤ) : gridSquare r z₀ (j + a) (k + b) ⊆ bigSquare r z₀ N j k :=
  fun _ hz ↦ mem_bigSquare_iff.2 ⟨a, ha, b, hb, hz⟩

/-- Membership in a big square in terms of the index map. -/
theorem mem_bigSquare_iff_gridIndex (hr : 0 < r) {N : ℕ} {z : ℂ} :
    z ∈ bigSquare r z₀ N j k ↔
      (j ≤ (gridIndex r z₀ z).1 ∧ (gridIndex r z₀ z).1 < j + N) ∧
        k ≤ (gridIndex r z₀ z).2 ∧ (gridIndex r z₀ z).2 < k + N := by
  rw [mem_bigSquare_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hz⟩
    rw [mem_gridSquare_iff_gridIndex hr] at hz
    rw [hz]
    dsimp only
    omega
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h3)
    refine ⟨a, by omega, b, by omega, ?_⟩
    rw [mem_gridSquare_iff_gridIndex hr]
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

/-- `bigSquare r z₀ N j k` is the half-open square of side `N r` with lower left corner
`z₀ + r (j + k i)`. -/
theorem bigSquare_eq (r : ℝ) (z₀ : ℂ) (N : ℕ) (j k : ℤ) :
    bigSquare r z₀ N j k = {z | r * j ≤ (z - z₀).re ∧ (z - z₀).re < r * (j + N) ∧
      r * k ≤ (z - z₀).im ∧ (z - z₀).im < r * (k + N)} := by
  ext z
  change z ∈ bigSquare r z₀ N j k ↔ r * j ≤ (z - z₀).re ∧ (z - z₀).re < r * (j + N) ∧
    r * k ≤ (z - z₀).im ∧ (z - z₀).im < r * (k + N)
  rcases le_or_gt r 0 with hr | hr
  · have h1 : z ∉ bigSquare r z₀ N j k := fun hz ↦ by
      obtain ⟨a, -, b, -, hz⟩ := mem_bigSquare_iff.1 hz
      exact (pos_of_mem_gridSquare hz).not_ge hr
    have h2 : r * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr N.cast_nonneg
    refine iff_of_false h1 fun h ↦ ?_
    linarith [h.1, h.2.1]
  · rw [mem_bigSquare_iff_gridIndex hr]
    simp only [gridIndex]
    rw [Int.le_floor, Int.floor_lt, Int.le_floor, Int.floor_lt, le_div_iff₀ hr, div_lt_iff₀ hr,
      le_div_iff₀ hr, div_lt_iff₀ hr]
    push_cast
    simp only [mul_comm r, and_assoc]

theorem measurableSet_bigSquare (r : ℝ) (z₀ : ℂ) (N : ℕ) (j k : ℤ) :
    MeasurableSet (bigSquare r z₀ N j k) :=
  Finset.measurableSet_biUnion _ fun _ _ ↦
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_gridSquare _ _ _ _

/-- The area of a big square made out of `N²` squares of side `r` is `(N r)²`. -/
theorem volume_bigSquare (hr : 0 ≤ r) (z₀ : ℂ) (N : ℕ) (j k : ℤ) :
    volume (bigSquare r z₀ N j k) = ENNReal.ofReal ((N * r) ^ 2) := by
  rw [bigSquare_eq, volume_rect_sub]
  have e1 : r * ((j : ℝ) + N) - r * j = N * r := by ring
  have e2 : r * ((k : ℝ) + N) - r * k = N * r := by ring
  rw [e1, e2, ← sq, ENNReal.ofReal_pow (by positivity)]

/-- Two points of a big square of side `N r` are at distance at most `√2 N r`. -/
theorem dist_le_of_mem_bigSquare {N : ℕ} {z w : ℂ} (hz : z ∈ bigSquare r z₀ N j k)
    (hw : w ∈ bigSquare r z₀ N j k) : dist z w ≤ √2 * (N * r) := by
  rw [bigSquare_eq] at hz hw
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨h1', h2', h3', h4'⟩ := hw
  rw [Complex.dist_eq]
  refine (Complex.norm_le_sqrt_two_mul_max _).trans ?_
  gcongr
  simp only [Complex.sub_re, Complex.sub_im] at *
  exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The disc of radius `N r / 2` centred at the centre `z₀ + r ((j + N/2) + (k + N/2) i)` of a
big square is contained in it. -/
theorem ball_subset_bigSquare (r : ℝ) (z₀ : ℂ) (N : ℕ) (j k : ℤ) :
    ball (z₀ + ⟨r * (j + N / 2), r * (k + N / 2)⟩) (N * r / 2) ⊆ bigSquare r z₀ N j k := by
  intro z hz
  rw [mem_ball, Complex.dist_eq] at hz
  obtain ⟨hre1, hre2⟩ := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hz)
  obtain ⟨him1, him2⟩ := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hz)
  rw [bigSquare_eq, mem_ofPred_eq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem bigSquare_one (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    bigSquare r z₀ 1 j k = gridSquare r z₀ j k := by
  rw [bigSquare_eq]
  simp only [Nat.cast_one]
  rfl

/-- The mass of a big square is the sum of the masses of its little squares. -/
theorem measure_bigSquare (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (N : ℕ) (j k : ℤ) :
    μ (bigSquare r z₀ N j k) =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, μ (gridSquare r z₀ (j + a) (k + b)) := by
  unfold bigSquare
  rw [measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [measure_biUnion_finset]
    · intro b _ b' _ hbb'
      exact gridSquare_disjoint (by simpa using hbb')
    · exact fun b _ ↦ measurableSet_gridSquare _ _ _ _
  · intro a _ a' _ haa'
    refine Set.disjoint_iUnion₂_left.2 fun b _ ↦ Set.disjoint_iUnion₂_right.2 fun b' _ ↦
      gridSquare_disjoint ?_
    simp [haa']
  · exact fun a _ ↦ Finset.measurableSet_biUnion _ fun b _ ↦ measurableSet_gridSquare _ _ _ _

/-! ## Refinement of the grid -/

/-- **Refinement.** For `n ≠ 0`, the square of side `r` and index `(j, k)` is the union of the
`n²` squares of side `r / n` (same vertex `z₀`) of indices `(n j + a, n k + b)`,
`0 ≤ a, b < n`. -/
theorem bigSquare_div_eq_gridSquare {n : ℕ} (hn : n ≠ 0) (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    bigSquare (r / n) z₀ n (n * j) (n * k) = gridSquare r z₀ j k := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have e1 : r / n * ((n * j : ℤ) : ℝ) = r * j := by push_cast; field_simp
  have e2 : r / n * (((n * j : ℤ) : ℝ) + n) = r * (j + 1) := by push_cast; field_simp
  have e3 : r / n * ((n * k : ℤ) : ℝ) = r * k := by push_cast; field_simp
  have e4 : r / n * (((n * k : ℤ) : ℝ) + n) = r * (k + 1) := by push_cast; field_simp
  rw [bigSquare_eq, e1, e2, e3, e4]
  rfl

/-- **Refinement**, as a union: the children of the square of index `(j, k)`. -/
theorem gridSquare_eq_biUnion_div {n : ℕ} (hn : n ≠ 0) (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    gridSquare r z₀ j k = ⋃ a ∈ Finset.range n, ⋃ b ∈ Finset.range n,
      gridSquare (r / n) z₀ (n * j + a) (n * k + b) :=
  (bigSquare_div_eq_gridSquare hn r z₀ j k).symm

/-- **Refinement**, for a measure: the mass of a square is the sum of the masses of its `n²`
children. -/
theorem measure_gridSquare_eq_sum_div (μ : Measure ℂ) {n : ℕ} (hn : n ≠ 0) (r : ℝ) (z₀ : ℂ)
    (j k : ℤ) :
    μ (gridSquare r z₀ j k) = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      μ (gridSquare (r / n) z₀ (n * j + a) (n * k + b)) := by
  rw [← bigSquare_div_eq_gridSquare hn, measure_bigSquare]

/-- **Refinement**, from a child to its parent: the square of side `r / n` and index `(j, k)` is
contained in the square of side `r` and index `(j / n, k / n)` (integer division rounding down,
that is `⌊j / n⌋`, `⌊k / n⌋`). -/
theorem gridSquare_div_subset {n : ℕ} (hn : n ≠ 0) (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    gridSquare (r / n) z₀ j k ⊆ gridSquare r z₀ (j / n) (k / n) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [← bigSquare_div_eq_gridSquare hn r z₀ (j / n) (k / n)]
  have hj : n * (j / n) + ((j % n).toNat : ℤ) = j := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne'), Int.mul_ediv_add_emod]
  have hk : n * (k / n) + ((k % n).toNat : ℤ) = k := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne'), Int.mul_ediv_add_emod]
  have h := gridSquare_subset_bigSquare (N := n) (a := (j % n).toNat) (b := (k % n).toNat)
    (by have := Int.emod_lt_of_pos j hn'; omega) (by have := Int.emod_lt_of_pos k hn'; omega)
    (r / n) z₀ (n * (j / n)) (n * (k / n))
  rwa [hj, hk] at h

/-- The parent of a square of side `r / n` is unique. -/
theorem gridSquare_div_subset_iff (hr : 0 < r) {n : ℕ} (hn : n ≠ 0) (z₀ : ℂ) (j k j' k' : ℤ) :
    gridSquare (r / n) z₀ j k ⊆ gridSquare r z₀ j' k' ↔ (j / n, k / n) = (j', k') := by
  constructor
  · intro h
    have hrn : 0 < r / n := div_pos hr (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
    have hc := gridCenter_mem_gridSquare hrn z₀ j k
    exact eq_of_mem_gridSquare (gridSquare_div_subset hn r z₀ j k hc) (h hc)
  · intro h
    rw [Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact gridSquare_div_subset hn r z₀ j k

/-- **Dyadic refinement**: a square of side `r` is the union of four squares of side `r / 2`. -/
theorem gridSquare_eq_union_half (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    gridSquare r z₀ j k =
      gridSquare (r / 2) z₀ (2 * j) (2 * k) ∪ gridSquare (r / 2) z₀ (2 * j) (2 * k + 1) ∪
        gridSquare (r / 2) z₀ (2 * j + 1) (2 * k) ∪
          gridSquare (r / 2) z₀ (2 * j + 1) (2 * k + 1) := by
  have h := gridSquare_eq_biUnion_div (n := 2) two_ne_zero r z₀ j k
  rw [h]
  ext z
  simp [Finset.range_add_one, or_assoc, or_comm]

/-- **Dyadic refinement**, for a measure. -/
theorem measure_gridSquare_eq_add_half (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    μ (gridSquare r z₀ j k) =
      μ (gridSquare (r / 2) z₀ (2 * j) (2 * k)) + μ (gridSquare (r / 2) z₀ (2 * j) (2 * k + 1)) +
        (μ (gridSquare (r / 2) z₀ (2 * j + 1) (2 * k)) +
          μ (gridSquare (r / 2) z₀ (2 * j + 1) (2 * k + 1))) := by
  have h := measure_gridSquare_eq_sum_div μ (n := 2) two_ne_zero r z₀ j k
  simpa [Finset.sum_range_succ] using h

/-- **Dyadic refinement**, from a child to its parent. -/
theorem gridSquare_half_subset (r : ℝ) (z₀ : ℂ) (j k : ℤ) :
    gridSquare (r / 2) z₀ j k ⊆ gridSquare r z₀ (j / 2) (k / 2) := by
  simpa using gridSquare_div_subset (n := 2) two_ne_zero r z₀ j k

/-! ## The squares that meet a disc -/

/-- A finite set of indices that contains the index of every square of the grid of side `r`
meeting `closedBall w ρ` (see `mem_gridCover_of_nonempty_inter`); it has at most
`(2ρ / r + 2)²` elements (`card_gridCover_le`). -/
def gridCover (r : ℝ) (z₀ w : ℂ) (ρ : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc ⌊((w - z₀).re - ρ) / r⌋ ⌊((w - z₀).re + ρ) / r⌋ ×ˢ
    Finset.Icc ⌊((w - z₀).im - ρ) / r⌋ ⌊((w - z₀).im + ρ) / r⌋

theorem mem_gridCover_of_mem {z w : ℂ} {ρ : ℝ} (hz : z ∈ gridSquare r z₀ j k)
    (hzw : dist z w ≤ ρ) : (j, k) ∈ gridCover r z₀ w ρ := by
  have hr := pos_of_mem_gridSquare hz
  obtain ⟨hj, hk⟩ := (mem_gridSquare_iff_floor hr).1 hz
  rw [Complex.dist_eq] at hzw
  obtain ⟨hre1, hre2⟩ := abs_le.1 ((Complex.abs_re_le_norm (z - w)).trans hzw)
  obtain ⟨him1, him2⟩ := abs_le.1 ((Complex.abs_im_le_norm (z - w)).trans hzw)
  rw [Complex.sub_re] at hre1 hre2
  rw [Complex.sub_im] at him1 him2
  simp only [gridCover, Finset.mem_product, Finset.mem_Icc]
  rw [← hj, ← hk]
  simp only [Complex.sub_re, Complex.sub_im]
  refine ⟨⟨Int.floor_mono ?_, Int.floor_mono ?_⟩, Int.floor_mono ?_, Int.floor_mono ?_⟩ <;>
  · rw [div_le_div_iff_of_pos_right hr]
    linarith

/-- The index of a square that meets `closedBall w ρ` belongs to `gridCover r z₀ w ρ`. -/
theorem mem_gridCover_of_nonempty_inter {w : ℂ} {ρ : ℝ}
    (h : (gridSquare r z₀ j k ∩ closedBall w ρ).Nonempty) : (j, k) ∈ gridCover r z₀ w ρ := by
  obtain ⟨z, hz, hzw⟩ := h
  exact mem_gridCover_of_mem hz (mem_closedBall.1 hzw)

theorem closedBall_subset_biUnion_gridCover (hr : 0 < r) (z₀ w : ℂ) (ρ : ℝ) :
    closedBall w ρ ⊆ ⋃ jk ∈ gridCover r z₀ w ρ, gridSquare r z₀ jk.1 jk.2 := fun z hz ↦
  mem_iUnion₂.2 ⟨gridIndex r z₀ z,
    mem_gridCover_of_mem (mem_gridSquare_gridIndex hr z₀ z) (mem_closedBall.1 hz),
    mem_gridSquare_gridIndex hr z₀ z⟩

/-- At most `2ρ/h + 2` integers `n` satisfy `⌊(x - ρ)/h⌋ ≤ n ≤ ⌊(x + ρ)/h⌋`. -/
theorem card_Icc_floor_le {h : ℝ} (hh : 0 < h) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) :
    ((Finset.Icc ⌊(x - ρ) / h⌋ ⌊(x + ρ) / h⌋).card : ℝ) ≤ 2 * ρ / h + 2 := by
  have h1 : ⌊(x - ρ) / h⌋ ≤ ⌊(x + ρ) / h⌋ := Int.floor_mono (by gcongr; linarith)
  have h2 : ((⌊(x + ρ) / h⌋ + 1 - ⌊(x - ρ) / h⌋).toNat : ℤ) =
      ⌊(x + ρ) / h⌋ + 1 - ⌊(x - ρ) / h⌋ := Int.toNat_of_nonneg (by omega)
  have h2' : ((⌊(x + ρ) / h⌋ + 1 - ⌊(x - ρ) / h⌋).toNat : ℝ) =
      (⌊(x + ρ) / h⌋ : ℝ) + 1 - ⌊(x - ρ) / h⌋ := by exact_mod_cast h2
  have h3 := Int.floor_le ((x + ρ) / h)
  have h4 := Int.lt_floor_add_one ((x - ρ) / h)
  have h5 : (x + ρ) / h - (x - ρ) / h = 2 * ρ / h := by ring
  rw [Int.card_Icc, h2']
  linarith

/-- At most `(2ρ / r + 2)²` squares of side `r` meet a closed disc of radius `ρ`. -/
theorem card_gridCover_le (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ) (z₀ w : ℂ) :
    ((gridCover r z₀ w ρ).card : ℝ) ≤ (2 * ρ / r + 2) ^ 2 := by
  rw [gridCover, Finset.card_product, Nat.cast_mul, sq]
  exact mul_le_mul (card_Icc_floor_le hr hρ _) (card_Icc_floor_le hr hρ _) (Nat.cast_nonneg _)
    (by positivity)

/-- At most `16 / r²` squares of side `r ≤ 1` meet a closed disc of radius `1`. -/
theorem card_gridCover_one_le (hr : 0 < r) (hr1 : r ≤ 1) (z₀ w : ℂ) :
    ((gridCover r z₀ w 1).card : ℝ) ≤ 16 / r ^ 2 := by
  refine (card_gridCover_le hr zero_le_one z₀ w).trans ?_
  have h : 2 * 1 / r + 2 ≤ 4 / r := by
    rw [div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]
    linarith
  calc (2 * 1 / r + 2) ^ 2 ≤ (4 / r) ^ 2 := by gcongr
    _ = 16 / r ^ 2 := by
      rw [div_pow]
      norm_num

/-- `gridCover r z₀ w ρ` has at most `(⌈2ρ / r⌉ + 1)²` elements: at most that many squares of
side `r` meet a closed disc of radius `ρ` (a sharper form of `card_gridCover_le`, exact when
`2ρ / r` is an integer). -/
theorem card_gridCover_le_ceil (r : ℝ) (z₀ w : ℂ) (ρ : ℝ) :
    (gridCover r z₀ w ρ).card ≤ (⌈2 * ρ / r⌉₊ + 1) ^ 2 := by
  have key : ∀ x : ℝ, (Finset.Icc ⌊(x - ρ) / r⌋ ⌊(x + ρ) / r⌋).card ≤ ⌈2 * ρ / r⌉₊ + 1 := by
    intro x
    have h3 := Int.floor_le ((x + ρ) / r)
    have h4 := Int.lt_floor_add_one ((x - ρ) / r)
    have h5 : (x + ρ) / r - (x - ρ) / r = 2 * ρ / r := by ring
    have h6 := Nat.le_ceil (2 * ρ / r)
    have h7 : ((⌊(x + ρ) / r⌋ : ℤ) : ℝ) - ⌊(x - ρ) / r⌋ < (⌈2 * ρ / r⌉₊ : ℝ) + 1 := by linarith
    have h8 : ⌊(x + ρ) / r⌋ - ⌊(x - ρ) / r⌋ < (⌈2 * ρ / r⌉₊ : ℤ) + 1 := by exact_mod_cast h7
    rw [Int.card_Icc]
    omega
  rw [gridCover, Finset.card_product, sq]
  exact Nat.mul_le_mul (key _) (key _)

/-- At most `9 · 4^k` squares of side `2^{-k}` meet a closed disc of radius `1`. -/
theorem card_gridCover_dyadic_le (k : ℕ) (z₀ w : ℂ) :
    (gridCover ((1 / 2 : ℝ) ^ k) z₀ w 1).card ≤ 9 * 4 ^ k := by
  have h := card_gridCover_le_ceil ((1 / 2 : ℝ) ^ k) z₀ w 1
  have e : 2 * 1 / (1 / 2 : ℝ) ^ k = ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [one_div, inv_pow, div_inv_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    ring
  rw [e, Nat.ceil_natCast] at h
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  calc (gridCover ((1 / 2 : ℝ) ^ k) z₀ w 1).card ≤ (2 ^ (k + 1) + 1) ^ 2 := h
    _ ≤ (3 * 2 ^ k) ^ 2 := Nat.pow_le_pow_left (by rw [pow_succ]; omega) 2
    _ = 9 * 4 ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num

/-- The mass of a disc is at most the sum of the masses of the squares of `gridCover`. -/
theorem measure_closedBall_le_sum_gridCover (hr : 0 < r) (μ : Measure ℂ) (z₀ w : ℂ) (ρ : ℝ) :
    μ (closedBall w ρ) ≤ ∑ jk ∈ gridCover r z₀ w ρ, μ (gridSquare r z₀ jk.1 jk.2) :=
  (measure_mono (closedBall_subset_biUnion_gridCover hr z₀ w ρ)).trans
    (measure_biUnion_finset_le _ _)

/-- If every square of the grid of side `r` has mass `≤ c`, a closed disc has mass at most `c`
times the number of elements of `gridCover`. -/
theorem measure_closedBall_le_card_mul {μ : Measure ℂ} (hr : 0 < r) {c : ℝ≥0∞}
    (h : ∀ j k, μ (gridSquare r z₀ j k) ≤ c) (w : ℂ) (ρ : ℝ) :
    μ (closedBall w ρ) ≤ (gridCover r z₀ w ρ).card * c := by
  calc μ (closedBall w ρ)
      ≤ ∑ jk ∈ gridCover r z₀ w ρ, μ (gridSquare r z₀ jk.1 jk.2) :=
        measure_closedBall_le_sum_gridCover hr μ z₀ w ρ
    _ ≤ ∑ _jk ∈ gridCover r z₀ w ρ, c := Finset.sum_le_sum fun jk _ ↦ h jk.1 jk.2
    _ = (gridCover r z₀ w ρ).card * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- If every square of the grid of side `r` has mass `≤ c`, every closed disc of radius `ρ` has
mass `≤ (2ρ / r + 2)² c`. -/
theorem measure_closedBall_le_of_gridSquare_le {μ : Measure ℂ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {c : ℝ≥0∞} (h : ∀ j k, μ (gridSquare r z₀ j k) ≤ c) (w : ℂ) :
    μ (closedBall w ρ) ≤ ENNReal.ofReal ((2 * ρ / r + 2) ^ 2) * c := by
  refine (measure_closedBall_le_card_mul hr h w ρ).trans ?_
  gcongr
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (card_gridCover_le hr hρ z₀ w)

/-- If every square of the grid of side `r ≤ 1` has mass `≤ c`, every disc of radius `1` has
mass `≤ (16 / r²) c`. -/
theorem measure_ball_one_le_of_gridSquare_le {μ : Measure ℂ} (hr : 0 < r) (hr1 : r ≤ 1)
    {c : ℝ≥0∞} (h : ∀ j k, μ (gridSquare r z₀ j k) ≤ c) (w : ℂ) :
    μ (ball w 1) ≤ ENNReal.ofReal (16 / r ^ 2) * c := by
  refine (measure_mono ball_subset_closedBall).trans
    ((measure_closedBall_le_card_mul hr h w 1).trans ?_)
  gcongr
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (card_gridCover_one_le hr hr1 z₀ w)

/-- If every disc of radius `1` has mass `≤ C`, every square of side `r ≤ 1` has mass `≤ C`. -/
theorem measure_gridSquare_le_of_ball_le {μ : Measure ℂ} (hr1 : r ≤ 1) {C : ℝ≥0∞}
    (hC : ∀ z : ℂ, μ (ball z 1) ≤ C) (z₀ : ℂ) (j k : ℤ) : μ (gridSquare r z₀ j k) ≤ C :=
  (measure_mono (gridSquare_subset_ball_gridCenter hr1 z₀ j k)).trans (hC _)

/-- A set with at most one point in each square of the grid has at most `#(gridCover r z₀ w ρ)`
points in `closedBall w ρ`. -/
theorem encard_inter_closedBall_le (hr : 0 < r) {Γ : Set ℂ}
    (hΓ : ∀ j k, (Γ ∩ gridSquare r z₀ j k).Subsingleton) (w : ℂ) (ρ : ℝ) :
    (Γ ∩ closedBall w ρ).encard ≤ (gridCover r z₀ w ρ).card := by
  have hinj : InjOn (gridIndex r z₀) (Γ ∩ closedBall w ρ) := fun a ha b hb hab ↦
    hΓ (gridIndex r z₀ a).1 (gridIndex r z₀ a).2 ⟨ha.1, mem_gridSquare_gridIndex hr z₀ a⟩
      ⟨hb.1, hab ▸ mem_gridSquare_gridIndex hr z₀ b⟩
  have hmaps : gridIndex r z₀ '' (Γ ∩ closedBall w ρ) ⊆ (gridCover r z₀ w ρ : Set (ℤ × ℤ)) := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_gridCover_of_mem (mem_gridSquare_gridIndex hr z₀ a) (mem_closedBall.1 ha.2)
  calc (Γ ∩ closedBall w ρ).encard = (gridIndex r z₀ '' (Γ ∩ closedBall w ρ)).encard :=
        hinj.encard_image.symm
    _ ≤ (gridCover r z₀ w ρ : Set (ℤ × ℤ)).encard := encard_le_encard hmaps
    _ = (gridCover r z₀ w ρ).card := encard_coe_eq_coe_finsetCard _

/-! ## Integrals and masses as sums over the squares -/

/-- `∫ G dμ = ∑_s ∫_s G dμ`, the sum over the squares `s` of a grid of side `r > 0`. -/
theorem lintegral_eq_tsum_gridSquare (hr : 0 < r) (z₀ : ℂ) (μ : Measure ℂ) (G : ℂ → ℝ≥0∞) :
    ∫⁻ z, G z ∂μ = ∑' jk : ℤ × ℤ, ∫⁻ z in gridSquare r z₀ jk.1 jk.2, G z ∂μ := by
  have h := lintegral_iUnion (μ := μ) (fun jk : ℤ × ℤ ↦ measurableSet_gridSquare r z₀ jk.1 jk.2)
    (pairwise_disjoint_gridSquare r z₀) G
  rwa [iUnion_gridSquare hr, Measure.restrict_univ] at h

/-- `μ(A) = ∑_s μ(s ∩ A)`, the sum over the squares `s` of a grid of side `r > 0` (`A` is any
set). -/
theorem measure_eq_tsum_gridSquare (hr : 0 < r) (z₀ : ℂ) (μ : Measure ℂ) (A : Set ℂ) :
    μ A = ∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2 ∩ A) := by
  have h := lintegral_eq_tsum_gridSquare hr z₀ (μ.restrict A) fun _ ↦ 1
  simpa [Measure.restrict_apply (measurableSet_gridSquare r z₀ _ _)] using h

/-! ## Unions of squares -/

/-- The union of the squares of the grid with index in `I`. -/
def gridUnion (r : ℝ) (z₀ : ℂ) (I : Set (ℤ × ℤ)) : Set ℂ :=
  ⋃ jk ∈ I, gridSquare r z₀ jk.1 jk.2

theorem measurableSet_gridUnion (r : ℝ) (z₀ : ℂ) (I : Set (ℤ × ℤ)) :
    MeasurableSet (gridUnion r z₀ I) :=
  MeasurableSet.biUnion (to_countable I) fun jk _ ↦ measurableSet_gridSquare r z₀ jk.1 jk.2

/-- For `r ≤ 0` every union of squares is empty. -/
theorem gridUnion_eq_empty_of_nonpos (hr : r ≤ 0) (z₀ : ℂ) (I : Set (ℤ × ℤ)) :
    gridUnion r z₀ I = ∅ := by
  simp [gridUnion, gridSquare_eq_empty_of_nonpos hr]

theorem mem_gridUnion_iff (hr : 0 < r) {I : Set (ℤ × ℤ)} {z : ℂ} :
    z ∈ gridUnion r z₀ I ↔ gridIndex r z₀ z ∈ I := by
  simp only [gridUnion, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨jk, hjk, hz⟩
    rwa [(mem_gridSquare_iff_gridIndex hr).1 hz]
  · exact fun h ↦ ⟨_, h, mem_gridSquare_gridIndex hr z₀ z⟩

/-- The complement of a union of squares is the union of the other squares. -/
theorem compl_gridUnion (hr : 0 < r) (z₀ : ℂ) (I : Set (ℤ × ℤ)) :
    (gridUnion r z₀ I)ᶜ = gridUnion r z₀ Iᶜ := by
  ext z
  simp [mem_gridUnion_iff hr]

theorem gridSquare_subset_gridUnion {I : Set (ℤ × ℤ)} (h : (j, k) ∈ I) :
    gridSquare r z₀ j k ⊆ gridUnion r z₀ I :=
  subset_biUnion_of_mem (u := fun jk : ℤ × ℤ ↦ gridSquare r z₀ jk.1 jk.2) h

theorem disjoint_gridSquare_gridUnion {I : Set (ℤ × ℤ)} (h : (j, k) ∉ I) :
    Disjoint (gridSquare r z₀ j k) (gridUnion r z₀ I) :=
  Set.disjoint_iUnion₂_right.2 fun _ hjk ↦ gridSquare_disjoint fun e ↦ h (e ▸ hjk)

/-- The restriction of `μ` to a union of squares gives a square of the union its `μ`-mass. -/
theorem restrict_gridUnion_gridSquare_of_mem (μ : Measure ℂ) {I : Set (ℤ × ℤ)}
    (h : (j, k) ∈ I) :
    μ.restrict (gridUnion r z₀ I) (gridSquare r z₀ j k) = μ (gridSquare r z₀ j k) := by
  rw [Measure.restrict_apply (measurableSet_gridSquare r z₀ j k),
    inter_eq_left.2 (gridSquare_subset_gridUnion h)]

/-- The restriction of `μ` to a union of squares gives no mass to the other squares. -/
theorem restrict_gridUnion_gridSquare_of_notMem (μ : Measure ℂ) {I : Set (ℤ × ℤ)}
    (h : (j, k) ∉ I) : μ.restrict (gridUnion r z₀ I) (gridSquare r z₀ j k) = 0 := by
  rw [Measure.restrict_apply (measurableSet_gridSquare r z₀ j k),
    (disjoint_gridSquare_gridUnion h).inter_eq, measure_empty]

/-- **Light squares, masses, general form.**  If the squares of side `r` with index in `I` have
mass `≤ δ`, then their union meets `closedBall w ρ` in a set of mass at most `δ` times the number
of elements of `gridCover r z₀ w ρ`. -/
theorem measure_gridUnion_inter_closedBall_le {μ : Measure ℂ} {I : Set (ℤ × ℤ)}
    {δ : ℝ≥0∞} (hI : ∀ jk ∈ I, μ (gridSquare r z₀ jk.1 jk.2) ≤ δ) (w : ℂ) (ρ : ℝ) :
    μ (gridUnion r z₀ I ∩ closedBall w ρ) ≤ (gridCover r z₀ w ρ).card * δ := by
  rcases le_or_gt r 0 with hr | hr
  · rw [gridUnion_eq_empty_of_nonpos hr, empty_inter, measure_empty]
    exact zero_le
  have h : ∀ j k, μ.restrict (gridUnion r z₀ I) (gridSquare r z₀ j k) ≤ δ := by
    intro j k
    by_cases hjk : (j, k) ∈ I
    · rw [restrict_gridUnion_gridSquare_of_mem μ hjk]
      exact hI (j, k) hjk
    · rw [restrict_gridUnion_gridSquare_of_notMem μ hjk]
      exact zero_le
  have h' := measure_closedBall_le_card_mul hr h w ρ
  rwa [Measure.restrict_apply measurableSet_closedBall, inter_comm] at h'

/-! ## Points chosen in the squares -/

/-- The set of the points `pts j k`, `(j, k) ∈ I`. -/
def gridPoints (pts : ℤ → ℤ → ℂ) (I : Set (ℤ × ℤ)) : Set ℂ :=
  (fun jk : ℤ × ℤ ↦ pts jk.1 jk.2) '' I

/-- Points chosen in different squares are different. -/
theorem injOn_gridPoints {pts : ℤ → ℤ → ℂ} {I : Set (ℤ × ℤ)}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) :
    InjOn (fun jk : ℤ × ℤ ↦ pts jk.1 jk.2) I := by
  intro jk hjk jk' hjk' h
  have h1 := hpts jk hjk
  have h2 := hpts jk' hjk'
  rw [show pts jk.1 jk.2 = pts jk'.1 jk'.2 from h] at h1
  exact (eq_of_mem_gridSquare h1 h2 :)

/-- A set of points chosen one in each square has at most one point in each square. -/
theorem gridPoints_inter_gridSquare_subsingleton {pts : ℤ → ℤ → ℂ} {I : Set (ℤ × ℤ)}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) (j k : ℤ) :
    (gridPoints pts I ∩ gridSquare r z₀ j k).Subsingleton := by
  rintro _ ⟨⟨jk, hjk, rfl⟩, h1⟩ _ ⟨⟨jk', hjk', rfl⟩, h2⟩
  have e1 : jk = (j, k) := eq_of_mem_gridSquare (hpts jk hjk) h1
  have e2 : jk' = (j, k) := eq_of_mem_gridSquare (hpts jk' hjk') h2
  rw [e1, e2]

/-- Comparison of a discretized sum with the sum over the chosen points, from above: if the
squares outside `I` have no mass and those of `I` have mass `≤ C`, then
`∑_s μ(s) G(p_s) ≤ C ∑_{s ∈ I} G(p_s)`. -/
theorem tsum_gridSquare_mul_le {μ : Measure ℂ} {I : Set (ℤ × ℤ)} {pts : ℤ → ℤ → ℂ}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2)
    (hI : ∀ jk ∉ I, μ (gridSquare r z₀ jk.1 jk.2) = 0) {C : ℝ≥0∞}
    (hC : ∀ jk ∈ I, μ (gridSquare r z₀ jk.1 jk.2) ≤ C) (G : ℂ → ℝ≥0∞) :
    ∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2) ≤
      C * ∑' γ : gridPoints pts I, G γ := by
  have hsupp : Function.support
      (fun jk : ℤ × ℤ ↦ μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2)) ⊆ I := by
    intro jk hjk
    by_contra hnot
    exact hjk (by simp [hI jk hnot])
  calc ∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2)
      = ∑' jk : I, μ (gridSquare r z₀ jk.val.1 jk.val.2) * G (pts jk.val.1 jk.val.2) :=
        (tsum_subtype_eq_of_support_subset hsupp).symm
    _ ≤ ∑' jk : I, C * G (pts jk.val.1 jk.val.2) :=
        tsum_le_tsum fun jk ↦ mul_le_mul_left (hC jk.val jk.property) _
    _ = C * ∑' jk : I, G (pts jk.val.1 jk.val.2) := ENNReal.tsum_mul_left
    _ = C * ∑' γ : gridPoints pts I, G γ := by
        rw [gridPoints, tsum_image G (injOn_gridPoints hpts)]

/-- Comparison of a discretized sum with the sum over the chosen points, from below: if the
squares of `I` have mass `≥ δ`, then `δ ∑_{s ∈ I} G(p_s) ≤ ∑_s μ(s) G(p_s)`. -/
theorem le_tsum_gridSquare_mul {μ : Measure ℂ} {I : Set (ℤ × ℤ)} {pts : ℤ → ℤ → ℂ}
    (hpts : ∀ jk ∈ I, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) {δ : ℝ≥0∞}
    (hδ : ∀ jk ∈ I, δ ≤ μ (gridSquare r z₀ jk.1 jk.2)) (G : ℂ → ℝ≥0∞) :
    δ * ∑' γ : gridPoints pts I, G γ ≤
      ∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2) := by
  calc δ * ∑' γ : gridPoints pts I, G γ
      = δ * ∑' jk : I, G (pts jk.val.1 jk.val.2) := by
        rw [gridPoints, tsum_image G (injOn_gridPoints hpts)]
    _ = ∑' jk : I, δ * G (pts jk.val.1 jk.val.2) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' jk : I, μ (gridSquare r z₀ jk.val.1 jk.val.2) * G (pts jk.val.1 jk.val.2) :=
        tsum_le_tsum fun jk ↦ mul_le_mul_left (hδ jk.val jk.property) _
    _ ≤ ∑' jk : ℤ × ℤ, μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2) :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective
          fun jk : ℤ × ℤ ↦ μ (gridSquare r z₀ jk.1 jk.2) * G (pts jk.1 jk.2)

/-! ## Heavy squares and `heavyCount` -/

/-- The indices of the *heavy* squares of the grid: those of `μ`-mass at least `δ`. -/
def heavySet (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) : Set (ℤ × ℤ) :=
  {jk | ENNReal.ofReal δ ≤ μ (gridSquare r z₀ jk.1 jk.2)}

theorem mem_heavySet {μ : Measure ℂ} {δ : ℝ} :
    (j, k) ∈ heavySet μ r z₀ δ ↔ ENNReal.ofReal δ ≤ μ (gridSquare r z₀ j k) :=
  Iff.rfl

theorem notMem_heavySet {μ : Measure ℂ} {δ : ℝ} :
    (j, k) ∉ heavySet μ r z₀ δ ↔ μ (gridSquare r z₀ j k) < ENNReal.ofReal δ := by
  rw [mem_heavySet, not_le]

/-- `n(S) ≤ N²`. -/
theorem heavyCount_le (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) (N : ℕ) (j k : ℤ) :
    heavyCount μ r z₀ δ N j k ≤ N ^ 2 := by
  unfold heavyCount
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_range, sq]

open Classical in
/-- `n(S)` as a double sum of indicators of heavy squares. -/
theorem heavyCount_eq_sum (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) (N : ℕ) (j k : ℤ) :
    heavyCount μ r z₀ δ N j k = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      if ENNReal.ofReal δ ≤ μ (gridSquare r z₀ (j + a) (k + b)) then 1 else 0 := by
  rw [heavyCount, Finset.card_filter, Finset.sum_product]

open Classical in
/-- For `N = 1` the big square is a little square and `n(S) ∈ {0, 1}`. -/
theorem heavyCount_one (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) (j k : ℤ) :
    heavyCount μ r z₀ δ 1 j k = if ENNReal.ofReal δ ≤ μ (gridSquare r z₀ j k) then 1 else 0 := by
  rw [heavyCount_eq_sum]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero]

/-- Splitting a sum over `range (n * N)` into `n` blocks of length `N`. -/
theorem sum_range_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n N : ℕ) :
    ∑ i ∈ Finset.range (n * N), f i =
      ∑ a ∈ Finset.range n, ∑ c ∈ Finset.range N, f (a * N + c) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Splitting a double sum over `range (n * N) × range (n * N)` into `n²` blocks. -/
theorem sum_range_mul_sum_range_mul {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) (n N : ℕ) :
    ∑ i ∈ Finset.range (n * N), ∑ i' ∈ Finset.range (n * N), g i i' =
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range N, ∑ d ∈ Finset.range N,
        g (a * N + c) (b * N + d) := by
  calc ∑ i ∈ Finset.range (n * N), ∑ i' ∈ Finset.range (n * N), g i i'
      = ∑ a ∈ Finset.range n, ∑ c ∈ Finset.range N, ∑ i' ∈ Finset.range (n * N),
          g (a * N + c) i' := sum_range_mul _ n N
    _ = ∑ a ∈ Finset.range n, ∑ c ∈ Finset.range N, ∑ b ∈ Finset.range n, ∑ d ∈ Finset.range N,
          g (a * N + c) (b * N + d) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ sum_range_mul _ n N
    _ = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range N, ∑ d ∈ Finset.range N,
          g (a * N + c) (b * N + d) := Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

/-- **Additivity over blocks**: the big square of `(n N)²` little squares is made of `n²` big
squares of `N²` little squares, and `n(S)` adds up. -/
theorem heavyCount_mul (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) (n N : ℕ) (j k : ℤ) :
    heavyCount μ r z₀ δ (n * N) j k = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      heavyCount μ r z₀ δ N (j + a * N) (k + b * N) := by
  simp only [heavyCount_eq_sum]
  rw [sum_range_mul_sum_range_mul]
  simp only [Nat.cast_add, Nat.cast_mul, add_assoc]

/-- **Additivity over blocks** for the mass of big squares. -/
theorem measure_bigSquare_mul (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (n N : ℕ) (j k : ℤ) :
    μ (bigSquare r z₀ (n * N) j k) = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      μ (bigSquare r z₀ N (j + a * N) (k + b * N)) := by
  simp only [measure_bigSquare]
  rw [sum_range_mul_sum_range_mul]
  simp only [Nat.cast_add, Nat.cast_mul, add_assoc]

/-- **`n(S)` as a number of heavy squares**: the number of heavy indices in the block
`[j, j + N) × [k, k + N)`. -/
theorem heavyCount_eq_encard (μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) (N : ℕ) (j k : ℤ) :
    (heavyCount μ r z₀ δ N j k : ℕ∞) =
      (heavySet μ r z₀ δ ∩ (Ico j (j + N) ×ˢ Ico k (k + N))).encard := by
  classical
  set B : Finset (ℕ × ℕ) := (Finset.range N ×ˢ Finset.range N).filter fun ab : ℕ × ℕ ↦
    ENNReal.ofReal δ ≤ μ (gridSquare r z₀ (j + ab.1) (k + ab.2)) with hB
  have hmemB : ∀ a b : ℕ, (a, b) ∈ B ↔ (a < N ∧ b < N) ∧ (j + a, k + b) ∈ heavySet μ r z₀ δ := by
    intro a b
    simp only [hB, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    rfl
  have hcard : heavyCount μ r z₀ δ N j k = B.card := by
    unfold heavyCount
    congr
  have himg : heavySet μ r z₀ δ ∩ (Ico j (j + N) ×ˢ Ico k (k + N)) =
      (fun ab : ℕ × ℕ ↦ ((j + ab.1, k + ab.2) : ℤ × ℤ)) '' (B : Set (ℕ × ℕ)) := by
    ext ⟨j', k'⟩
    constructor
    · rintro ⟨hheavy, ⟨hj1, hj2⟩, hk1, hk2⟩
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hj1)
      obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk1)
      have ej : j' = j + a := by omega
      have ek : k' = k + b := by omega
      subst ej ek
      exact ⟨(a, b), Finset.mem_coe.2 ((hmemB a b).2 ⟨⟨by omega, by omega⟩, hheavy⟩), rfl⟩
    · rintro ⟨⟨a, b⟩, hab, h⟩
      obtain ⟨⟨ha, hb⟩, hheavy⟩ := (hmemB a b).1 (Finset.mem_coe.1 hab)
      rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hheavy, ⟨by omega, by omega⟩, by omega, by omega⟩
  have hinj : InjOn (fun ab : ℕ × ℕ ↦ ((j + ab.1, k + ab.2) : ℤ × ℤ)) (B : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    simp only [Prod.mk.injEq, add_right_inj, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2
  rw [himg, hinj.encard_image, encard_coe_eq_coe_finsetCard, hcard]

/-- **`n(S)` as a number of points.** If a point `pts j k` is chosen in every heavy square, then
`n(S)` is the number of chosen points in the big square `S`. -/
theorem encard_gridPoints_inter_bigSquare {μ : Measure ℂ} {δ : ℝ} {pts : ℤ → ℤ → ℂ}
    (hpts : ∀ jk ∈ heavySet μ r z₀ δ, pts jk.1 jk.2 ∈ gridSquare r z₀ jk.1 jk.2) (N : ℕ)
    (j k : ℤ) :
    (gridPoints pts (heavySet μ r z₀ δ) ∩ bigSquare r z₀ N j k).encard =
      heavyCount μ r z₀ δ N j k := by
  have hblock : ∀ jk ∈ heavySet μ r z₀ δ, pts jk.1 jk.2 ∈ bigSquare r z₀ N j k ↔
      jk ∈ Ico j (j + N) ×ˢ Ico k (k + N) := fun jk hjk ↦ by
    have hr := pos_of_mem_gridSquare (hpts jk hjk)
    rw [mem_bigSquare_iff_gridIndex hr, (mem_gridSquare_iff_gridIndex hr).1 (hpts jk hjk)]
    rfl
  have himg : gridPoints pts (heavySet μ r z₀ δ) ∩ bigSquare r z₀ N j k =
      (fun jk : ℤ × ℤ ↦ pts jk.1 jk.2) ''
        (heavySet μ r z₀ δ ∩ (Ico j (j + N) ×ˢ Ico k (k + N))) := by
    ext c
    constructor
    · rintro ⟨⟨jk, hjk, rfl⟩, hc⟩
      exact ⟨jk, ⟨hjk, (hblock jk hjk).1 hc⟩, rfl⟩
    · rintro ⟨jk, ⟨hjk, hc⟩, rfl⟩
      exact ⟨⟨jk, hjk, rfl⟩, (hblock jk hjk).2 hc⟩
  rw [himg, ((injOn_gridPoints hpts).mono inter_subset_left).encard_image, heavyCount_eq_encard]

end SM
