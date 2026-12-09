/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.Bridge

/-!
# M07 — The "if" direction of the printed Theorem is false (N-01)

The Theorem of p. 561 states that a measure `μ` is sampling for `𝓕^p_φ` if and only if
`sup_z μ(D(z, 1)) < ∞` and there are a grid of side `r`, an integer `N` and `δ > 0` with
`inf_S n(S) / ∫_S Δφ > 1 / (2π)` (condition (1)).  The "if" part is false.

## The counterexample

`φ(z) = |z|²`, so `Δφ = 4` (`isBoundedLapWeight_normSq`), the grid of side `1` with a vertex at
`0`, and `μ = ∑_{j,k ∈ ℤ} δ_{b_{j,k}}` (`cexMeasure`), with one atom in each unit square
`[j, j + 1) × [k, k + 1)`:

* `b_{j,k} = (j + 1 - ε_{j,k}) + (k + 1/2) i` if `j` is even,
* `b_{j,k} = (j + ε_{j,k}) + (k + 1/2) i` if `j` is odd,

where `ε_{j,k} = 1 / (4 + |j| + |k|)` (`cexEps`, `cexPoint`).  The atoms of the squares `(2a, k)`
and `(2a + 1, k)` straddle the line `x = 2a + 1`, at mutual distance
`ε_{2a,k} + ε_{2a+1,k}`, which tends to `0` at infinity.  Then

* `μ(D(z, 1)) ≤ 9` for every `z` (`cexMeasure_ball_le`);
* every unit square has mass `≥ 1`, so with `r = N = δ = 1` every square is heavy and
  `n(S) / ∫_S Δφ = 1/4 > 1/(2π)` (`densityCondition_cexMeasure`);
* a `σ`-separated subset `Γ` of the atoms contains at most one atom of each pair that lies far
  enough to the right; the rectangles `[2a, 2a + 2) × [k, k + 1)` (`cexRect`) have area `2` and are
  pairwise disjoint, so `#(Γ ∩ D(z, R)) ≤ π (R + 3)² / 2` for suitable `z`, and the lower density
  of `Γ` is at most `1/7 < 1/(2π)` (`lowerDensity_le_of_subset_cexSet`).  By Theorem A the atoms
  are not a sampling sequence (`not_isSamplingSeq_cexSet`).

The main result is `printed_theorem_false`.  See `blueprint/M07_Counterexample.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-! ## The Bargmann–Fock weight -/

/-- Converse of `IsBoundedLapWeight.toBD`: a weight of [OS98] (normalisation `∂²/∂z∂z̄ = Δ/4`) is
a weight of this paper after multiplying the Laplacian measure by `4`. -/
theorem IsBoundedLapWeight.of_bd {φ : ℂ → ℝ} {ν' : Measure ℂ} {m' M' : ℝ}
    (hφ : BD.IsBoundedLapWeight φ ν' m' M') :
    IsBoundedLapWeight φ ((4 : ℝ≥0∞) • ν') (4 * m') (4 * M') := by
  have h4 : ENNReal.ofReal 4 = 4 := ENNReal.ofReal_ofNat 4
  refine ⟨⟨hφ.subharmonic.continuous, ⟨fun x ↦ ?_⟩, fun χ hχ hχc ↦ ?_⟩, by linarith [hφ.hm],
    by linarith [hφ.hmM], fun E hE ↦ ?_, fun E hE ↦ ?_⟩
  · have := hφ.subharmonic.locallyFinite
    obtain ⟨s, hs, hfin⟩ := ν'.finiteAt_nhds x
    refine ⟨s, hs, ?_⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by norm_num) hfin
  · rw [integral_smul_measure, ← hφ.subharmonic.laplacian_eq χ hχ hχc, ENNReal.toReal_ofNat,
      smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [BD.paperLap]
    ring
  · rw [smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by norm_num), h4, mul_assoc]
    gcongr
    exact hφ.measure_ge E hE
  · rw [smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by norm_num), h4, mul_assoc]
    gcongr
    exact hφ.measure_le E hE

/-- The classical Bargmann–Fock weight `φ = |z|²`: `Δφ = 4`. -/
theorem isBoundedLapWeight_normSq :
    IsBoundedLapWeight (fun z : ℂ ↦ ‖z‖ ^ 2) ((4 : ℝ≥0∞) • volume) 4 4 := by
  simpa using IsBoundedLapWeight.of_bd (BD.isBoundedLapWeight_quadratic one_pos)

/-! ## Auxiliary measure-theoretic facts -/

/-- The measure `∑_{γ ∈ Γ} δ_γ` counts the points of `Γ`. -/
private theorem countMeasure_apply_eq_encard (Γ : Set ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    countMeasure Γ s = (Γ ∩ s).encard := by
  have h : ∀ γ : Γ, Measure.dirac (γ : ℂ) s = (Subtype.val ⁻¹' s : Set Γ).indicator 1 γ :=
    fun γ ↦ Measure.dirac_apply' _ hs
  rw [countMeasure, Measure.sum_apply _ hs]
  simp_rw [h]
  rw [← tsum_subtype]
  simp only [Pi.one_apply]
  rw [ENNReal.tsum_set_one, ← Subtype.image_preimage_coe, Subtype.val_injective.encard_image]

/-- The area of a half-open rectangle. -/
private theorem volume_preimage_Ico_prod (a b c d : ℝ) :
    volume (Complex.measurableEquivRealProd ⁻¹' (Ico a b ×ˢ Ico c d)) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]

/-- The area of a disc. -/
private theorem volume_ball_eq_ofReal (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    volume (ball z R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hR, mul_comm,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

/-- The squares of the unit grid with a vertex at `0`. -/
private theorem gridSquare_one_zero_eq (j k : ℤ) :
    gridSquare 1 0 j k =
      Complex.measurableEquivRealProd ⁻¹' (Ico (j : ℝ) (j + 1) ×ˢ Ico (k : ℝ) (k + 1)) := by
  ext z
  simp [gridSquare, and_assoc]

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
theorem cexEps_pos (j k : ℤ) : 0 < cexEps j k := by
  unfold cexEps
  positivity

/-- `ε_{j,k} ≤ 1/4`. -/
theorem cexEps_le (j k : ℤ) : cexEps j k ≤ 1 / 4 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [abs_nonneg (j : ℝ), abs_nonneg (k : ℝ)])

/-- `ε_{j,k} < σ/2` as soon as `|j| > 2/σ`. -/
theorem cexEps_lt {σ : ℝ} (hσ : 0 < σ) {j : ℤ} (hj : 2 / σ < |(j : ℝ)|) (k : ℤ) :
    cexEps j k < σ / 2 := by
  rw [div_lt_iff₀ hσ] at hj
  rw [cexEps, div_lt_iff₀ (by positivity)]
  nlinarith [abs_nonneg (k : ℝ)]

/-- The atom `b_{j,k}` is at mid-height in its unit square. -/
theorem cexPoint_im (j k : ℤ) : (cexPoint j k).im = k + 1 / 2 :=
  rfl

/-- The atom `b_{j,k}` lies in the open strip `j < Re z < j + 1`. -/
theorem cexPoint_re_mem (j k : ℤ) : (j : ℝ) < (cexPoint j k).re ∧ (cexPoint j k).re < j + 1 := by
  have h0 := cexEps_pos j k
  have h1 := cexEps_le j k
  simp only [cexPoint]
  split_ifs <;> constructor <;> linarith

/-- The atom `b_{j,k}` is at distance `ε_{j,k}` from the line `x = 2 ⌊j/2⌋ + 1`. -/
theorem abs_cexPoint_re_sub (j k : ℤ) :
    |(cexPoint j k).re - (2 * ((j / 2 : ℤ) : ℝ) + 1)| = cexEps j k := by
  have h0 := cexEps_pos j k
  simp only [cexPoint]
  split_ifs with h
  · have hj : j = 2 * (j / 2) := by
      rw [Int.even_iff] at h
      omega
    have hj' : (j : ℝ) = 2 * ((j / 2 : ℤ) : ℝ) := by exact_mod_cast hj
    rw [← hj', show (j : ℝ) + 1 - cexEps j k - (j + 1) = -cexEps j k by ring, abs_neg,
      abs_of_pos h0]
  · have hj : j = 2 * (j / 2) + 1 := by
      rw [Int.even_iff] at h
      omega
    have hj' : (j : ℝ) = 2 * ((j / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hj
    rw [← hj', add_sub_cancel_left, abs_of_pos h0]

/-- The atom `b_{j,k}` lies in the unit square of index `(j, k)`. -/
theorem cexPoint_mem_gridSquare (j k : ℤ) : cexPoint j k ∈ gridSquare 1 0 j k := by
  obtain ⟨h1, h2⟩ := cexPoint_re_mem j k
  simp only [gridSquare, mem_ofPred_eq, sub_zero, one_mul, cexPoint_im]
  exact ⟨h1.le, h2, by linarith, by linarith⟩

/-! ## Conditions (i) and (ii) of the printed Theorem hold -/

/-- Every unit square of the grid contains an atom. -/
theorem one_le_cexMeasure_gridSquare (j k : ℤ) : 1 ≤ cexMeasure (gridSquare 1 0 j k) := by
  have hmem : cexPoint j k ∈ cexSet := ⟨(j, k), rfl⟩
  calc (1 : ℝ≥0∞) = Measure.dirac (cexPoint j k) (gridSquare 1 0 j k) :=
        (Measure.dirac_apply_of_mem (cexPoint_mem_gridSquare j k)).symm
    _ ≤ ∑' γ : cexSet, Measure.dirac (γ : ℂ) (gridSquare 1 0 j k) :=
        le_tsum (fun γ : cexSet ↦ Measure.dirac (γ : ℂ) (gridSquare 1 0 j k)) ⟨_, hmem⟩
    _ ≤ cexMeasure (gridSquare 1 0 j k) := Measure.le_sum_apply _ _

/-- Condition (i): `μ(D(z, 1)) ≤ 9`. -/
theorem cexMeasure_ball_le (z : ℂ) : cexMeasure (ball z 1) ≤ ((9 : ℝ≥0) : ℝ≥0∞) := by
  have hsub : cexSet ∩ ball z 1 ⊆ (fun jk : ℤ × ℤ ↦ cexPoint jk.1 jk.2) ''
      ((Finset.Icc (⌊z.re⌋ - 1) (⌊z.re⌋ + 1) ×ˢ Finset.Icc (⌊z.im⌋ - 1) (⌊z.im⌋ + 1) :
        Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro _ ⟨⟨⟨j, k⟩, rfl⟩, hjk⟩
    refine ⟨(j, k), ?_, rfl⟩
    have hre : |(cexPoint j k - z).re| < 1 :=
      (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hjk)
    have him : |(cexPoint j k - z).im| < 1 :=
      (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hjk)
    rw [Complex.sub_re, abs_lt] at hre
    rw [Complex.sub_im, cexPoint_im, abs_lt] at him
    obtain ⟨h1, h2⟩ := cexPoint_re_mem j k
    have hn1 : (⌊z.re⌋ : ℝ) ≤ z.re := Int.floor_le _
    have hn2 : z.re < ⌊z.re⌋ + 1 := Int.lt_floor_add_one _
    have hm1 : (⌊z.im⌋ : ℝ) ≤ z.im := Int.floor_le _
    have hm2 : z.im < ⌊z.im⌋ + 1 := Int.lt_floor_add_one _
    have a1 : (j : ℝ) < ⌊z.re⌋ + 2 := by linarith
    have a2 : (⌊z.re⌋ : ℝ) - 2 < j := by linarith
    have a3 : (k : ℝ) < ⌊z.im⌋ + 2 := by linarith
    have a4 : (⌊z.im⌋ : ℝ) - 2 < k := by linarith
    have b1 : j < ⌊z.re⌋ + 2 := by exact_mod_cast a1
    have b2 : ⌊z.re⌋ - 2 < j := by exact_mod_cast a2
    have b3 : k < ⌊z.im⌋ + 2 := by exact_mod_cast a3
    have b4 : ⌊z.im⌋ - 2 < k := by exact_mod_cast a4
    simp only [Finset.coe_product, Finset.coe_Icc, mem_prod, mem_Icc]
    omega
  have hcard : (cexSet ∩ ball z 1).encard ≤ 9 := by
    refine (encard_le_encard hsub).trans ((encard_image_le _ _).trans ?_)
    rw [encard_coe_eq_coe_finsetCard, Finset.card_product, Int.card_Icc, Int.card_Icc,
      show ⌊z.re⌋ + 1 + 1 - (⌊z.re⌋ - 1) = 3 by ring,
      show ⌊z.im⌋ + 1 + 1 - (⌊z.im⌋ - 1) = 3 by ring]
    rfl
  rw [cexMeasure, countMeasure_apply_eq_encard _ measurableSet_ball]
  calc ((cexSet ∩ ball z 1).encard : ℝ≥0∞) ≤ ((9 : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 hcard
    _ = ((9 : ℝ≥0) : ℝ≥0∞) := by simp

/-- Condition (ii): the density condition (1) holds for the unit grid with `N = 1`, `δ = 1`:
every unit square is heavy and `n(S) / ∫_S Δφ = 1/4 > 1/(2π)`. -/
theorem densityCondition_cexMeasure :
    DensityCondition ((4 : ℝ≥0∞) • volume) cexMeasure 1 0 1 1 := by
  have hcount : ∀ j k : ℤ, heavyCount cexMeasure 1 0 1 1 j k = 1 := by
    intro j k
    rw [heavyCount, Finset.filter_true_of_mem]
    · simp
    · intro ab _
      rw [ENNReal.ofReal_one]
      exact one_le_cexMeasure_gridSquare _ _
  have hvol : ∀ j k : ℤ, ((4 : ℝ≥0∞) • volume) (bigSquare 1 0 1 j k) = 4 := by
    intro j k
    have h : bigSquare 1 0 1 j k = gridSquare 1 0 j k := by simp [bigSquare]
    rw [h, gridSquare_one_zero_eq, smul_apply, smul_eq_mul, volume_preimage_Ico_prod]
    simp
  have hcrit : criticalDensity < 1 / 4 := by
    have h4 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [criticalDensity, h4, ENNReal.ofReal_lt_ofReal_iff (by norm_num),
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three]
  refine hcrit.trans_le (le_iInf fun j ↦ le_iInf fun k ↦ ?_)
  rw [hcount, hvol, Nat.cast_one]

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
theorem mem_cexRect_iff {w : ℂ} {p : ℤ × ℤ} : w ∈ cexRect p ↔ cexPair w = p := by
  simp only [cexRect, cexPair, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod,
    mem_Ico, Prod.ext_iff, Int.floor_eq_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩

/-- The rectangles are measurable. -/
theorem measurableSet_cexRect (p : ℤ × ℤ) : MeasurableSet (cexRect p) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

/-- The rectangles have area `2`. -/
theorem volume_cexRect (p : ℤ × ℤ) : volume (cexRect p) = 2 := by
  rw [cexRect, volume_preimage_Ico_prod]
  simp

/-- The rectangles have diameter `√5 < 3`. -/
theorem dist_lt_three_of_mem_cexRect {p : ℤ × ℤ} {u w : ℂ} (hu : u ∈ cexRect p)
    (hw : w ∈ cexRect p) : dist u w < 3 := by
  simp only [cexRect, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod,
    mem_Ico] at hu hw
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hw
  have hre : |(u - w).re| < 2 := by
    rw [Complex.sub_re, abs_lt]
    constructor <;> linarith
  have him : |(u - w).im| < 1 := by
    rw [Complex.sub_im, abs_lt]
    constructor <;> linarith
  rw [dist_eq_norm]
  linarith [Complex.norm_le_abs_re_add_abs_im (u - w)]

/-- The atom `b_{j,k}` lies in the rectangle of index `(⌊j/2⌋, k)`: the atoms `b_{2a,k}` and
`b_{2a+1,k}` lie in the rectangle of index `(a, k)`. -/
theorem cexPair_cexPoint (j k : ℤ) : cexPair (cexPoint j k) = (j / 2, k) := by
  obtain ⟨h1, h2⟩ := cexPoint_re_mem j k
  have h3 : 2 * (j / 2) ≤ j := by omega
  have h4 : j ≤ 2 * (j / 2) + 1 := by omega
  have h3' : 2 * ((j / 2 : ℤ) : ℝ) ≤ j := by exact_mod_cast h3
  have h4' : (j : ℝ) ≤ 2 * ((j / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast h4
  simp only [cexPair, Prod.mk.injEq, Int.floor_eq_iff, cexPoint_im]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Packing: if the rectangles of indices in `P` are contained in `U`, then `2 #P ≤ |U|`, because
they are pairwise disjoint of area `2`. -/
theorem encard_mul_two_le_volume_of_cexRect_subset {P : Set (ℤ × ℤ)} {U : Set ℂ}
    (hP : ∀ p ∈ P, cexRect p ⊆ U) : (P.encard : ℝ≥0∞) * 2 ≤ volume U := by
  have hdisj : P.PairwiseDisjoint cexRect := fun p _ q _ hpq ↦
    Set.disjoint_left.2 fun w hw hw' ↦
      hpq ((mem_cexRect_iff.1 hw).symm.trans (mem_cexRect_iff.1 hw'))
  calc (P.encard : ℝ≥0∞) * 2 = ∑' p : P, volume (cexRect p) := by
        simp_rw [volume_cexRect]
        rw [ENNReal.tsum_set_const]
    _ = volume (⋃ p ∈ P, cexRect p) :=
        (measure_biUnion P.to_countable hdisj fun p _ ↦ measurableSet_cexRect p).symm
    _ ≤ volume U := measure_mono (iUnion₂_subset hP)

/-- Two atoms `b_{j,k}`, `b_{j',k'}` in the same rectangle with `j, j' > 2/σ` are at distance
`< σ`: both are within `ε < σ/2` of the centre line of the rectangle, at the same height. -/
theorem dist_cexPoint_lt {σ : ℝ} (hσ : 0 < σ) {j j' k k' : ℤ} (hj : 2 / σ < (j : ℝ))
    (hj' : 2 / σ < (j' : ℝ)) (h : cexPair (cexPoint j k) = cexPair (cexPoint j' k')) :
    dist (cexPoint j k) (cexPoint j' k') < σ := by
  rw [cexPair_cexPoint, cexPair_cexPoint, Prod.mk.injEq] at h
  obtain ⟨hjj, rfl⟩ := h
  have h1 := abs_cexPoint_re_sub j k
  have h2 := abs_cexPoint_re_sub j' k
  rw [← hjj] at h2
  have e1 : cexEps j k < σ / 2 := cexEps_lt hσ (hj.trans_le (le_abs_self _)) k
  have e2 : cexEps j' k < σ / 2 := cexEps_lt hσ (hj'.trans_le (le_abs_self _)) k
  rw [← h1, abs_lt] at e1
  rw [← h2, abs_lt] at e2
  rw [Complex.dist_of_im_eq (by rw [cexPoint_im, cexPoint_im]), Real.dist_eq, abs_lt]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-! ## The atoms are not a sampling sequence -/

/-- A `σ`-separated set of atoms has at most `π (R + 3)² / 2` points in the disc of radius `R`
centred at `R + 1 + 2/σ`. -/
theorem encard_cexSet_inter_ball_mul_two_le {Γ : Set ℂ} (hΓ : Γ ⊆ cexSet) {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → σ ≤ dist a b) (R : ℝ) :
    ((Γ ∩ ball ((R + 1 + 2 / σ : ℝ) : ℂ) R).encard : ℝ≥0∞) * 2 ≤
      volume (ball ((R + 1 + 2 / σ : ℝ) : ℂ) (R + 3)) := by
  have hfar : ∀ j k : ℤ, cexPoint j k ∈ ball ((R + 1 + 2 / σ : ℝ) : ℂ) R → 2 / σ < (j : ℝ) := by
    intro j k hjk
    have h1 := (cexPoint_re_mem j k).2
    have h2 : |(cexPoint j k - ((R + 1 + 2 / σ : ℝ) : ℂ)).re| < R :=
      (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hjk)
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h2
    linarith [h2.1]
  have hinj : InjOn cexPair (Γ ∩ ball ((R + 1 + 2 / σ : ℝ) : ℂ) R) := by
    intro w hw w' hw' hww'
    obtain ⟨⟨j, k⟩, rfl⟩ := hΓ hw.1
    obtain ⟨⟨j', k'⟩, rfl⟩ := hΓ hw'.1
    by_contra hne
    exact absurd (hsep _ hw.1 _ hw'.1 hne)
      (not_le.2 (dist_cexPoint_lt hσ (hfar j k hw.2) (hfar j' k' hw'.2) hww'))
  rw [← hinj.encard_image]
  refine encard_mul_two_le_volume_of_cexRect_subset ?_
  rintro _ ⟨w, hw, rfl⟩ u hu
  have hd : dist u w < 3 := dist_lt_three_of_mem_cexRect hu (mem_cexRect_iff.2 rfl)
  have hw2 : dist w ((R + 1 + 2 / σ : ℝ) : ℂ) < R := mem_ball.1 hw.2
  rw [mem_ball]
  linarith [dist_triangle u w ((R + 1 + 2 / σ : ℝ) : ℂ)]

/-- A uniformly separated set of atoms has lower density at most `1/7 < 1/(2π)`. -/
theorem lowerDensity_le_of_subset_cexSet {Γ : Set ℂ} (hΓ : Γ ⊆ cexSet) (hsep : IsSeparated Γ) :
    lowerDensity ((4 : ℝ≥0∞) • volume) Γ ≤ ENNReal.ofReal (1 / 7) := by
  obtain ⟨σ, hσ, hsep⟩ := hsep
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop (50 : ℝ)] with R hR
  refine iInf_le_of_le ((R + 1 + 2 / σ : ℝ) : ℂ) (ENNReal.div_le_of_le_mul ?_)
  have hcount := encard_cexSet_inter_ball_mul_two_le hΓ hσ hsep R
  rw [volume_ball_eq_ofReal _ (by linarith)] at hcount
  have hrhs : ENNReal.ofReal (1 / 7 * (4 * (Real.pi * R ^ 2)) * 2) =
      ENNReal.ofReal (1 / 7) * (4 * ENNReal.ofReal (Real.pi * R ^ 2)) * 2 := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have h7 : 7 * (R + 3) ^ 2 ≤ 8 * R ^ 2 := by nlinarith
  have hle : Real.pi * (R + 3) ^ 2 ≤ 1 / 7 * (4 * (Real.pi * R ^ 2)) * 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h7 Real.pi_pos.le]
  refine (ENNReal.mul_le_mul_iff_left (c := 2) (by norm_num) (by norm_num)).1 ?_
  rw [smul_apply, smul_eq_mul, volume_ball_eq_ofReal _ (by linarith), ← hrhs]
  exact hcount.trans (ENNReal.ofReal_le_ofReal hle)

/-- The atoms are not a sampling sequence for the Bargmann–Fock space `𝓕^p_{|z|²}`. -/
theorem not_isSamplingSeq_cexSet {p : ℝ} (hp : 1 ≤ p) :
    ¬ IsSamplingSeq (fun z : ℂ ↦ ‖z‖ ^ 2) p cexSet := by
  intro h
  obtain ⟨-, Γ, hΓ, hsep, hdens⟩ := (theoremA isBoundedLapWeight_normSq hp cexSet).1 h
  have hlt : ENNReal.ofReal (1 / 7) < criticalDensity := by
    rw [criticalDensity, ENNReal.ofReal_lt_ofReal_iff (by positivity),
      div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.pi_lt_d2]
  exact absurd hdens (not_lt.2 ((lowerDensity_le_of_subset_cexSet hΓ hsep).trans hlt.le))

/-- **The "if" direction of the printed Theorem (p. 561) is false** (N-01). -/
theorem printed_theorem_false :
    ∃ μ : Measure ℂ, (∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C) ∧
      DensityCondition ((4 : ℝ≥0∞) • volume) μ 1 0 1 1 ∧
      ∀ p : ℝ, 1 ≤ p → ¬ IsSamplingMeasure (fun z : ℂ ↦ ‖z‖ ^ 2) p μ :=
  ⟨cexMeasure, ⟨9, cexMeasure_ball_le⟩, densityCondition_cexMeasure,
    fun _ hp ↦ not_isSamplingSeq_cexSet hp⟩

end SM
