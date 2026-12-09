/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.Grid

/-!
# M05 — Points where a measure has mass at all scales

The union `lightUnion μ ε` of the dyadic squares of side `2^{-k}` whose `μ`-mass is `< ε 8^{-k}`
carries little mass in every unit disc, and at every point outside it `μ` has mass at all
scales, uniformly.

## Main statements

* `SM.lightUnion_eq`: `lightUnion μ ε` is the union over `k` of the unions `gridUnion` of the
  light squares of level `k` (`lightSet μ ε k`).
* `SM.measurableSet_lightUnion`.
* `SM.measure_lightUnion_inter_ball_le`: `μ(lightUnion μ ε ∩ D(w,1)) ≤ 18 ε`, for every measure.
* `SM.exists_le_measure_ball_of_notMem_lightUnion`: outside `lightUnion μ ε`, `μ(D(z,η)) ≥ δ(η)`.

See `blueprint/M05_Profile.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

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
    lightUnion μ ε = ⋃ k : ℕ, gridUnion ((1 / 2 : ℝ) ^ k) 0 (lightSet μ ε k) := by
  ext z
  simp [lightUnion, lightSet, gridUnion]

/-- The union of the light dyadic squares is measurable. -/
theorem measurableSet_lightUnion (μ : Measure ℂ) (ε : ℝ) : MeasurableSet (lightUnion μ ε) := by
  rw [lightUnion_eq]
  exact MeasurableSet.iUnion fun k ↦ measurableSet_gridUnion _ _ _

/-- The light squares of level `k` meet a unit disc in a set of mass `≤ 9 ε 2^{-k}` (at most
`9 · 4^k` of them meet the disc, each of mass `< ε 8^{-k}`). -/
theorem measure_gridUnion_lightSet_inter_ball_le (μ : Measure ℂ) (ε : ℝ) (k : ℕ) (w : ℂ) :
    μ (gridUnion ((1 / 2 : ℝ) ^ k) 0 (lightSet μ ε k) ∩ ball w 1) ≤
      ENNReal.ofReal (9 * ε) * 2⁻¹ ^ k := by
  have e : (9 * 4 ^ k : ℝ) * (ε * (1 / 8 : ℝ) ^ k) = 9 * ε * (1 / 2 : ℝ) ^ k := by
    rw [show (1 / 2 : ℝ) ^ k = 4 ^ k * (1 / 8) ^ k by rw [← mul_pow]; norm_num]
    ring
  have h2 : ENNReal.ofReal ((1 / 2 : ℝ) ^ k) = 2⁻¹ ^ k := by
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  calc μ (gridUnion ((1 / 2 : ℝ) ^ k) 0 (lightSet μ ε k) ∩ ball w 1)
      ≤ μ (gridUnion ((1 / 2 : ℝ) ^ k) 0 (lightSet μ ε k) ∩ closedBall w 1) :=
        measure_mono (inter_subset_inter_right _ ball_subset_closedBall)
    _ ≤ (gridCover ((1 / 2 : ℝ) ^ k) 0 w 1).card * ENNReal.ofReal (ε * (1 / 8 : ℝ) ^ k) := by
        have h : ∀ j l, μ.restrict (gridUnion ((1 / 2 : ℝ) ^ k) 0 (lightSet μ ε k))
            (gridSquare ((1 / 2 : ℝ) ^ k) 0 j l) ≤ ENNReal.ofReal (ε * (1 / 8 : ℝ) ^ k) := by
          intro j l
          by_cases hjl : (j, l) ∈ lightSet μ ε k
          · rw [restrict_gridUnion_gridSquare_of_mem μ hjl]
            exact le_of_lt hjl
          · rw [restrict_gridUnion_gridSquare_of_notMem μ hjl]
            exact zero_le
        have h' := measure_closedBall_le_card_mul (by positivity) h w 1
        rwa [Measure.restrict_apply measurableSet_closedBall, inter_comm] at h'
    _ ≤ ((9 * 4 ^ k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ε * (1 / 8 : ℝ) ^ k) := by
        gcongr
        exact card_gridCover_dyadic_le k 0 w
    _ = ENNReal.ofReal (9 * ε) * 2⁻¹ ^ k := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        rw [e, ENNReal.ofReal_mul' (by positivity), h2]

/-- The light squares carry little mass: `μ(L ∩ D(w,1)) ≤ 18 ε` (at most `9 · 4^k` squares of
level `k` meet a unit disc). -/
theorem measure_lightUnion_inter_ball_le (μ : Measure ℂ) (ε : ℝ) (w : ℂ) :
    μ (lightUnion μ ε ∩ ball w 1) ≤ ENNReal.ofReal (18 * ε) := by
  calc μ (lightUnion μ ε ∩ ball w 1)
      = μ (⋃ k : ℕ, gridUnion ((1 / 2 : ℝ) ^ k) 0 (lightSet μ ε k) ∩ ball w 1) := by
        rw [lightUnion_eq, iUnion_inter]
    _ ≤ ∑' k : ℕ, μ (gridUnion ((1 / 2 : ℝ) ^ k) 0 (lightSet μ ε k) ∩ ball w 1) :=
        measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (9 * ε) * 2⁻¹ ^ k :=
        tsum_le_tsum fun k ↦ measure_gridUnion_lightSet_inter_ball_le μ ε k w
    _ = ENNReal.ofReal (9 * ε) * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    _ = ENNReal.ofReal (18 * ε) := by
        rw [show 18 * ε = 9 * ε * 2 by ring, ENNReal.ofReal_mul' zero_le_two,
          ENNReal.ofReal_ofNat]

/-- Outside the light squares `μ` has mass at every scale, uniformly. -/
theorem exists_le_measure_ball_of_notMem_lightUnion (μ : Measure ℂ) {ε : ℝ} (hε : 0 < ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, z ∉ lightUnion μ ε → ENNReal.ofReal δ ≤ μ (ball z η) := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hη hs) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [lt_div_iff₀ hs] at hk
  have hr : (0 : ℝ) < (1 / 2) ^ k := by positivity
  refine ⟨ε * (1 / 8 : ℝ) ^ k, by positivity, fun z hz ↦ ?_⟩
  have hzs := mem_gridSquare_gridIndex hr 0 z
  have hheavy : ENNReal.ofReal (ε * (1 / 8 : ℝ) ^ k) ≤
      μ (gridSquare ((1 / 2 : ℝ) ^ k) 0 (gridIndex ((1 / 2 : ℝ) ^ k) 0 z).1
        (gridIndex ((1 / 2 : ℝ) ^ k) 0 z).2) := by
    by_contra h
    exact hz (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨not_le.1 h, hzs⟩⟩⟩⟩)
  exact hheavy.trans (measure_mono ((gridSquare_subset_closedBall hzs).trans
    (closedBall_subset_ball (by linarith))))

end SM
