/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.Discretization

/-!
# M09, part 3 — From blocks to discs

Step 4 of `blueprint/M09_GridSufficiency.md`.  Suppose that for every block `S` of `K × K` little
squares of the reference grid (side `r`, vertex `0`) some translate `S_t = S + t`, `t ∈ [0, r)²`,
satisfies `c ν(S_t) ≤ #(Γ ∩ S⁺)`, where `S⁺` is `S` enlarged by one little square on the left
and below and two on the right and above.  The cells `gridSquare ((K + 3) r) 0 a b` tile the
plane; the cell of index `(a, b)` is the enlarged block `S⁺` of the block of indices
`((K + 3) a + 1, (K + 3) b + 1)` and contains its translates `S_t`.  Summing over the cells
contained in a disc `D(z, R)` gives `c (1 - 2η) ν(D(z, R)) ≤ #(Γ ∩ D(z, R))` for `R` large, where
`η ≥ 6 M / (m (K + 3))` accounts for the part of a cell outside `S_t` and for the cells near the
boundary of the disc.  Hence `c (1 - 2η) ≤ D⁻(Γ)`.

Nothing here refers to the measure `μ`: the input is the counting inequality for the blocks.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-- Absorption in `ℝ≥0∞`: `x ≤ y + η x` with `x < ∞` gives `(1 - η) x ≤ y`. -/
theorem ofReal_one_sub_mul_le {x y : ℝ≥0∞} {η : ℝ} (hη : 0 ≤ η)
    (h : x ≤ y + ENNReal.ofReal η * x) (hx : x ≠ ⊤) : ENNReal.ofReal (1 - η) * x ≤ y := by
  rcases le_or_gt 1 η with hη1 | hη1
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    exact zero_le
  have hsum : ENNReal.ofReal (1 - η) * x + ENNReal.ofReal η * x = x := by
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hη, sub_add_cancel, ENNReal.ofReal_one,
      one_mul]
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)
    (hsum.trans_le h)

/-- The big square of `n²` little squares of side `r` with indices `(n a, n b)` is the square of
index `(a, b)` of the grid of side `n r`. -/
theorem bigSquare_mul_eq_gridSquare {n : ℕ} (hn : n ≠ 0) (r : ℝ) (z₀ : ℂ) (a b : ℤ) :
    bigSquare r z₀ n (n * a) (n * b) = gridSquare (n * r) z₀ a b := by
  have h := bigSquare_div_eq_gridSquare hn (n * r) z₀ a b
  rwa [mul_div_cancel_left₀ r (Nat.cast_ne_zero.2 hn)] at h

/-- A translate by `t ∈ [0, r)²` of the block of indices `((K + 3) a + 1, (K + 3) b + 1)` lies in
the cell `gridSquare ((K + 3) r) 0 a b`. -/
theorem bigSquare_subset_cell {r : ℝ} {t : ℂ} (ht : t ∈ gridSquare r 0 0 0) (K : ℕ) (a b : ℤ) :
    bigSquare r t K (((K : ℤ) + 3) * a + 1) (((K : ℤ) + 3) * b + 1) ⊆
      gridSquare (((K : ℝ) + 3) * r) 0 a b := by
  intro z hz
  rw [bigSquare_eq] at hz
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨t1, t2, t3, t4⟩ := ht
  rw [mem_gridSquare_iff]
  simp only [Complex.sub_re, Complex.sub_im, sub_zero, Int.cast_zero, mul_zero, zero_add,
    mul_one] at *
  push_cast at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The part of a cell outside the translated block has small `ν`-mass:
`ν(cell) ≤ ν(S_t) + (6 M / (m (K + 3))) ν(cell)`. -/
theorem measure_cell_le {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ} (hφ : IsBoundedLapWeight φ ν m M)
    {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t ∈ gridSquare r 0 0 0) (K : ℕ) (a b : ℤ) :
    ν (gridSquare (((K : ℝ) + 3) * r) 0 a b) ≤
      ν (bigSquare r t K (((K : ℤ) + 3) * a + 1) (((K : ℤ) + 3) * b + 1)) +
        ENNReal.ofReal (6 * M / (m * ((K : ℝ) + 3))) *
          ν (gridSquare (((K : ℝ) + 3) * r) 0 a b) := by
  have hm := hφ.hm
  have hM : 0 < M := hm.trans_le hφ.hmM
  set P : ℝ := (K : ℝ) + 3
  have hPpos : 0 < P := by positivity
  set cell := gridSquare (P * r) 0 a b
  set T := bigSquare r t K (((K : ℤ) + 3) * a + 1) (((K : ℤ) + 3) * b + 1)
  have hTc : T ⊆ cell := bigSquare_subset_cell ht K a b
  have hTm : MeasurableSet T := measurableSet_bigSquare _ _ _ _ _
  have hcm : MeasurableSet cell := measurableSet_gridSquare _ _ _ _
  have hreal : M * ((P * r) ^ 2 - (K * r) ^ 2) ≤ 6 * M / (m * P) * (m * (P * r) ^ 2) := by
    have e : 6 * M / (m * P) * (m * (P * r) ^ 2) = 6 * M * P * r ^ 2 := by
      field_simp
    rw [e]
    nlinarith [mul_pos hM (pow_pos hr 2)]
  have hdiff : ν (cell \ T) ≤ ENNReal.ofReal (6 * M / (m * P)) * ν cell := by
    calc ν (cell \ T) ≤ ENNReal.ofReal M * volume (cell \ T) := hφ.measure_le _ (hcm.diff hTm)
      _ = ENNReal.ofReal (M * ((P * r) ^ 2 - (K * r) ^ 2)) := by
          rw [measure_sdiff hTc hTm.nullMeasurableSet (by
              rw [volume_bigSquare hr.le]; exact ENNReal.ofReal_ne_top),
            volume_gridSquare (by positivity), volume_bigSquare hr.le,
            ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul hM.le]
      _ ≤ ENNReal.ofReal (6 * M / (m * P) * (m * (P * r) ^ 2)) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (6 * M / (m * P)) * (ENNReal.ofReal m * volume cell) := by
          rw [volume_gridSquare (by positivity), ← ENNReal.ofReal_mul hm.le,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (6 * M / (m * P)) * ν cell := by
          gcongr
          exact hφ.measure_ge _ hcm
  calc ν cell ≤ ν (cell ∩ T) + ν (cell \ T) := measure_le_inter_add_sdiff ν cell T
    _ = ν T + ν (cell \ T) := by rw [inter_eq_right.2 hTc]
    _ ≤ ν T + ENNReal.ofReal (6 * M / (m * P)) * ν cell := by gcongr

/-- The annulus `D(z, R) \ D(z, R - d)` has small `ν`-mass:
`ν(D(z, R)) ≤ ν(D(z, R - d)) + (2 M d / (m R)) ν(D(z, R))`. -/
theorem measure_ball_le_add {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) (z : ℂ) {R d : ℝ} (hd : 0 ≤ d) (hdR : d ≤ R) :
    ν (ball z R) ≤ ν (ball z (R - d)) + ENNReal.ofReal (2 * M * d / (m * R)) * ν (ball z R) := by
  have hm := hφ.hm
  have hM : 0 < M := hm.trans_le hφ.hmM
  rcases eq_or_lt_of_le (hd.trans hdR) with hR0 | hR
  · rw [← hR0, ball_zero, measure_empty]
    exact zero_le
  have hsub : ball z (R - d) ⊆ ball z R := ball_subset_ball (by linarith)
  have hvol : ∀ ρ : ℝ, 0 ≤ ρ → volume (ball z ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
    intro ρ hρ
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hreal : M * (Real.pi * R ^ 2 - Real.pi * (R - d) ^ 2) ≤
      2 * M * d / (m * R) * (m * (Real.pi * R ^ 2)) := by
    have e : 2 * M * d / (m * R) * (m * (Real.pi * R ^ 2)) = 2 * M * d * Real.pi * R := by
      field_simp
    rw [e]
    nlinarith [mul_nonneg (mul_nonneg hM.le Real.pi_pos.le) (sq_nonneg d)]
  have hdiff : ν (ball z R \ ball z (R - d)) ≤
      ENNReal.ofReal (2 * M * d / (m * R)) * ν (ball z R) := by
    calc ν (ball z R \ ball z (R - d))
        ≤ ENNReal.ofReal M * volume (ball z R \ ball z (R - d)) :=
          hφ.measure_le _ (measurableSet_ball.diff measurableSet_ball)
      _ = ENNReal.ofReal (M * (Real.pi * R ^ 2 - Real.pi * (R - d) ^ 2)) := by
          rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
            hvol R hR.le, hvol (R - d) (by linarith), ← ENNReal.ofReal_sub _ (by positivity),
            ← ENNReal.ofReal_mul hM.le]
      _ ≤ ENNReal.ofReal (2 * M * d / (m * R) * (m * (Real.pi * R ^ 2))) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (2 * M * d / (m * R)) * (ENNReal.ofReal m * volume (ball z R)) := by
          rw [hvol R hR.le, ← ENNReal.ofReal_mul hm.le, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * M * d / (m * R)) * ν (ball z R) := by
          gcongr
          exact hφ.measure_ge _ measurableSet_ball
  calc ν (ball z R) ≤ ν (ball z R ∩ ball z (R - d)) + ν (ball z R \ ball z (R - d)) :=
        measure_le_inter_add_sdiff ν _ _
    _ = ν (ball z (R - d)) + ν (ball z R \ ball z (R - d)) := by rw [inter_eq_right.2 hsub]
    _ ≤ ν (ball z (R - d)) + ENNReal.ofReal (2 * M * d / (m * R)) * ν (ball z R) := by
        gcongr

open Classical in
/-- The indices of the squares of the grid of side `s` (vertex `0`) that meet
`ball z (R - √2 s)`; these squares lie in `ball z R` and cover `ball z (R - √2 s)`. -/
def discCells (s : ℝ) (z : ℂ) (R : ℝ) : Finset (ℤ × ℤ) :=
  (gridCover s 0 z R).filter fun ab ↦ (gridSquare s 0 ab.1 ab.2 ∩ ball z (R - √2 * s)).Nonempty

/-- The cells of `discCells s z R` lie in `ball z R`. -/
theorem gridSquare_subset_ball_of_mem_discCells {s : ℝ} {z : ℂ} {R : ℝ} {ab : ℤ × ℤ}
    (h : ab ∈ discCells s z R) : gridSquare s 0 ab.1 ab.2 ⊆ ball z R := by
  classical
  rw [discCells, Finset.mem_filter] at h
  exact gridSquare_subset_ball_of_nonempty_inter_sub h.2

/-- The cells of `discCells s z R` cover `ball z (R - √2 s)`. -/
theorem ball_subset_biUnion_discCells {s : ℝ} (hs : 0 < s) (z : ℂ) (R : ℝ) :
    ball z (R - √2 * s) ⊆ ⋃ ab ∈ discCells s z R, gridSquare s 0 ab.1 ab.2 := by
  classical
  intro w hw
  have hws := mem_gridSquare_gridIndex hs 0 w
  refine mem_iUnion₂.2 ⟨gridIndex s 0 w, ?_, hws⟩
  rw [discCells, Finset.mem_filter]
  refine ⟨mem_gridCover_of_mem hws ?_, w, hws, hw⟩
  have h1 := mem_ball.1 hw
  have h2 : 0 ≤ √2 * s := by positivity
  linarith

/-- The points of `Γ` in disjoint cells inside `D(z, R)` are points of `Γ` in `D(z, R)`. -/
theorem sum_encard_discCells_le {s : ℝ} (Γ : Set ℂ) (z : ℂ) (R : ℝ) :
    ∑ ab ∈ discCells s z R, ((Γ ∩ gridSquare s 0 ab.1 ab.2).encard : ℝ≥0∞) ≤
      (Γ ∩ ball z R).encard := by
  have hd : PairwiseDisjoint (↑(discCells s z R)) fun ab : ℤ × ℤ ↦ gridSquare s 0 ab.1 ab.2 :=
    (pairwise_disjoint_gridSquare s 0).set_pairwise _
  calc ∑ ab ∈ discCells s z R, ((Γ ∩ gridSquare s 0 ab.1 ab.2).encard : ℝ≥0∞)
      = ∑ ab ∈ discCells s z R, countMeasure Γ (gridSquare s 0 ab.1 ab.2) :=
        Finset.sum_congr rfl fun ab _ ↦
          (countMeasure_apply Γ (measurableSet_gridSquare _ _ _ _)).symm
    _ = countMeasure Γ (⋃ ab ∈ discCells s z R, gridSquare s 0 ab.1 ab.2) :=
        (measure_biUnion_finset hd fun ab _ ↦ measurableSet_gridSquare _ _ _ _).symm
    _ ≤ countMeasure Γ (ball z R) :=
        measure_mono (iUnion₂_subset fun _ hab ↦ gridSquare_subset_ball_of_mem_discCells hab)
    _ = (Γ ∩ ball z R).encard := countMeasure_apply Γ measurableSet_ball

/-- **Step 4, one disc.** Under the block hypothesis, for `R ≥ √2 (K + 3) r` with
`2 M √2 (K + 3) r / (m R) ≤ η`: `c (1 - 2η) ν(D(z, R)) ≤ #(Γ ∩ D(z, R))`. -/
theorem le_encard_inter_ball {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {r : ℝ} (hr : 0 < r) {K : ℕ} {c η : ℝ}
    (hη : 6 * M / (m * ((K : ℝ) + 3)) ≤ η) {Γ : Set ℂ}
    (h : ∀ j k : ℤ, ∃ t ∈ gridSquare r 0 0 0, ENNReal.ofReal c * ν (bigSquare r t K j k) ≤
      (Γ ∩ bigSquare r 0 (K + 3) (j - 1) (k - 1)).encard)
    {R : ℝ} (hR : √2 * (((K : ℝ) + 3) * r) ≤ R)
    (hRη : 2 * M * (√2 * (((K : ℝ) + 3) * r)) / (m * R) ≤ η) (z : ℂ) :
    ENNReal.ofReal c * ENNReal.ofReal (1 - 2 * η) * ν (ball z R) ≤ (Γ ∩ ball z R).encard := by
  have hm := hφ.hm
  have hM : 0 < M := hm.trans_le hφ.hmM
  set s : ℝ := ((K : ℝ) + 3) * r
  have hspos : 0 < s := by positivity
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have h' : ∀ ab : ℤ × ℤ, ∃ t ∈ gridSquare r 0 0 0, ENNReal.ofReal c *
      ν (bigSquare r t K (((K : ℤ) + 3) * ab.1 + 1) (((K : ℤ) + 3) * ab.2 + 1)) ≤
        (Γ ∩ gridSquare s 0 ab.1 ab.2).encard := by
    intro ab
    obtain ⟨t, ht, hT⟩ := h (((K : ℤ) + 3) * ab.1 + 1) (((K : ℤ) + 3) * ab.2 + 1)
    refine ⟨t, ht, ?_⟩
    have e := bigSquare_mul_eq_gridSquare (n := K + 3) (by omega) r 0 ab.1 ab.2
    push_cast at e
    rwa [add_sub_cancel_right, add_sub_cancel_right, e] at hT
  choose t ht hT using h'
  set J := discCells s z R
  set T : ℤ × ℤ → Set ℂ := fun ab ↦
    bigSquare r (t ab) K (((K : ℤ) + 3) * ab.1 + 1) (((K : ℤ) + 3) * ab.2 + 1)
  have hνfin : ν (ball z R) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
      (hφ.measure_le _ measurableSet_ball)
  have hdisj : PairwiseDisjoint (↑J) fun ab : ℤ × ℤ ↦ gridSquare s 0 ab.1 ab.2 :=
    (pairwise_disjoint_gridSquare s 0).set_pairwise _
  have h1 : ν (ball z R) ≤ ν (ball z (R - √2 * s)) + ENNReal.ofReal η * ν (ball z R) := by
    refine (measure_ball_le_add hφ z (by positivity) hR).trans ?_
    gcongr
  have h2 : ν (ball z (R - √2 * s)) ≤ ∑ ab ∈ J, ν (gridSquare s 0 ab.1 ab.2) :=
    (measure_mono (ball_subset_biUnion_discCells hspos z R)).trans (measure_biUnion_finset_le _ _)
  have h3 : ∑ ab ∈ J, ν (gridSquare s 0 ab.1 ab.2) ≤
      ∑ ab ∈ J, ν (T ab) + ENNReal.ofReal η * ∑ ab ∈ J, ν (gridSquare s 0 ab.1 ab.2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ab _ ↦ (measure_cell_le hφ hr (ht ab) K ab.1 ab.2).trans ?_
    gcongr
  have h4 : ∑ ab ∈ J, ν (gridSquare s 0 ab.1 ab.2) ≤ ν (ball z R) := by
    rw [← measure_biUnion_finset hdisj fun ab _ ↦ measurableSet_gridSquare _ _ _ _]
    exact measure_mono (iUnion₂_subset fun _ hab ↦ gridSquare_subset_ball_of_mem_discCells hab)
  have h5 : ν (ball z R) ≤ ∑ ab ∈ J, ν (T ab) + ENNReal.ofReal (2 * η) * ν (ball z R) := by
    calc ν (ball z R)
        ≤ ∑ ab ∈ J, ν (gridSquare s 0 ab.1 ab.2) + ENNReal.ofReal η * ν (ball z R) := by
          refine h1.trans ?_
          gcongr
      _ ≤ (∑ ab ∈ J, ν (T ab) + ENNReal.ofReal η * ∑ ab ∈ J, ν (gridSquare s 0 ab.1 ab.2)) +
          ENNReal.ofReal η * ν (ball z R) := by gcongr
      _ ≤ (∑ ab ∈ J, ν (T ab) + ENNReal.ofReal η * ν (ball z R)) +
          ENNReal.ofReal η * ν (ball z R) := by gcongr
      _ = ∑ ab ∈ J, ν (T ab) + ENNReal.ofReal (2 * η) * ν (ball z R) := by
          rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add hη0 hη0, two_mul]
  have h6 := ofReal_one_sub_mul_le (by positivity) h5 hνfin
  calc ENNReal.ofReal c * ENNReal.ofReal (1 - 2 * η) * ν (ball z R)
      = ENNReal.ofReal c * (ENNReal.ofReal (1 - 2 * η) * ν (ball z R)) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal c * ∑ ab ∈ J, ν (T ab) := by gcongr
    _ = ∑ ab ∈ J, ENNReal.ofReal c * ν (T ab) := Finset.mul_sum _ _ _
    _ ≤ ∑ ab ∈ J, ((Γ ∩ gridSquare s 0 ab.1 ab.2).encard : ℝ≥0∞) :=
        Finset.sum_le_sum fun ab _ ↦ hT ab
    _ ≤ (Γ ∩ ball z R).encard := sum_encard_discCells_le Γ z R

/-- **Step 4.** Under the block hypothesis, `c (1 - 2η) ≤ D⁻(Γ)`. -/
theorem le_lowerDensity_of_blocks {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {r : ℝ} (hr : 0 < r) {K : ℕ} {c η : ℝ}
    (hη : 6 * M / (m * ((K : ℝ) + 3)) ≤ η) {Γ : Set ℂ}
    (h : ∀ j k : ℤ, ∃ t ∈ gridSquare r 0 0 0, ENNReal.ofReal c * ν (bigSquare r t K j k) ≤
      (Γ ∩ bigSquare r 0 (K + 3) (j - 1) (k - 1)).encard) :
    ENNReal.ofReal c * ENNReal.ofReal (1 - 2 * η) ≤ lowerDensity ν Γ := by
  have hm := hφ.hm
  have hM : 0 < M := hm.trans_le hφ.hmM
  set d : ℝ := √2 * (((K : ℝ) + 3) * r)
  have hdpos : 0 < d := by positivity
  have hηpos : 0 < η := lt_of_lt_of_le (by positivity) hη
  set R₀ := max d (2 * M * d / (m * η))
  unfold lowerDensity
  refine Filter.le_liminf_of_le (by isBoundedDefault)
    (Filter.eventually_atTop.2 ⟨R₀, fun R hR ↦ le_iInf fun z ↦ ?_⟩)
  have hdR : d ≤ R := (le_max_left _ _).trans hR
  have hRpos : 0 < R := hdpos.trans_le hdR
  have hRη : 2 * M * d / (m * R) ≤ η := by
    have h1 : 2 * M * d / (m * η) ≤ R := (le_max_right _ _).trans hR
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hν0 : ν (ball z R) ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hm).ne'
      (measure_ball_pos volume z hRpos).ne') (hφ.measure_ge _ measurableSet_ball)).ne'
  have hνtop : ν (ball z R) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
      (hφ.measure_le _ measurableSet_ball)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hν0) (Or.inl hνtop)]
  exact le_encard_inter_ball hφ hr hη h hdR hRη z

end SM
