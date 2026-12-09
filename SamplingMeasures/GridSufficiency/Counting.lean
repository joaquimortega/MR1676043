/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.Grid

/-!
# M09, part 2 — Counting heavy squares with a separated set, averaging over the translates

Step 3 of `blueprint/M09_GridSufficiency.md`.  Let `Γ` be a set such that every point of `P` is
within `σ` of `Γ`, and suppose that every heavy square of every grid of side `r` with vertex in
`A ⊆ [0, r)²` meets `P`.  Mapping each heavy square of a block `S_t` of the grid with vertex `t` to
a point of `Γ` within `σ` of it, a point `γ` receives at most `4` squares, and at most `1` unless
`t ∈ lineNbhd r σ γ` (a line of the grid with vertex `t` passes within `σ` of `γ`).  The set of
these `t ∈ [0, r)²` has measure `≤ 12 σ r`; by Markov's inequality some `t ∈ A` has few such `γ`
as soon as `12 σ r / θ < |A|` (outer measure; `A` need not be measurable).
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-- The set of the vertices `t` such that a line of the grid of side `r` with vertex `t` passes
within `σ` of `γ` (more precisely: such that the interval `[x - σ, x + σ]` crosses a vertical
line, `x = Re (γ - t)`, or the same for the imaginary part).  Outside this set the squares of the
grid with vertex `t` that meet `closedBall γ σ` reduce to one (`card_gridCover_le_one`). -/
def lineNbhd (r σ : ℝ) (γ : ℂ) : Set ℂ :=
  {t | ⌊((γ - t).re - σ) / r⌋ ≠ ⌊((γ - t).re + σ) / r⌋ ∨
    ⌊((γ - t).im - σ) / r⌋ ≠ ⌊((γ - t).im + σ) / r⌋}

/-- `lineNbhd r σ γ` is measurable (floors of measurable functions). -/
theorem measurableSet_lineNbhd (r σ : ℝ) (γ : ℂ) : MeasurableSet (lineNbhd r σ γ) := by
  have hre : Measurable fun t : ℂ ↦ (γ - t).re :=
    Complex.measurable_re.comp (measurable_const.sub measurable_id)
  have him : Measurable fun t : ℂ ↦ (γ - t).im :=
    Complex.measurable_im.comp (measurable_const.sub measurable_id)
  have h1 : MeasurableSet {t : ℂ | ⌊((γ - t).re - σ) / r⌋ ≠ ⌊((γ - t).re + σ) / r⌋} :=
    (measurableSet_eq_fun ((hre.sub_const σ).div_const r).floor
      ((hre.add_const σ).div_const r).floor).compl
  have h2 : MeasurableSet {t : ℂ | ⌊((γ - t).im - σ) / r⌋ ≠ ⌊((γ - t).im + σ) / r⌋} :=
    (measurableSet_eq_fun ((him.sub_const σ).div_const r).floor
      ((him.add_const σ).div_const r).floor).compl
  exact h1.union h2

/-- Outside `lineNbhd r σ γ`, at most one square of the grid with vertex `t` meets
`closedBall γ σ`. -/
theorem card_gridCover_le_one {r σ : ℝ} {t γ : ℂ} (h : t ∉ lineNbhd r σ γ) :
    (gridCover r t γ σ).card ≤ 1 := by
  have h1 : ⌊((γ - t).re - σ) / r⌋ = ⌊((γ - t).re + σ) / r⌋ := by
    by_contra h1
    exact h (Or.inl h1)
  have h2 : ⌊((γ - t).im - σ) / r⌋ = ⌊((γ - t).im + σ) / r⌋ := by
    by_contra h2
    exact h (Or.inr h2)
  rw [gridCover, h1, h2, Finset.Icc_self, Finset.Icc_self, Finset.card_product,
    Finset.card_singleton, Finset.card_singleton]

/-- If `2σ ≤ r`, at most four squares of a grid of side `r` meet a closed disc of radius `σ`. -/
theorem card_gridCover_le_four {r σ : ℝ} (hr : 0 < r) (hσ : 2 * σ ≤ r) (t γ : ℂ) :
    (gridCover r t γ σ).card ≤ 4 := by
  have hc : ⌈2 * σ / r⌉₊ ≤ 1 :=
    Nat.ceil_le.2 (by rw [Nat.cast_one, div_le_one hr]; exact hσ)
  calc (gridCover r t γ σ).card ≤ (⌈2 * σ / r⌉₊ + 1) ^ 2 := card_gridCover_le_ceil r t γ σ
    _ ≤ (1 + 1) ^ 2 := by gcongr
    _ = 4 := by norm_num

/-- The area of a "rectangle" `{z | Re z ∈ s, Im z ∈ u}`. -/
theorem volume_re_im_mem (s u : Set ℝ) :
    volume {z : ℂ | z.re ∈ s ∧ z.im ∈ u} = volume s * volume u := by
  have h : {z : ℂ | z.re ∈ s ∧ z.im ∈ u} = Complex.measurableEquivRealProd ⁻¹' (s ×ˢ u) := by
    ext z
    simp
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod]

/-- For a fixed point `x`, the `t ∈ [0, r)` such that `[x - t - σ, x - t + σ]` crosses a point of
`r ℤ` form a set of length `≤ 6 σ` (three intervals of length `2σ`). -/
theorem volume_floor_ne_le {r σ : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hσr : σ ≤ r) (x : ℝ) :
    volume {u : ℝ | u ∈ Ico 0 r ∧ ⌊(x - u - σ) / r⌋ ≠ ⌊(x - u + σ) / r⌋} ≤
      ENNReal.ofReal (6 * σ) := by
  set m₀ := ⌊x / r⌋
  have hsub : {u : ℝ | u ∈ Ico 0 r ∧ ⌊(x - u - σ) / r⌋ ≠ ⌊(x - u + σ) / r⌋} ⊆
      ⋃ m ∈ Finset.Icc (m₀ - 1) (m₀ + 1), Ioc (x - m * r - σ) (x - m * r + σ) := by
    rintro u ⟨⟨hu0, hur⟩, hne⟩
    set m := ⌊(x - u + σ) / r⌋
    have h1 : (m : ℝ) * r ≤ x - u + σ := by
      have := Int.floor_le ((x - u + σ) / r)
      rwa [le_div_iff₀ hr] at this
    have h2 : ⌊(x - u - σ) / r⌋ < m :=
      lt_of_le_of_ne (Int.floor_mono (by gcongr; linarith)) hne
    have h3 : x - u - σ < m * r := by
      have h2' : ((⌊(x - u - σ) / r⌋ + 1 : ℤ) : ℝ) ≤ m := by exact_mod_cast h2
      have h4 : (x - u - σ) / r < m := by
        push_cast at h2'
        linarith [Int.lt_floor_add_one ((x - u - σ) / r)]
      rwa [div_lt_iff₀ hr] at h4
    refine mem_iUnion₂.2 ⟨m, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_, ?_⟩
    · have h5 : x / r < m + 2 := by
        rw [div_lt_iff₀ hr]
        linarith
      have h6 : (m₀ : ℝ) < m + 2 := lt_of_le_of_lt (Int.floor_le (x / r)) h5
      have h7 : m₀ < m + 2 := by exact_mod_cast h6
      omega
    · have h5 : ((m - 1 : ℤ) : ℝ) ≤ x / r := by
        push_cast
        rw [le_div_iff₀ hr]
        linarith
      have h6 := Int.le_floor.2 h5
      omega
    · linarith
    · linarith
  have hcard : (Finset.Icc (m₀ - 1) (m₀ + 1)).card = 3 := by
    rw [Int.card_Icc]
    omega
  calc volume {u : ℝ | u ∈ Ico 0 r ∧ ⌊(x - u - σ) / r⌋ ≠ ⌊(x - u + σ) / r⌋}
      ≤ volume (⋃ m ∈ Finset.Icc (m₀ - 1) (m₀ + 1), Ioc (x - m * r - σ) (x - m * r + σ)) :=
        measure_mono hsub
    _ ≤ ∑ m ∈ Finset.Icc (m₀ - 1) (m₀ + 1), volume (Ioc (x - m * r - σ) (x - m * r + σ)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _m ∈ Finset.Icc (m₀ - 1) (m₀ + 1), ENNReal.ofReal (2 * σ) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Real.volume_Ioc]
        congr 1
        ring
    _ = ENNReal.ofReal (6 * σ) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, show (6 : ℝ) * σ = 3 * (2 * σ) by ring,
          ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- The vertices `t ∈ [0, r)²` for which a line of the grid passes within `σ` of `γ` form a set
of measure `≤ 12 σ r`. -/
theorem volume_lineNbhd_inter_le {r σ : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hσr : σ ≤ r) (γ : ℂ) :
    volume (lineNbhd r σ γ ∩ gridSquare r 0 0 0) ≤ ENNReal.ofReal (12 * σ * r) := by
  set E₁ := {u : ℝ | u ∈ Ico 0 r ∧ ⌊(γ.re - u - σ) / r⌋ ≠ ⌊(γ.re - u + σ) / r⌋}
  set E₂ := {u : ℝ | u ∈ Ico 0 r ∧ ⌊(γ.im - u - σ) / r⌋ ≠ ⌊(γ.im - u + σ) / r⌋}
  have hsub : lineNbhd r σ γ ∩ gridSquare r 0 0 0 ⊆
      {z : ℂ | z.re ∈ E₁ ∧ z.im ∈ Ico 0 r} ∪ {z : ℂ | z.re ∈ Ico 0 r ∧ z.im ∈ E₂} := by
    rintro t ⟨ht, h1, h2, h3, h4⟩
    simp only [Int.cast_zero, mul_zero, zero_add, mul_one, sub_zero] at h1 h2 h3 h4
    rcases ht with ht | ht
    · rw [Complex.sub_re] at ht
      exact Or.inl ⟨⟨⟨h1, h2⟩, ht⟩, h3, h4⟩
    · rw [Complex.sub_im] at ht
      exact Or.inr ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ht⟩
  have hE₁ := volume_floor_ne_le hr hσ hσr γ.re
  have hE₂ := volume_floor_ne_le hr hσ hσr γ.im
  have hI : volume (Ico (0 : ℝ) r) = ENNReal.ofReal r := by rw [Real.volume_Ico, sub_zero]
  calc volume (lineNbhd r σ γ ∩ gridSquare r 0 0 0)
      ≤ volume ({z : ℂ | z.re ∈ E₁ ∧ z.im ∈ Ico 0 r} ∪
          {z : ℂ | z.re ∈ Ico 0 r ∧ z.im ∈ E₂}) := measure_mono hsub
    _ ≤ volume {z : ℂ | z.re ∈ E₁ ∧ z.im ∈ Ico 0 r} +
          volume {z : ℂ | z.re ∈ Ico 0 r ∧ z.im ∈ E₂} := measure_union_le _ _
    _ = volume E₁ * ENNReal.ofReal r + ENNReal.ofReal r * volume E₂ := by
        rw [volume_re_im_mem, volume_re_im_mem, hI]
    _ ≤ ENNReal.ofReal (6 * σ) * ENNReal.ofReal r + ENNReal.ofReal r * ENNReal.ofReal (6 * σ) := by
        gcongr
    _ = ENNReal.ofReal (12 * σ * r) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

open Classical in
/-- **Counting the heavy squares of a block.** If every heavy square of the block
`S_t = bigSquare r t K j k` contains a point within `σ` of the finite set `F`, then
`n_t(S_t) ≤ #F + 3 #{γ ∈ F | t ∈ lineNbhd r σ γ}`. -/
theorem heavyCount_le_card_add {μ : Measure ℂ} {r σ δ : ℝ} (hr : 0 < r) (hσ : 2 * σ ≤ r)
    {t : ℂ} {K : ℕ} {j k : ℤ} (F : Finset ℂ)
    (hF : ∀ a < K, ∀ b < K, ENNReal.ofReal δ ≤ μ (gridSquare r t (j + a) (k + b)) →
      ∃ γ ∈ F, ∃ p ∈ gridSquare r t (j + a) (k + b), dist p γ ≤ σ) :
    heavyCount μ r t δ K j k ≤ F.card + 3 * (F.filter fun γ ↦ t ∈ lineNbhd r σ γ).card := by
  set H := (Finset.range K ×ˢ Finset.range K).filter fun ab : ℕ × ℕ ↦
    ENNReal.ofReal δ ≤ μ (gridSquare r t (j + ab.1) (k + ab.2)) with hH
  have hcard : heavyCount μ r t δ K j k = H.card := rfl
  have hg : ∀ ab ∈ H, ∃ γ ∈ F, ∃ p ∈ gridSquare r t (j + ab.1) (k + ab.2), dist p γ ≤ σ := by
    intro ab hab
    rw [hH, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
    exact hF ab.1 hab.1.1 ab.2 hab.1.2 hab.2
  choose! g hgF p hp hpg using hg
  have hbound : ∀ γ ∈ F,
      (gridCover r t γ σ).card ≤ 1 + 3 * (if t ∈ lineNbhd r σ γ then 1 else 0) := by
    intro γ _
    split_ifs with h
    · exact (card_gridCover_le_four hr hσ t γ).trans (by norm_num)
    · exact (card_gridCover_le_one h).trans (by norm_num)
  rw [hcard, Finset.card_eq_sum_card_fiberwise (fun ab hab ↦ hgF ab hab)]
  calc ∑ γ ∈ F, (H.filter fun ab ↦ g ab = γ).card
      ≤ ∑ γ ∈ F, (1 + 3 * (if t ∈ lineNbhd r σ γ then 1 else 0)) := by
        refine Finset.sum_le_sum fun γ hγ ↦ le_trans ?_ (hbound γ hγ)
        refine Finset.card_le_card_of_injOn (fun ab ↦ ((j + ab.1 : ℤ), (k + ab.2 : ℤ)))
          (fun ab hab ↦ ?_) (fun ab _ ab' _ hab ↦ ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hab
          have h1 := hpg ab hab.1
          rw [hab.2] at h1
          exact mem_gridCover_of_mem (hp ab hab.1) h1
        · simp only [Prod.mk.injEq, add_right_inj, Nat.cast_inj] at hab
          exact Prod.ext hab.1 hab.2
    _ = F.card + 3 * (F.filter fun γ ↦ t ∈ lineNbhd r σ γ).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
          smul_eq_mul, mul_one, Nat.cast_id]

open Classical in
/-- **Averaging over the translates (Markov).** If `A ⊆ [0, r)²` has outer measure
`> 12 σ r / θ`, then for every finite `F` some `t ∈ A` has
`#{γ ∈ F | t ∈ lineNbhd r σ γ} ≤ θ #F`. -/
theorem exists_mem_card_filter_lineNbhd_le {r σ θ : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hσr : σ ≤ r)
    (hθ : 0 < θ) {A : Set ℂ} (hA : A ⊆ gridSquare r 0 0 0)
    (hvol : ENNReal.ofReal (12 * σ * r / θ) < volume A) (F : Finset ℂ) :
    ∃ t ∈ A, ((F.filter fun γ ↦ t ∈ lineNbhd r σ γ).card : ℝ) ≤ θ * F.card := by
  have hA0 : volume A ≠ 0 := (lt_of_le_of_lt zero_le hvol).ne'
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · obtain ⟨t, ht⟩ := nonempty_of_measure_ne_zero hA0
    exact ⟨t, ht, by simp⟩
  set Q := gridSquare r (0 : ℂ) 0 0
  have hmeas : ∀ γ : ℂ, Measurable ((lineNbhd r σ γ).indicator (1 : ℂ → ℝ≥0∞)) :=
    fun γ ↦ measurable_one.indicator (measurableSet_lineNbhd r σ γ)
  set g : ℂ → ℝ≥0∞ := fun t ↦ ∑ γ ∈ F, (lineNbhd r σ γ).indicator 1 t with hg_def
  have hg_meas : Measurable g := Finset.measurable_sum _ fun γ _ ↦ hmeas γ
  have hg_eq : ∀ t, g t = ((F.filter fun γ ↦ t ∈ lineNbhd r σ γ).card : ℝ≥0∞) := by
    intro t
    simp only [hg_def, Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
  have hint : ∫⁻ t in Q, g t ≤ F.card * ENNReal.ofReal (12 * σ * r) := by
    rw [hg_def, lintegral_finsetSum _ fun γ _ ↦ hmeas γ]
    calc ∑ γ ∈ F, ∫⁻ t in Q, (lineNbhd r σ γ).indicator 1 t
        = ∑ γ ∈ F, volume (lineNbhd r σ γ ∩ Q) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [lintegral_indicator_one (measurableSet_lineNbhd r σ γ),
            Measure.restrict_apply (measurableSet_lineNbhd r σ γ)]
      _ ≤ ∑ _γ ∈ F, ENNReal.ofReal (12 * σ * r) :=
          Finset.sum_le_sum fun γ _ ↦ volume_lineNbhd_inter_le hr hσ hσr γ
      _ = F.card * ENNReal.ofReal (12 * σ * r) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hFne.card_pos
  set c : ℝ≥0∞ := ENNReal.ofReal (θ * F.card) with hc_def
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (mul_pos hθ hFpos)).ne'
  have hset : volume ({t | c ≤ g t} ∩ Q) ≤ ENNReal.ofReal (12 * σ * r / θ) := by
    rw [← Measure.restrict_apply (measurableSet_le measurable_const hg_meas)]
    have h1 : c * volume.restrict Q {t | c ≤ g t} ≤ F.card * ENNReal.ofReal (12 * σ * r) :=
      (mul_meas_ge_le_lintegral₀ hg_meas.aemeasurable c).trans hint
    have h2 : (F.card : ℝ≥0∞) * ENNReal.ofReal (12 * σ * r) =
        c * ENNReal.ofReal (12 * σ * r / θ) := by
      rw [hc_def, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    rw [h2] at h1
    exact (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).1 h1
  by_contra hcon
  push Not at hcon
  have hAsub : A ⊆ {t | c ≤ g t} ∩ Q := by
    intro t ht
    refine ⟨?_, hA ht⟩
    change c ≤ g t
    rw [hg_eq, hc_def, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hcon t ht).le
  exact absurd ((measure_mono hAsub).trans hset) (not_le.2 hvol)

/-- A point within `σ < r` of a block `bigSquare r t K j k` with `t ∈ [0, r)²` lies in the
enlarged block `bigSquare r 0 (K + 3) (j - 1) (k - 1)` of the reference grid. -/
theorem mem_bigSquare_of_dist_lt {r σ : ℝ} (hσr : σ ≤ r) {t : ℂ}
    (ht : t ∈ gridSquare r 0 0 0) {K : ℕ} {j k : ℤ} {p γ : ℂ} (hp : p ∈ bigSquare r t K j k)
    (hpγ : dist p γ < σ) : γ ∈ bigSquare r 0 (K + 3) (j - 1) (k - 1) := by
  rw [bigSquare_eq] at hp
  rw [bigSquare_eq, mem_ofPred_eq]
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨t1, t2, t3, t4⟩ := ht
  rw [Complex.dist_eq] at hpγ
  have hre := abs_lt.1 ((Complex.abs_re_le_norm (p - γ)).trans_lt hpγ)
  have him := abs_lt.1 ((Complex.abs_im_le_norm (p - γ)).trans_lt hpγ)
  simp only [Complex.sub_re, Complex.sub_im, sub_zero, Int.cast_zero, mul_zero, zero_add,
    mul_one] at *
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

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
      ENNReal.ofReal (1 + 3 * θ) * (Γ ∩ bigSquare r 0 (K + 3) (j - 1) (k - 1)).encard := by
  classical
  set Sp := bigSquare r 0 (K + 3) (j - 1) (k - 1)
  have hA0 : volume A ≠ 0 := (lt_of_le_of_lt zero_le hvol).ne'
  by_cases hfin : (Γ ∩ Sp).Finite
  swap
  · obtain ⟨t, ht⟩ := nonempty_of_measure_ne_zero hA0
    refine ⟨t, ht, ?_⟩
    rw [Set.Infinite.encard_eq hfin, ENat.toENNReal_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  set F := hfin.toFinset
  obtain ⟨t, htA, ht⟩ :=
    exists_mem_card_filter_lineNbhd_le hr hσ.le (by linarith) hθ hA hvol F
  refine ⟨t, htA, ?_⟩
  have hcount := heavyCount_le_card_add (μ := μ) (δ := δ) (K := K) (j := j) (k := k) hr hσr F
    fun a ha b hb hheavy ↦ by
      obtain ⟨p, hps, hpP⟩ := hP t htA (j + a) (k + b) hheavy
      obtain ⟨γ, hγΓ, hpγ⟩ := hΓ p hpP
      refine ⟨γ, ?_, p, hps, hpγ.le⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨hγΓ, mem_bigSquare_of_dist_lt (by linarith) (hA htA)
        (gridSquare_subset_bigSquare ha hb r t j k hps) hpγ⟩
  have hreal : (heavyCount μ r t δ K j k : ℝ) ≤ (1 + 3 * θ) * F.card := by
    have h1 : (heavyCount μ r t δ K j k : ℝ) ≤
        F.card + 3 * ((F.filter fun γ ↦ t ∈ lineNbhd r σ γ).card : ℝ) := by
      exact_mod_cast hcount
    linarith
  rw [Set.Finite.encard_eq_coe_toFinset_card hfin, ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

end SM
