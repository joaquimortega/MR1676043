/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.GridNecessity
import SamplingMeasures.Profile
import SamplingMeasures.Sufficiency
import SamplingMeasures.GridSufficiency.Blocks
import SamplingMeasures.GridSufficiency.Counting
import SamplingMeasures.GridSufficiency.Discs

/-!
# M09 — The corrected Theorem, grid form

If `μ(D(z,1))` is bounded and the density condition (1) holds for *every* translate of the grid
of side `r`, then `μ` is a sampling measure.  With M08 this is the Theorem of p. 561 with "for
every grid of side `r`" in place of "a grid".

The argument is not in the paper (NOTEBOOK N-02; `reviews/rv0_counterexample.md` §1.5, simplified
so that no Lebesgue density point is needed).  From (1) for every translate we build a uniformly
separated `Γ` with `D⁻(Γ) > 1/(2π)` at whose points `μ` has mass at all scales, and conclude by
`isSamplingMeasure_of_concentration` (M05):

* Step 0 (`GridSufficiency/Blocks.lean`): common parameters `N = n!`, `δ = τ = 1/n` for a set
  `A` of vertices of positive outer measure in `[0, r)²`;
* Step 1 (`exists_inter_compl_lightUnion_nonempty`): heavy squares meet the complement `P` of
  the light dyadic squares of M05;
* Step 2 (`GridSufficiency/Blocks.lean`): `Γ` is a maximal `σ`-separated subset of `P`;
* Step 3 (`GridSufficiency/Counting.lean`, `exists_translate_density_le`): every block of the
  reference grid has a translate `S_t`, `t ∈ A`, with `(1 + τ/2)/(2π) ν(S_t) ≤ #(Γ ∩ S⁺)`;
* Step 4 (`GridSufficiency/Discs.lean`): from blocks to discs, `D⁻(Γ) ≥ (1 + τ/4)/(2π)`.

See `blueprint/M09_GridSufficiency.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-! ## Step 1: heavy squares meet the complement of the light dyadic squares -/

/-- For every `δ > 0` there is `ε > 0` such that every square of side `r` (of any grid) of
`μ`-mass `≥ δ` contains a point outside `lightUnion μ ε`. -/
theorem exists_inter_compl_lightUnion_nonempty (μ : Measure ℂ) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z₀ : ℂ) (j k : ℤ), ENNReal.ofReal δ ≤ μ (gridSquare r z₀ j k) →
      (gridSquare r z₀ j k ∩ (lightUnion μ ε)ᶜ).Nonempty := by
  set n : ℕ := ⌈r⌉₊
  have hn : n ≠ 0 := (Nat.ceil_pos.2 hr).ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrn : r / n ≤ 1 := by
    rw [div_le_one hnR]
    exact Nat.le_ceil r
  set ε : ℝ := δ / (36 * (n : ℝ) ^ 2) with hε
  refine ⟨ε, by positivity, fun z₀ j k hs ↦ ?_⟩
  by_contra hempty
  have hsub : gridSquare r z₀ j k ⊆ lightUnion μ ε := fun z hz ↦ by
    by_contra hzL
    exact hempty ⟨z, hz, hzL⟩
  have hbound : μ (gridSquare r z₀ j k) ≤ ENNReal.ofReal (δ / 2) := by
    calc μ (gridSquare r z₀ j k)
        ≤ μ (⋃ a ∈ Finset.range n, ⋃ b ∈ Finset.range n,
            lightUnion μ ε ∩ ball (gridCenter (r / n) z₀ (n * j + a) (n * k + b)) 1) := by
          refine measure_mono fun z hz ↦ ?_
          have hzL := hsub hz
          rw [gridSquare_eq_biUnion_div hn r z₀ j k] at hz
          simp only [mem_iUnion] at hz ⊢
          obtain ⟨a, ha, b, hb, hzab⟩ := hz
          exact ⟨a, ha, b, hb, hzL, gridSquare_subset_ball_gridCenter hrn z₀ _ _ hzab⟩
      _ ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
            μ (lightUnion μ ε ∩ ball (gridCenter (r / n) z₀ (n * j + a) (n * k + b)) 1) :=
          (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun a _ ↦ measure_biUnion_finset_le _ _)
      _ ≤ ∑ _a ∈ Finset.range n, ∑ _b ∈ Finset.range n, ENNReal.ofReal (18 * ε) := by
          gcongr with a _ b _
          exact measure_lightUnion_inter_ball_le μ ε _
      _ = ENNReal.ofReal (δ / 2) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hε]
          field_simp
          ring
  have h := hs.trans hbound
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  linarith

/-! ## Step 3: one block -/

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
      ν (bigSquare r t K j k) ≤ (Γ ∩ bigSquare r 0 (K + 3) (j - 1) (k - 1)).encard := by
  have hvol' : ENNReal.ofReal (12 * σ * r / (τ / 12)) < volume A := by
    rwa [show 12 * σ * r / (τ / 12) = 144 * σ * r / τ by field_simp; ring]
  obtain ⟨t, htA, ht⟩ := exists_translate_heavyCount_le (μ := μ) (δ := δ) hr hσ hσr
    (by positivity : 0 < τ / 12) hA hvol' hP hΓ K j k
  refine ⟨t, hA htA, ?_⟩
  rw [show 1 + 3 * (τ / 12) = 1 + τ / 4 by ring] at ht
  have hpos : ENNReal.ofReal (1 + τ / 4) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  rw [← ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top]
  have hreal : (1 + τ / 4) * (1 / (2 * Real.pi) * (1 + τ / 2)) ≤ 1 / (2 * Real.pi) * (1 + τ) := by
    have h0 : 0 ≤ 1 / (2 * Real.pi) * τ * (2 - τ) / 8 := by
      have : 0 ≤ 2 - τ := by linarith
      positivity
    linarith [h0]
  calc ENNReal.ofReal (1 + τ / 4) *
        (ENNReal.ofReal (1 / (2 * Real.pi) * (1 + τ / 2)) * ν (bigSquare r t K j k))
      = ENNReal.ofReal ((1 + τ / 4) * (1 / (2 * Real.pi) * (1 + τ / 2))) *
          ν (bigSquare r t K j k) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
    _ ≤ ENNReal.ofReal (1 / (2 * Real.pi) * (1 + τ)) * ν (bigSquare r t K j k) := by
        gcongr
    _ ≤ heavyCount μ r t δ K j k := hAK t htA j k
    _ ≤ _ := ht

/-! ## Assembly -/

/-- The final margin: `1/(2π) < (1 + τ/2)/(2π) · (1 - τ/8)` for `0 < τ ≤ 1`. -/
private theorem criticalDensity_lt_mul {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    criticalDensity <
      ENNReal.ofReal (1 / (2 * Real.pi) * (1 + τ / 2)) * ENNReal.ofReal (1 - 2 * (τ / 16)) := by
  have hc : 0 < 1 / (2 * Real.pi) := by positivity
  have h0 : 0 < 1 / (2 * Real.pi) * τ * (6 - τ) / 16 := by
    have : 0 < 6 - τ := by linarith
    positivity
  rw [criticalDensity, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by linarith [h0])]
  linarith [h0]

/-- Choice of `σ`: `0 < σ`, `2σ ≤ r` and `144 σ r / τ < a`. -/
private theorem exists_sigma {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ σ : ℝ, 0 < σ ∧ 2 * σ ≤ r ∧ ENNReal.ofReal (144 * σ * r / τ) < a := by
  obtain ⟨x, -, h0x, hxa⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
  have hx : 0 < x := ENNReal.ofReal_pos.1 h0x
  refine ⟨min (r / 2) (x * τ / (144 * r)), lt_min (by positivity) (by positivity), ?_, ?_⟩
  · linarith [min_le_left (r / 2) (x * τ / (144 * r))]
  · refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hxa
    calc 144 * min (r / 2) (x * τ / (144 * r)) * r / τ ≤ 144 * (x * τ / (144 * r)) * r / τ := by
          gcongr
          exact min_le_right _ _
      _ = x := by field_simp

/-- Choice of the size of the blocks: `6 M / (m (q N + 3)) ≤ τ / 16`. -/
private theorem exists_blockSize {m M τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ q : ℕ, 6 * M / (m * (((q * N : ℕ) : ℝ) + 3)) ≤ τ / 16 := by
  obtain ⟨q, hq⟩ := exists_nat_ge (96 * M / (m * τ))
  refine ⟨q, ?_⟩
  have hqN : (q : ℝ) ≤ ((q * N : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right q hN
  have h1 : (q : ℝ) * (m * τ) ≤ ((q * N : ℕ) : ℝ) * (m * τ) :=
    mul_le_mul_of_nonneg_right hqN (by positivity)
  rw [div_le_iff₀ (by positivity)] at hq
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_pos hm hτ]

/-- **(ii′) ⟹ (b)**: if the density condition (1) holds for every translate of the grid of side
`r`, there is a uniformly separated `Γ` with `D⁻(Γ) > 1/(2π)` at whose points `μ` has mass at
all scales, uniformly. -/
theorem exists_concentration_of_forall_densityCondition {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {μ : Measure ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z₀ : ℂ, ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ DensityCondition ν μ r z₀ N δ) :
    ∃ Γ : Set ℂ, IsSeparated Γ ∧ criticalDensity < lowerDensity ν Γ ∧
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η) := by
  -- Step 0: common parameters.
  obtain ⟨n, hn, ha⟩ := exists_volume_goodSet_pos hr h
  set A := goodSet ν μ r n ∩ gridSquare r 0 0 0
  set τ : ℝ := 1 / (n : ℝ) with hτ_def
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := by rw [hτ_def, div_le_one (by positivity)]; exact hnR
  -- Step 1: heavy squares meet `P`.
  obtain ⟨ε, hε, hP⟩ := exists_inter_compl_lightUnion_nonempty μ hr hτ
  -- Step 2: a maximal `σ`-separated subset of `P`.
  obtain ⟨σ, hσ, hσr, hσa⟩ := exists_sigma hr hτ ha
  obtain ⟨Γ, hΓP, hsep, hΓ⟩ := exists_maximal_separated (lightUnion μ ε)ᶜ hσ
  -- Size of the blocks.
  obtain ⟨q, hq⟩ := exists_blockSize hφ.hm hτ (Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))
  -- Step 3 for the blocks of size `q n!`.
  have hAK : ∀ t ∈ A, ∀ j k : ℤ, ENNReal.ofReal (1 / (2 * Real.pi) * (1 + τ)) *
      ν (bigSquare r t (q * n.factorial) j k) ≤ heavyCount μ r t τ (q * n.factorial) j k :=
    fun t ht j k ↦ blockDensity_mul ht.1 q j k
  have hblocks := exists_translate_density_le hr hσ hσr hτ hτ1 inter_subset_right hσa hAK
    (fun t _ j k ht ↦ hP t j k ht) hΓ
  -- Step 4.
  have hdens := le_lowerDensity_of_blocks hφ hr hq hblocks
  refine ⟨Γ, ⟨σ, hσ, hsep⟩, (criticalDensity_lt_mul hτ hτ1).trans_le hdens, fun η hη ↦ ?_⟩
  obtain ⟨δ', hδ', hconc⟩ := exists_le_measure_ball_of_notMem_lightUnion μ hε hη
  exact ⟨δ', hδ', fun γ hγ ↦ hconc γ (hΓP hγ)⟩

/-- If the density condition (1) holds for every translate of the grid of side `r` (the integer
`N` and the threshold `δ` may depend on the translate), then `μ` is a sampling measure. -/
theorem isSamplingMeasure_of_forall_densityCondition {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ} {C : ℝ≥0}
    (hC : ∀ z : ℂ, μ (ball z 1) ≤ C) {r : ℝ} (hr : 0 < r)
    (h : ∀ z₀ : ℂ, ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ DensityCondition ν μ r z₀ N δ) :
    IsSamplingMeasure φ p μ := by
  obtain ⟨Γ, hsep, hdens, hconc⟩ := exists_concentration_of_forall_densityCondition hφ hr h
  exact isSamplingMeasure_of_concentration hφ hp hC hsep hdens hconc

/-- **Corrected Theorem, grid form** (NOTEBOOK N-02): the Theorem of p. 561 with "for every grid
of side `r`" in place of "a grid".  A measure `μ` is a sampling measure for `𝓕^p_φ` if and only
if `μ(D(z, 1)) ≤ C` for all `z` and there is `r > 0` such that for every grid of squares of side
`r` (every translate of the axis-parallel grid) there are an integer `N` and a `δ > 0`, which may
depend on the translate, with `inf_S n(S) / ∫_S Δφ > 1 / (2π)`. -/
theorem sampling_measure_iff_grid {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℂ) :
    IsSamplingMeasure φ p μ ↔
      (∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ z₀ : ℂ, ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ DensityCondition ν μ r z₀ N δ := by
  constructor
  · intro hμ
    refine ⟨(isCarlesonMeasure_iff hφ hp μ).1 hμ.isCarlesonMeasure, ?_⟩
    obtain ⟨r₀, hr₀, hδ⟩ := densityCondition_of_isSamplingMeasure hφ hp hμ
    obtain ⟨δ, hδ0, hN⟩ := hδ r₀ hr₀ le_rfl
    refine ⟨r₀, hr₀, fun z₀ ↦ ?_⟩
    obtain ⟨N, -, hN⟩ := hN z₀
    exact ⟨N, δ, hδ0, hN⟩
  · rintro ⟨⟨C, hC⟩, r, hr, h⟩
    exact isSamplingMeasure_of_forall_densityCondition hφ hp hC hr h

end SM
