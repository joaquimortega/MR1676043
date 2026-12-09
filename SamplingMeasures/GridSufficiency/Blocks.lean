/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingMeasures.Grid

/-!
# M09, part 1 — Common parameters for the translates of a grid; maximal separated sets

Steps 0 and 2 of `blueprint/M09_GridSufficiency.md`.

* `heavyCount` decreases when the threshold increases (`heavyCount_anti`);
* the density condition (1) forces `N ≥ 1` and has a real margin `1 + τ`
  (`pos_of_densityCondition`, `exists_margin_of_densityCondition`), and the inequality
  `ofReal (crit (1 + τ)) ν(S) ≤ n(S)` passes from `N`-blocks to `(q N)`-blocks
  (`blockDensity_mul`);
* `goodSet ν μ r n` is the set of the vertices `t` for which (1) holds with `N = n!`,
  `δ = 1/n` and margin `1 + 1/n`; if (1) holds for every translate of the grid, one of these
  sets has positive outer measure in the square `[0, r)²` (`exists_volume_goodSet_pos`);
* maximal `σ`-separated subsets (`exists_maximal_separated`).
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

@[expose] public noncomputable section

namespace SM

variable {ν μ : Measure ℂ} {r : ℝ} {z₀ : ℂ}

/-! ## Step 0: common parameters -/

/-- Lowering the threshold can only increase the number of heavy squares. -/
theorem heavyCount_anti {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) (N : ℕ) (j k : ℤ) :
    heavyCount μ r z₀ δ₂ N j k ≤ heavyCount μ r z₀ δ₁ N j k := by
  classical
  unfold heavyCount
  refine Finset.card_le_card fun ab hab ↦ ?_
  rw [Finset.mem_filter] at hab ⊢
  exact ⟨hab.1, (ENNReal.ofReal_le_ofReal h).trans hab.2⟩

/-- The density condition (1) forces `N ≥ 1`: for `N = 0` the quotient is `0 / 0 = 0`. -/
theorem pos_of_densityCondition {N : ℕ} {δ : ℝ} (h : DensityCondition ν μ r z₀ N δ) : 0 < N := by
  refine Nat.pos_of_ne_zero fun hN ↦ ?_
  subst hN
  have h0 : ∀ j k : ℤ, heavyCount μ r z₀ δ 0 j k = 0 := fun j k ↦ by simp [heavyCount]
  unfold DensityCondition at h
  simp [h0] at h

/-- The density condition (1) holds with a real margin: there is `τ > 0` with
`(1 + τ) / (2π) · ν(S) ≤ n(S)` for every big square `S`. -/
theorem exists_margin_of_densityCondition {N : ℕ} {δ : ℝ} (h : DensityCondition ν μ r z₀ N δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ j k : ℤ,
      ENNReal.ofReal (1 / (2 * Real.pi) * (1 + τ)) * ν (bigSquare r z₀ N j k) ≤
        heavyCount μ r z₀ δ N j k := by
  obtain ⟨x, hcx, hxI⟩ := exists_between h
  have hxtop : x ≠ ⊤ := ne_top_of_lt hxI
  have hc : 0 < 1 / (2 * Real.pi) := by positivity
  have hcx' : 1 / (2 * Real.pi) < x.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal hc.le hxtop).1 hcx
  refine ⟨x.toReal / (1 / (2 * Real.pi)) - 1, by rw [sub_pos, one_lt_div hc]; exact hcx',
    fun j k ↦ ?_⟩
  have e : 1 / (2 * Real.pi) * (1 + (x.toReal / (1 / (2 * Real.pi)) - 1)) = x.toReal := by
    rw [add_sub_cancel, mul_div_cancel₀ _ hc.ne']
  rw [e, ENNReal.ofReal_toReal hxtop]
  have hle : x ≤ (heavyCount μ r z₀ δ N j k : ℝ≥0∞) / ν (bigSquare r z₀ N j k) :=
    hxI.le.trans ((iInf_le _ j).trans (iInf_le _ k))
  rcases eq_or_ne (ν (bigSquare r z₀ N j k)) 0 with hν | hν
  · simp [hν]
  · exact (ENNReal.le_div_iff_mul_le (Or.inl hν) (Or.inr (ENNReal.natCast_ne_top _))).1 hle

/-- The inequality `c ν(S) ≤ n(S)` for all the `N`-blocks implies it for all the `(q N)`-blocks
(additivity of `ν` and of `heavyCount` over blocks). -/
theorem blockDensity_mul {N : ℕ} {δ : ℝ} {c : ℝ≥0∞}
    (h : ∀ j k : ℤ, c * ν (bigSquare r z₀ N j k) ≤ heavyCount μ r z₀ δ N j k) (q : ℕ) (j k : ℤ) :
    c * ν (bigSquare r z₀ (q * N) j k) ≤ heavyCount μ r z₀ δ (q * N) j k := by
  rw [measure_bigSquare_mul, heavyCount_mul, Finset.mul_sum]
  push_cast
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ ↦ h _ _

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
    (h : DensityCondition ν μ r t N δ) : ∃ n : ℕ, 1 ≤ n ∧ t ∈ goodSet ν μ r n := by
  have hN := pos_of_densityCondition h
  obtain ⟨τ, hτ, hτS⟩ := exists_margin_of_densityCondition h
  set n : ℕ := max N (⌈1 / δ⌉₊ + ⌈1 / τ⌉₊ + 1)
  have hNn : N ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := hN.trans_le hNn
  have hnR : (⌈1 / δ⌉₊ : ℝ) + ⌈1 / τ⌉₊ + 1 ≤ n := by exact_mod_cast le_max_right _ _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hδn : 1 / δ ≤ n := by
    linarith [Nat.le_ceil (1 / δ), Nat.cast_nonneg (α := ℝ) ⌈1 / τ⌉₊]
  have hτn : 1 / τ ≤ n := by
    linarith [Nat.le_ceil (1 / τ), Nat.cast_nonneg (α := ℝ) ⌈1 / δ⌉₊]
  have h1δ : 1 / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hδ] at hδn
    rw [div_le_iff₀ hnpos]
    linarith
  have h1τ : 1 / (n : ℝ) ≤ τ := by
    rw [div_le_iff₀ hτ] at hτn
    rw [div_le_iff₀ hnpos]
    linarith
  refine ⟨n, hn1, ?_⟩
  intro j k
  obtain ⟨q, hq⟩ : N ∣ n.factorial := Nat.dvd_factorial hN hNn
  rw [hq, mul_comm N q]
  calc ENNReal.ofReal (1 / (2 * Real.pi) * (1 + 1 / (n : ℝ))) * ν (bigSquare r t (q * N) j k)
      ≤ ENNReal.ofReal (1 / (2 * Real.pi) * (1 + τ)) * ν (bigSquare r t (q * N) j k) := by
        gcongr
    _ ≤ heavyCount μ r t δ (q * N) j k := blockDensity_mul hτS q j k
    _ ≤ heavyCount μ r t (1 / (n : ℝ)) (q * N) j k := by
        exact_mod_cast heavyCount_anti h1δ _ _ _

/-- If (1) holds for every translate of the grid of side `r`, one of the sets `goodSet ν μ r n`,
`n ≥ 1`, meets the square `[0, r)²` in a set of positive outer measure. -/
theorem exists_volume_goodSet_pos (hr : 0 < r)
    (h : ∀ t : ℂ, ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ DensityCondition ν μ r t N δ) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 < volume (goodSet ν μ r n ∩ gridSquare r 0 0 0) := by
  have hcov : gridSquare r 0 0 0 ⊆ ⋃ n : ℕ, goodSet ν μ r (n + 1) ∩ gridSquare r 0 0 0 := by
    intro t ht
    obtain ⟨N, δ, hδ, hD⟩ := h t
    obtain ⟨n, hn, htn⟩ := exists_mem_goodSet hδ hD
    refine mem_iUnion.2 ⟨n - 1, ?_, ht⟩
    rwa [Nat.sub_add_cancel hn]
  have hpos : 0 < volume (gridSquare r (0 : ℂ) 0 0) := by
    rw [volume_gridSquare hr.le]
    exact ENNReal.ofReal_pos.2 (by positivity)
  have hsum := hpos.trans_le ((measure_mono hcov).trans (measure_iUnion_le _))
  by_contra hcon
  push Not at hcon
  have h0 : ∀ n : ℕ, volume (goodSet ν μ r (n + 1) ∩ gridSquare r 0 0 0) = 0 :=
    fun n ↦ nonpos_iff_eq_zero.1 (hcon (n + 1) (by omega))
  simp [h0] at hsum

/-! ## Step 2: maximal separated subsets -/

/-- Every set `P` has a maximal `σ`-separated subset `Γ`: the points of `Γ` are at mutual
distance `≥ σ` and every point of `P` is at distance `< σ` from `Γ`. -/
theorem exists_maximal_separated (P : Set ℂ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ Γ ⊆ P, (∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → σ ≤ dist a b) ∧ ∀ p ∈ P, ∃ γ ∈ Γ, dist p γ < σ := by
  let S : Set (Set ℂ) := {G | G ⊆ P ∧ ∀ a ∈ G, ∀ b ∈ G, a ≠ b → σ ≤ dist a b}
  obtain ⟨Γ, hΓ⟩ := zorn_subset S fun c hcS hc ↦ by
    refine ⟨⋃₀ c, ⟨sUnion_subset fun G hG ↦ (hcS hG).1, ?_⟩, fun G hG ↦ subset_sUnion_of_mem hG⟩
    rintro a ⟨G, hG, ha⟩ b ⟨G', hG', hb⟩ hab
    rcases hc.total hG hG' with h | h
    · exact (hcS hG').2 a (h ha) b hb hab
    · exact (hcS hG).2 a ha b (h hb) hab
  refine ⟨Γ, hΓ.prop.1, hΓ.prop.2, fun p hp ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hins : insert p Γ ∈ S := by
    refine ⟨insert_subset hp hΓ.prop.1, ?_⟩
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact absurd rfl hab
    · exact hcon b hb
    · rw [dist_comm]
      exact hcon a ha
    · exact hΓ.prop.2 a ha b hb hab
  have hpΓ : p ∈ Γ := hΓ.2 hins (subset_insert p Γ) (mem_insert p Γ)
  have h0 := hcon p hpΓ
  rw [dist_self] at h0
  linarith

end SM
