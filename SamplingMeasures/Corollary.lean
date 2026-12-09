/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.GridSufficiency
import SamplingMeasures.Necessity

/-!
# M10 — The Corollary of Janson–Peetre–Rochberg (p. 562)

For a set `E ⊆ ℂ`, the reverse Carleson inequality `‖f‖^p_{φ,p} ≲ ∫_E |f|^p e^{-pφ} dm` holds
for all `f ∈ 𝓕^p_φ` if and only if `E` is relatively dense.  The paper calls it "a direct
consequence of the theorem"; the "if" half rests on the "if" direction of the Theorem, which is
false as printed (NOTEBOOK N-01), and is derived here from the corrected Theorem, grid form
(N-02):

* "if" (`isReverseCarlesonMeasure_of_isRelativelyDense`): for a suitable small side `r`, every
  translate of the grid of side `r` satisfies the density condition (1) for `χ_E dm`, with `N r`
  about `2R` and `δ = β / (2 N²)` (`densityCondition_volume_restrict`); then
  `isSamplingMeasure_of_forall_densityCondition` (M09);
* "only if" (`isRelativelyDense_of_isReverseCarlesonMeasure`): `χ_E dm` is then a sampling measure
  (the upper inequality is trivial) and `densityCondition_of_isSamplingMeasure` (M08) puts a
  little square with `|E ∩ s| ≥ δ` in every big square of one grid.

Neither direction uses the measurability of `E`.

See `blueprint/M10_Corollary.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SM

/-! ## `χ_E dm` is a Carleson measure -/

/-- `χ_E dm` is a Carleson measure, with constant `1`. -/
theorem isCarlesonMeasure_volume_restrict (φ : ℂ → ℝ) (p : ℝ) (E : Set ℂ) :
    IsCarlesonMeasure φ p (volume.restrict E) := by
  refine ⟨1, fun f _ ↦ ?_⟩
  rw [ENNReal.coe_one, one_mul]
  exact weightedIntegral_restrict_le φ p volume E f

/-! ## The density condition (1) for `χ_E dm` -/

/-- If every little square of a big square has mass `≤ c`, the mass of the big square is at most
`n(S) c + N² δ`: the heavy squares contribute at most `c` each, the light ones less than `δ`. -/
theorem measure_bigSquare_le_heavyCount_mul_add (μ : Measure ℂ) {r : ℝ} {z₀ : ℂ} {c : ℝ≥0∞}
    (hc : ∀ j k, μ (gridSquare r z₀ j k) ≤ c) (δ : ℝ) (N : ℕ) (j k : ℤ) :
    μ (bigSquare r z₀ N j k) ≤
      heavyCount μ r z₀ δ N j k * c + (N : ℝ≥0∞) ^ 2 * ENNReal.ofReal δ := by
  classical
  rw [measure_bigSquare, heavyCount_eq_sum]
  push_cast
  calc ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, μ (gridSquare r z₀ (j + a) (k + b))
      ≤ ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          ((if ENNReal.ofReal δ ≤ μ (gridSquare r z₀ (j + a) (k + b)) then 1 else 0) * c +
            ENNReal.ofReal δ) := by
        gcongr with a _ b _
        split_ifs with h
        · rw [one_mul]
          exact le_add_right (hc _ _)
        · rw [zero_mul, zero_add]
          exact (not_le.1 h).le
    _ = (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          (if ENNReal.ofReal δ ≤ μ (gridSquare r z₀ (j + a) (k + b)) then 1 else 0)) * c +
          (N : ℝ≥0∞) ^ 2 * ENNReal.ofReal δ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring

/-- A uniform lower bound `a ν(S) ≤ n(S)`, `a > 1/(2π)`, over the big squares gives the density
condition (1). -/
theorem densityCondition_of_mul_le_heavyCount {ν μ : Measure ℂ} {r : ℝ} {z₀ : ℂ} {N : ℕ}
    {δ : ℝ} {a : ℝ≥0∞} (ha : criticalDensity < a)
    (hν0 : ∀ j k, ν (bigSquare r z₀ N j k) ≠ 0) (hν : ∀ j k, ν (bigSquare r z₀ N j k) ≠ ∞)
    (h : ∀ j k, a * ν (bigSquare r z₀ N j k) ≤ heavyCount μ r z₀ δ N j k) :
    DensityCondition ν μ r z₀ N δ := by
  refine ha.trans_le (le_iInf₂ fun j k ↦ ?_)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (hν0 j k)) (Or.inl (hν j k))]
  exact h j k

/-- If `|E ∩ D(z, R)| ≥ β` for all `z` and `N r ≥ 2R`, every big square of side `N r` carries
`χ_E`-mass at least `β`: it contains a disc of radius `R`. -/
private theorem ofReal_le_volume_restrict_bigSquare {E : Set ℂ} {R β : ℝ}
    (hE : ∀ z : ℂ, ENNReal.ofReal β ≤ volume (E ∩ ball z R)) {r : ℝ} {N : ℕ}
    (hN : 2 * R ≤ N * r) (z₀ : ℂ) (j k : ℤ) :
    ENNReal.ofReal β ≤ volume.restrict E (bigSquare r z₀ N j k) := by
  have hsub : ball (z₀ + ⟨r * (j + N / 2), r * (k + N / 2)⟩) R ⊆ bigSquare r z₀ N j k :=
    (ball_subset_ball (by linarith)).trans (ball_subset_bigSquare r z₀ N j k)
  rw [Measure.restrict_apply (measurableSet_bigSquare r z₀ N j k)]
  exact (hE _).trans (measure_mono fun x hx ↦ ⟨hsub hx.2, hx.1⟩)

/-- **The key estimate of the Corollary, "if"** (p. 562).  Let `|E ∩ D(z, R)| ≥ β` for all `z`,
and let `0 < r ≤ min 1 (β / (M (2R + 1)²))`, `N = ⌈2R / r⌉`, `δ = β / (2N²)`.  Then every big square
`S` of every grid of side `r` has `n(S) ≥ ν(S) / 2` for `μ = χ_E dm`. -/
theorem half_mul_measure_bigSquare_le_heavyCount {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {E : Set ℂ} {R β : ℝ} (hR : 0 < R) (hβ : 0 < β)
    (hE : ∀ z : ℂ, ENNReal.ofReal β ≤ volume (E ∩ ball z R)) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hrβ : r ≤ β / (M * (2 * R + 1) ^ 2)) (z₀ : ℂ) (j k : ℤ) :
    ENNReal.ofReal (1 / 2) * ν (bigSquare r z₀ ⌈2 * R / r⌉₊ j k) ≤
      heavyCount (volume.restrict E) r z₀ (β / (2 * (⌈2 * R / r⌉₊ : ℝ) ^ 2)) ⌈2 * R / r⌉₊
        j k := by
  set N := ⌈2 * R / r⌉₊
  set δ := β / (2 * (N : ℝ) ^ 2) with hδdef
  have hM := hφ.M_pos
  have h2R : 0 < 2 * R / r := by positivity
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.ceil_pos.2 h2R)
  have hNr : 2 * R ≤ N * r := (div_le_iff₀ hr).1 (Nat.le_ceil _)
  have hNr' : N * r ≤ 2 * R + 1 := by
    have h1 : (N : ℝ) * r < (2 * R / r + 1) * r :=
      mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one h2R.le) hr
    rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at h1
    linarith
  -- `n(S) r² ≥ β / 2`
  have hc : ∀ j k, volume.restrict E (gridSquare r z₀ j k) ≤ ENNReal.ofReal (r ^ 2) :=
    fun j k ↦ (Measure.restrict_apply_le _ _).trans (volume_gridSquare hr.le z₀ j k).le
  have h1 := measure_bigSquare_le_heavyCount_mul_add (volume.restrict E) hc δ N j k
  have h2 := ofReal_le_volume_restrict_bigSquare hE hNr z₀ j k
  have hNδ : (N : ℝ≥0∞) ^ 2 * ENNReal.ofReal δ = ENNReal.ofReal (β / 2) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), hδdef]
    congr 1
    field_simp
  have hhalf : ENNReal.ofReal β = ENNReal.ofReal (β / 2) + ENNReal.ofReal (β / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have h3 : ENNReal.ofReal (β / 2) ≤
      heavyCount (volume.restrict E) r z₀ δ N j k * ENNReal.ofReal (r ^ 2) := by
    have h12 := h2.trans h1
    rw [hNδ, hhalf] at h12
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h12
  -- `ν(S) ≤ M (N r)² ≤ M (2R + 1)²`
  have h4 : ν (bigSquare r z₀ N j k) ≤ ENNReal.ofReal (M * (2 * R + 1) ^ 2) := by
    refine (hφ.measure_le _ (measurableSet_bigSquare r z₀ N j k)).trans ?_
    rw [volume_bigSquare hr.le, ← ENNReal.ofReal_mul hM.le]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNr' 2) hM.le)
  -- the choice of `r`
  have hQ : 0 < M * (2 * R + 1) ^ 2 := by positivity
  have hrQ : r * (M * (2 * R + 1) ^ 2) ≤ β := (le_div_iff₀ hQ).1 hrβ
  have h5 : 1 / 2 * (M * (2 * R + 1) ^ 2) * r ^ 2 ≤ β / 2 := by
    have h6 : r * (r * (M * (2 * R + 1) ^ 2)) ≤ 1 * β :=
      mul_le_mul hr1 hrQ (by positivity) zero_le_one
    nlinarith
  have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  rw [← ENNReal.mul_le_mul_iff_left hr2 ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (1 / 2) * ν (bigSquare r z₀ N j k) * ENNReal.ofReal (r ^ 2)
      ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (M * (2 * R + 1) ^ 2) *
          ENNReal.ofReal (r ^ 2) := by gcongr
    _ = ENNReal.ofReal (1 / 2 * (M * (2 * R + 1) ^ 2) * r ^ 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (β / 2) := ENNReal.ofReal_le_ofReal h5
    _ ≤ _ := h3

/-- **The density condition (1) for `χ_E dm`** (Corollary, "if"): with `r`, `N`, `δ` as in
`half_mul_measure_bigSquare_le_heavyCount`, every translate of the grid of side `r` satisfies (1)
(with `n(S) / ν(S) ≥ 1/2 > 1/(2π)`). -/
theorem densityCondition_volume_restrict {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {E : Set ℂ} {R β : ℝ} (hR : 0 < R) (hβ : 0 < β)
    (hE : ∀ z : ℂ, ENNReal.ofReal β ≤ volume (E ∩ ball z R)) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hrβ : r ≤ β / (M * (2 * R + 1) ^ 2)) (z₀ : ℂ) :
    DensityCondition ν (volume.restrict E) r z₀ ⌈2 * R / r⌉₊
      (β / (2 * (⌈2 * R / r⌉₊ : ℝ) ^ 2)) := by
  have hN0 : (0 : ℝ) < ⌈2 * R / r⌉₊ := Nat.cast_pos.2 (Nat.ceil_pos.2 (by positivity))
  have hvol : ∀ j k, volume (bigSquare r z₀ ⌈2 * R / r⌉₊ j k) =
      ENNReal.ofReal ((⌈2 * R / r⌉₊ * r) ^ 2) := fun j k ↦ volume_bigSquare hr.le z₀ _ j k
  refine densityCondition_of_mul_le_heavyCount (a := ENNReal.ofReal (1 / 2)) ?_ (fun j k ↦ ?_)
    (fun j k ↦ ?_) (half_mul_measure_bigSquare_le_heavyCount hφ hR hβ hE hr hr1 hrβ z₀)
  · rw [criticalDensity, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have hπ := Real.pi_gt_three
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · refine (lt_of_lt_of_le ?_ (hφ.measure_ge _ (measurableSet_bigSquare r z₀ _ j k))).ne'
    have hpos : 0 < ((⌈2 * R / r⌉₊ : ℝ) * r) ^ 2 := pow_pos (mul_pos hN0 hr) 2
    rw [hvol]
    exact ENNReal.mul_pos (by simp [hφ.hm]) (ENNReal.ofReal_pos.2 hpos).ne'
  · refine ne_top_of_le_ne_top ?_ (hφ.measure_le _ (measurableSet_bigSquare r z₀ _ j k))
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-! ## The two directions of the Corollary -/

/-- **Corollary, "if"** (p. 562): if `E` is relatively dense then
`‖f‖^p_{φ,p} ≲ ∫_E |f|^p e^{-pφ} dm` for all `f ∈ 𝓕^p_φ`.  (`E` need not be measurable.) -/
theorem isReverseCarlesonMeasure_of_isRelativelyDense {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {E : Set ℂ}
    (hE : IsRelativelyDense E) : IsReverseCarlesonMeasure φ p (volume.restrict E) := by
  obtain ⟨R, β, hR, hβ, hE⟩ := hE
  have hM := hφ.M_pos
  have hr : 0 < min 1 (β / (M * (2 * R + 1) ^ 2)) := lt_min one_pos (by positivity)
  have hC : ∀ z : ℂ, volume.restrict E (ball z 1) ≤ (NNReal.pi : ℝ≥0∞) := fun z ↦
    (Measure.restrict_apply_le _ _).trans (by simp [Complex.volume_ball])
  refine (isSamplingMeasure_of_forall_densityCondition hφ hp hC hr fun z₀ ↦
    ⟨_, _, ?_, densityCondition_volume_restrict hφ hR hβ hE hr (min_le_left _ _)
      (min_le_right _ _) z₀⟩).isReverseCarlesonMeasure
  have hN0 : (0 : ℝ) < ⌈2 * R / min 1 (β / (M * (2 * R + 1) ^ 2))⌉₊ :=
    Nat.cast_pos.2 (Nat.ceil_pos.2 (by positivity))
  exact div_pos hβ (mul_pos two_pos (pow_pos hN0 2))

/-- Under the density condition (1), every big square contains a heavy little square. -/
theorem exists_heavy_of_densityCondition {ν μ : Measure ℂ} {r : ℝ} {z₀ : ℂ} {N : ℕ} {δ : ℝ}
    (h : DensityCondition ν μ r z₀ N δ) (j k : ℤ) :
    ∃ a < N, ∃ b < N, ENNReal.ofReal δ ≤ μ (gridSquare r z₀ (j + a) (k + b)) := by
  unfold DensityCondition at h
  have h1 : criticalDensity < heavyCount μ r z₀ δ N j k / ν (bigSquare r z₀ N j k) :=
    lt_of_lt_of_le h (iInf_le_of_le j (iInf_le_of_le k le_rfl))
  have h2 : heavyCount μ r z₀ δ N j k ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, ENNReal.zero_div] at h1
    exact not_lt_zero h1
  unfold heavyCount at h2
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h2)
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
  exact ⟨a, hab.1.1, b, hab.1.2, hab.2⟩

/-- **Corollary, "only if"** (p. 562): if `‖f‖^p_{φ,p} ≲ ∫_E |f|^p e^{-pφ} dm` for all
`f ∈ 𝓕^p_φ` then `E` is relatively dense.  (`E` need not be measurable.) -/
theorem isRelativelyDense_of_isReverseCarlesonMeasure {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {E : Set ℂ}
    (h : IsReverseCarlesonMeasure φ p (volume.restrict E)) : IsRelativelyDense E := by
  obtain ⟨r, hr, hdc⟩ := densityCondition_of_isSamplingMeasure hφ hp
    ((isCarlesonMeasure_volume_restrict φ p E).isSamplingMeasure h)
  obtain ⟨δ, hδ, hz⟩ := hdc r hr le_rfl
  obtain ⟨N, hN, hDC⟩ := hz 0
  refine ⟨√2 * (N * r) + 1, δ, by positivity, hδ, fun z ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := exists_heavy_of_densityCondition hDC (gridIndex r 0 z).1
    (gridIndex r 0 z).2
  rw [Measure.restrict_apply (measurableSet_gridSquare _ _ _ _)] at hab
  refine hab.trans (measure_mono fun w hw ↦ ⟨hw.2, ?_⟩)
  have hz : z ∈ bigSquare r 0 N (gridIndex r 0 z).1 (gridIndex r 0 z).2 :=
    gridSquare_subset_bigSquare (a := 0) (b := 0) hN hN r 0 _ _
      (by simpa using mem_gridSquare_gridIndex hr 0 z)
  have hw' : w ∈ bigSquare r 0 N (gridIndex r 0 z).1 (gridIndex r 0 z).2 :=
    gridSquare_subset_bigSquare ha hb r 0 _ _ hw.1
  rw [mem_ball]
  linarith [dist_le_of_mem_bigSquare hw' hz]

/-- **Corollary** (Janson–Peetre–Rochberg, p. 562).  A set `E ⊆ ℂ` satisfies
`∫_ℂ |f|^p e^{-pφ} dm ≲ ∫_E |f|^p e^{-pφ} dm` for all `f ∈ 𝓕^p_φ` if and only if `E` is
relatively dense in `ℂ`, that is, `inf_{z ∈ ℂ} |E ∩ D(z, R)| > 0` for some `R > 0`.  The paper
assumes `E` measurable; this is not needed (`|·|` is the Lebesgue outer measure, NOTEBOOK N-15). -/
theorem corollary_JPR {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {E : Set ℂ} :
    IsReverseCarlesonMeasure φ p (volume.restrict E) ↔ IsRelativelyDense E :=
  ⟨isRelativelyDense_of_isReverseCarlesonMeasure hφ hp,
    isReverseCarlesonMeasure_of_isRelativelyDense hφ hp⟩

end SM
