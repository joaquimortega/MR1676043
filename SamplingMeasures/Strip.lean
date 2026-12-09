/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.Necessity

/-!
# M10 — Erasing the mass of a sampling measure on a strip (p. 562)

"If we have a sampling measure `μ` and we alter it by erasing its mass on an arbitrary big strip
it will remain a sampling measure" (p. 562).  The paper justifies it through the density
condition (1), whose sufficiency is false as printed (NOTEBOOK N-01); here it is derived from the
corrected Theorem, sequence form (N-02):

* `μ` sampling gives a `σ`-separated `Γ` with `D⁻_φ(Γ) > 1/(2π)` around whose points `μ` has mass
  at every scale (`exists_concentration_of_isSamplingMeasure`, M06);
* the points of `Γ` in the strip `T₁` of half-width `|W| + 1` are at most `O(R)` in a disc of
  radius `R` (`encard_inter_strip_inter_ball_le`: count grid squares of side `σ/2` in the rotated
  coordinates `z ↦ ū z`), while `ν(D(z, R)) ≥ m π R²`, so `Γ' = Γ ∖ T₁` keeps the lower density
  (`criticalDensity_lt_lowerDensity_diff`);
* the discs `D(γ, η)`, `γ ∈ Γ'`, `η ≤ 1`, do not meet the strip `T`, so `μ|_{Tᶜ}` has the same
  mass on them; `isSamplingMeasure_of_concentration` (M05) concludes.

See `blueprint/M10_Corollary.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section

namespace SM

/-! ## Discs of a bounded-Laplacian weight -/

/-- `ν(D(z, R)) ≥ m π R²` for `R ≥ 0`. -/
private theorem IsBoundedLapWeight.ofReal_mul_le_measure_ball {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ENNReal.ofReal (m * Real.pi * R ^ 2) ≤ ν (ball z R) := by
  refine le_trans (le_of_eq ?_) (hφ.measure_ge _ measurableSet_ball)
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hφ.hm.le]
  ring_nf

/-- `ν(D(z, R)) > 0` for `R > 0`. -/
private theorem IsBoundedLapWeight.measure_ball_ne_zero {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) (z : ℂ) {R : ℝ} (hR : 0 < R) : ν (ball z R) ≠ 0 := by
  have hm := hφ.hm
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity))
    (hφ.ofReal_mul_le_measure_ball z hR.le)).ne'

/-- `ν(D(z, R)) < ∞`. -/
private theorem IsBoundedLapWeight.measure_ball_ne_top {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) (z : ℂ) (R : ℝ) : ν (ball z R) ≠ ∞ := by
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    (hφ.measure_le _ measurableSet_ball)

/-! ## Removing points of zero density -/

/-- Removing from `Γ` a set `A` that carries, for every `ε > 0` and all large `R`, at most
`ε ν(D(z, R))` points of `Γ` in every disc `D(z, R)` does not destroy the strict inequality
`D⁻_φ(Γ) > 1/(2π)`. -/
theorem criticalDensity_lt_lowerDensity_diff {ν : Measure ℂ} {Γ A : Set ℂ}
    (hΓ : criticalDensity < lowerDensity ν Γ)
    (hν0 : ∀ z : ℂ, ∀ R : ℝ, 0 < R → ν (ball z R) ≠ 0) (hν : ∀ z : ℂ, ∀ R : ℝ, ν (ball z R) ≠ ∞)
    (hA : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ z : ℂ,
      ((Γ ∩ A ∩ ball z R).encard : ℝ≥0∞) ≤ ENNReal.ofReal ε * ν (ball z R)) :
    criticalDensity < lowerDensity ν (Γ \ A) := by
  unfold lowerDensity at hΓ ⊢
  obtain ⟨t, -, hct, htL⟩ := ENNReal.lt_iff_exists_real_btwn.1 hΓ
  have hc : 1 / (2 * Real.pi) < t :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hct
  set d := (t - 1 / (2 * Real.pi)) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hc0 : 0 < 1 / (2 * Real.pi) := by positivity
  refine lt_of_lt_of_le (b := ENNReal.ofReal (t - d)) ?_ (le_liminf_of_le (by isBoundedDefault) ?_)
  · rw [criticalDensity, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  filter_upwards [eventually_lt_of_lt_liminf htL, hA d hd0, eventually_gt_atTop 0]
    with R hR hAR hR0
  refine le_iInf fun z ↦ ?_
  have h1 : ENNReal.ofReal t < ((Γ ∩ ball z R).encard : ℝ≥0∞) / ν (ball z R) :=
    lt_of_lt_of_le hR (iInf_le _ z)
  have h2 : ENNReal.ofReal t * ν (ball z R) ≤ (Γ ∩ ball z R).encard :=
    ENNReal.mul_le_of_le_div h1.le
  have h3 : ((Γ ∩ ball z R).encard : ℝ≥0∞) ≤
      ((Γ \ A) ∩ ball z R).encard + (Γ ∩ A ∩ ball z R).encard := by
    have hsub : Γ ∩ ball z R ⊆ ((Γ \ A) ∩ ball z R) ∪ (Γ ∩ A ∩ ball z R) := by
      rintro x ⟨hxΓ, hxB⟩
      by_cases hxA : x ∈ A
      · exact Or.inr ⟨⟨hxΓ, hxA⟩, hxB⟩
      · exact Or.inl ⟨⟨hxΓ, hxA⟩, hxB⟩
    exact_mod_cast (encard_le_encard hsub).trans (encard_union_le _ _)
  have h4 : ENNReal.ofReal t = ENNReal.ofReal (t - d) + ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_add (by linarith) hd0.le, sub_add_cancel]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (hν0 z R hR0)) (Or.inl (hν z R))]
  refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal d * ν (ball z R))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hν z R)) ?_
  calc ENNReal.ofReal (t - d) * ν (ball z R) + ENNReal.ofReal d * ν (ball z R)
      = ENNReal.ofReal t * ν (ball z R) := by rw [h4, add_mul]
    _ ≤ _ := h2.trans h3
    _ ≤ _ := by gcongr; exact hAR z

/-! ## Counting separated points in a strip -/

/-- At most `2ρ/h + 2` integers `n` satisfy `⌊(x - ρ)/h⌋ ≤ n ≤ ⌊(x + ρ)/h⌋`. -/
private theorem card_Icc_floor_le {h : ℝ} (hh : 0 < h) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) :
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

/-- A `σ`-separated set inside the rectangle `|Re v - x| ≤ ρ`, `|Im v - y| ≤ w` has at most
`(4ρ/σ + 2)(4w/σ + 2)` points: distinct points lie in distinct squares of the grid of side
`σ/2`. -/
theorem encard_le_of_isSeparated_of_rect {P : Set ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → σ ≤ dist a b) {x y ρ w : ℝ} (hρ : 0 ≤ ρ) (hw : 0 ≤ w)
    (hP : ∀ v ∈ P, |v.re - x| ≤ ρ ∧ |v.im - y| ≤ w) :
    (P.encard : ℝ≥0∞) ≤ ENNReal.ofReal ((4 * ρ / σ + 2) * (4 * w / σ + 2)) := by
  set t := σ / 2 with ht
  have ht0 : 0 < t := by positivity
  have hs2 : √2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  have hinj : InjOn (gridIndex t 0) P := by
    intro a ha b hb hab
    by_contra hne
    have ha' := mem_gridSquare_gridIndex ht0 0 a
    have hb' : b ∈ gridSquare t 0 (gridIndex t 0 a).1 (gridIndex t 0 a).2 :=
      hab ▸ mem_gridSquare_gridIndex ht0 0 b
    have hd := dist_le_of_mem_gridSquare ha' hb'
    have hs := hsep a ha b hb hne
    have : √2 * t < σ := by rw [ht]; nlinarith
    linarith
  set F : Finset (ℤ × ℤ) := Finset.Icc ⌊(x - ρ) / t⌋ ⌊(x + ρ) / t⌋ ×ˢ
    Finset.Icc ⌊(y - w) / t⌋ ⌊(y + w) / t⌋ with hF
  have hmaps : gridIndex t 0 '' P ⊆ (F : Set (ℤ × ℤ)) := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h1, h2⟩ := hP v hv
    rw [abs_le] at h1 h2
    simp only [hF, Finset.coe_product, Finset.coe_Icc, mem_prod, mem_Icc, gridIndex, sub_zero]
    refine ⟨⟨Int.floor_mono ?_, Int.floor_mono ?_⟩, Int.floor_mono ?_, Int.floor_mono ?_⟩ <;>
      gcongr <;> linarith
  have hcard : P.encard ≤ F.card := by
    rw [← hinj.encard_image, ← encard_coe_eq_coe_finsetCard]
    exact encard_le_encard hmaps
  have e1 : 2 * ρ / t = 4 * ρ / σ := by rw [ht]; field_simp; ring
  have e2 : 2 * w / t = 4 * w / σ := by rw [ht]; field_simp; ring
  have hFr : (F.card : ℝ) ≤ (4 * ρ / σ + 2) * (4 * w / σ + 2) := by
    rw [hF, Finset.card_product, Nat.cast_mul, ← e1, ← e2]
    exact mul_le_mul (card_Icc_floor_le ht0 hρ x) (card_Icc_floor_le ht0 hw y)
      (Nat.cast_nonneg _) (by positivity)
  calc (P.encard : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) := by exact_mod_cast hcard
    _ = ENNReal.ofReal (F.card : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hFr

/-- Multiplication by `ū`, `|u| = 1`, is an isometry of `ℂ`. -/
private theorem dist_conj_mul_conj_mul {u : ℂ} (hu : ‖u‖ = 1) (a b : ℂ) :
    dist (conj u * a) (conj u * b) = dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_conj, hu, one_mul]

/-- A `σ`-separated set has at most `(4R/σ + 2)(4V/σ + 2)` points in `strip u c V ∩ D(z, R)`:
linear growth in `R`. -/
theorem encard_inter_strip_inter_ball_le {Γ : Set ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → σ ≤ dist a b) {u : ℂ} (hu : ‖u‖ = 1) (c : ℝ) {V : ℝ}
    (hV : 0 ≤ V) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ((Γ ∩ strip u c V ∩ ball z R).encard : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 * R / σ + 2) * (4 * V / σ + 2)) := by
  have hu0 : conj u ≠ 0 := by
    intro h0
    rw [map_eq_zero] at h0
    simp [h0] at hu
  have hinj : InjOn (fun w ↦ conj u * w) (Γ ∩ strip u c V ∩ ball z R) :=
    fun a _ b _ hab ↦ mul_left_cancel₀ hu0 hab
  rw [← hinj.encard_image]
  refine encard_le_of_isSeparated_of_rect hσ ?_ hR hV (x := (conj u * z).re) (y := c) ?_
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [dist_conj_mul_conj_mul hu]
    exact hsep a ha.1.1 b hb.1.1 fun h ↦ hab (h ▸ rfl)
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨?_, hv.1.2⟩
    have hvz : dist (conj u * v) (conj u * z) < R := by
      rw [dist_conj_mul_conj_mul hu]
      exact mem_ball.1 hv.2
    calc |(conj u * v).re - (conj u * z).re| = |(conj u * v - conj u * z).re| := by
          rw [Complex.sub_re]
      _ ≤ ‖conj u * v - conj u * z‖ := Complex.abs_re_le_norm _
      _ = dist (conj u * v) (conj u * z) := (dist_eq_norm _ _).symm
      _ ≤ R := hvz.le

/-- The points of a separated `Γ` in a strip have zero density: for every `ε > 0` and all large
`R`, `#(Γ ∩ T ∩ D(z, R)) ≤ ε ν(D(z, R))` for all `z`. -/
theorem eventually_encard_inter_strip_le {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {Γ : Set ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → σ ≤ dist a b) {u : ℂ} (hu : ‖u‖ = 1) (c : ℝ) {V : ℝ}
    (hV : 0 ≤ V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ z : ℂ,
      ((Γ ∩ strip u c V ∩ ball z R).encard : ℝ≥0∞) ≤ ENNReal.ofReal ε * ν (ball z R) := by
  have hm := hφ.hm
  have hB : 0 < 4 * V / σ + 2 := by positivity
  have hκ : 0 < ε * (m * Real.pi) := by positivity
  filter_upwards [eventually_ge_atTop (max 1 ((4 / σ + 2) * (4 * V / σ + 2) / (ε * (m * Real.pi))))]
    with R hR z
  have hR1 : 1 ≤ R := le_of_max_le_left hR
  have hR2 := (div_le_iff₀ hκ).1 (le_of_max_le_right hR)
  refine (encard_inter_strip_inter_ball_le hσ hsep hu c hV z (by linarith)).trans ?_
  refine le_trans ?_ (mul_le_mul' le_rfl (hφ.ofReal_mul_le_measure_ball z (by linarith)))
  rw [← ENNReal.ofReal_mul hε.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : 4 * R / σ + 2 ≤ (4 / σ + 2) * R := by
    have : 4 * R / σ = 4 / σ * R := by ring
    rw [this]
    nlinarith
  calc (4 * R / σ + 2) * (4 * V / σ + 2) ≤ (4 / σ + 2) * R * (4 * V / σ + 2) :=
        mul_le_mul_of_nonneg_right e hB.le
    _ = (4 / σ + 2) * (4 * V / σ + 2) * R := by ring
    _ ≤ R * (ε * (m * Real.pi)) * R := mul_le_mul_of_nonneg_right hR2 (by linarith)
    _ = ε * (m * Real.pi * R ^ 2) := by ring

/-! ## Discs away from the strip -/

/-- A unit disc centred outside the strip of half-width `|W| + 1` does not meet the strip of
half-width `W`. -/
private theorem ball_subset_compl_strip {u : ℂ} (hu : ‖u‖ = 1) {c W : ℝ} {γ : ℂ}
    (hγ : γ ∉ strip u c (|W| + 1)) : ball γ 1 ⊆ (strip u c W)ᶜ := by
  intro w hw hwT
  apply hγ
  have h1 : |(conj u * γ).im - (conj u * w).im| ≤ dist γ w := by
    rw [← dist_conj_mul_conj_mul hu, dist_eq_norm, ← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have h2 : dist γ w < 1 := by
    rw [dist_comm]
    exact mem_ball.1 hw
  have h3 : |(conj u * w).im - c| ≤ W := hwT
  change |(conj u * γ).im - c| ≤ |W| + 1
  calc |(conj u * γ).im - c|
      ≤ |(conj u * γ).im - (conj u * w).im| + |(conj u * w).im - c| := abs_sub_le _ _ _
    _ ≤ 1 + |W| := add_le_add (h1.trans h2.le) (h3.trans (le_abs_self W))
    _ = |W| + 1 := add_comm _ _

/-! ## The remark of p. 562 -/

/-- **Remark (p. 562)**: erasing the mass of a sampling measure on a strip.  If `μ` is a sampling
measure for `𝓕^p_φ`, so is its restriction to the complement of any strip
`{z : |Im (ū z) - c| ≤ W}`, `|u| = 1`. -/
theorem isSamplingMeasure_restrict_compl_strip {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : IsSamplingMeasure φ p μ) {u : ℂ} (hu : ‖u‖ = 1) (c W : ℝ) :
    IsSamplingMeasure φ p (μ.restrict (strip u c W)ᶜ) := by
  obtain ⟨Γ, ⟨σ, hσ, hsep⟩, hdens, hconc⟩ := exists_concentration_of_isSamplingMeasure hφ hp hμ
  obtain ⟨C, hC⟩ := (isCarlesonMeasure_iff hφ hp μ).1 hμ.isCarlesonMeasure
  have hV : (0 : ℝ) ≤ |W| + 1 := by positivity
  refine isSamplingMeasure_of_concentration hφ hp (C := C)
    (fun z ↦ (Measure.restrict_apply_le _ _).trans (hC z)) (Γ := Γ \ strip u c (|W| + 1))
    ⟨σ, hσ, fun a ha b hb hab ↦ hsep a ha.1 b hb.1 hab⟩ ?_ ?_
  · exact criticalDensity_lt_lowerDensity_diff hdens (fun z R hR ↦ hφ.measure_ball_ne_zero z hR)
      (fun z R ↦ hφ.measure_ball_ne_top z R)
      (fun ε hε ↦ eventually_encard_inter_strip_le hφ hσ hsep hu c hV hε)
  · intro η hη
    obtain ⟨δ, hδ, h⟩ := hconc (min η 1) (lt_min hη one_pos)
    refine ⟨δ, hδ, fun γ hγ ↦ ?_⟩
    have hsub : ball γ (min η 1) ⊆ (strip u c W)ᶜ :=
      (ball_subset_ball (min_le_right _ _)).trans (ball_subset_compl_strip hu hγ.2)
    calc ENNReal.ofReal δ ≤ μ (ball γ (min η 1)) := h γ hγ.1
      _ = μ.restrict (strip u c W)ᶜ (ball γ (min η 1)) := by
        rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.2 hsub]
      _ ≤ μ.restrict (strip u c W)ᶜ (ball γ η) := measure_mono (ball_subset_ball (min_le_left _ _))

end SM
