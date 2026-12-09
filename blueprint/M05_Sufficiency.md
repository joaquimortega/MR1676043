# M05 — `Sufficiency.lean`: the corrected Theorem, sequence form, "if"

**Paper pages.** p. 561 (the Theorem and Theorem A), p. 565 (the step that fails, N-01). The
statement proved here is not in the paper: it is the "if" direction of the corrected Theorem in
its sequence form (NOTEBOOK N-02); the argument is the one checked in
`reviews/rv0_counterexample.md`, §2.

**Status.** Fully proved (no `sorry`); `#print axioms SM.isSamplingMeasure_of_concentration`:
`propext`, `Classical.choice`, `Quot.sound`.

**Depends on.**

* M00 `Defs.lean`: `weightedIntegral`, `MemFock`, `IsCarlesonMeasure`,
  `IsReverseCarlesonMeasure`, `IsSamplingMeasure`, `IsSamplingSeq`, `IsSeparated`,
  `IsFiniteUnionSeparated`, `lowerDensity`, `criticalDensity`.
* M01 `Bridge.lean`: `theoremA`, `oscillation_sum`, `weightedIntegral_countMeasure`,
  `IsSeparated.countable`, `continuous_norm_rpow_mul_exp`.
* M03 `Carleson.lean`: `isCarlesonMeasure_iff` (its "if" part is `weightedIntegral_le_of_ball_le`).

**Provides** (namespace `SM`).

* Pinned (README §4): `isSamplingMeasure_of_concentration`.
* `isReverseCarlesonMeasure_of_concentration`: the lower inequality alone, without the hypothesis
  `μ(D(z,1)) ≤ C`.
* `IsCarlesonMeasure.isSamplingMeasure`: Carleson + reverse Carleson ⟹ sampling.
* `pairwise_disjoint_ball_of_separated`, `mul_tsum_le_weightedIntegral`: discs centred at a
  separated sequence.

The other profile-set declarations that README §4 lists under M05 (`lightUnion`, …, file
`Profile.lean`) are not part of this document.

## 1. Statement

```lean
theorem isSamplingMeasure_of_concentration {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ} {C : ℝ≥0}
    (hC : ∀ z : ℂ, μ (ball z 1) ≤ C) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hdens : criticalDensity < lowerDensity ν Γ)
    (hconc : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η)) :
    IsSamplingMeasure φ p μ
```

In words: if (a) `sup_z μ(D(z,1)) < ∞` and (b) there is a uniformly separated `Γ` with
`D⁻_φ(Γ) > 1/(2π)` such that `inf_{γ ∈ Γ} μ(D(γ, η)) > 0` for every `η > 0`, then `μ` is a
sampling measure for `𝓕^p_φ`, `1 ≤ p < ∞`. Every hypothesis is used: `hC` only for the upper
inequality, `hsep`, `hdens`, `hconc` only for the lower one.

## 2. Proof

Notation: `F = |f|^p e^{-pφ}` (in Lean always `‖f z‖ ^ p * Real.exp (-p * φ z)`),
`N = ‖f‖^p = weightedIntegral φ p volume f`, `W = ∫ F dμ = weightedIntegral φ p μ f`.

**Upper inequality.** `isCarlesonMeasure_iff hφ hp μ` turns `hC` into `IsCarlesonMeasure φ p μ`:
`W ≤ K₁ N` for all `f ∈ 𝓕^p_φ`.

**Lower inequality** (`isReverseCarlesonMeasure_of_concentration`). The constants are chosen in
this order; none of them depends on `f`.

1. `K > 0`: the sampling constant of `Γ`. `theoremA hφ hp Γ` (right to left, with `Γ' = Γ`; `Γ` is
   the union of the one-term family `Fin 1 → Set ℂ`, `_ ↦ Γ`) gives `IsSamplingSeq φ p Γ`, i.e.
   with `weightedIntegral_countMeasure`: `K⁻¹ N ≤ ∑_{γ ∈ Γ} F(γ)`, that is `N ≤ K ∑_Γ F(γ)`.
2. `σ > 0`: the separation of `Γ` (`hsep`).
3. `C₀ > 0`: the constant of `oscillation_sum hφ hp hσ hσsep`. Its quantifiers are
   `∃ C₀, ∀ η ∈ [0, 1/2], ∀ q : Γ → ℂ with dist (q γ) γ ≤ η, ∀ f ∈ 𝓕^p_φ`:
   `∑_Γ |F(q γ) − F(γ)| ≤ C₀ η N`. So `C₀` depends neither on `η` nor on `q` nor on `f`, and `q`
   is an arbitrary map, which may be chosen depending on `f`.
4. `η₁ := min(1/2, σ/2, 1/(2(K C₀ + 1)))` (`exists_radius`): `0 < η₁ ≤ 1/2`, `2 η₁ ≤ σ`,
   `K C₀ η₁ ≤ 1/2`.
5. `δ₁ > 0` with `δ₁ ≤ μ(D(γ, η₁))` for all `γ ∈ Γ`: `hconc η₁`.
6. The constant of the lower inequality is `2K/δ₁` (in Lean `2 * K * (Real.toNNReal δ₁)⁻¹`).

Now let `f ∈ 𝓕^p_φ`.

7. `F` is continuous (`continuous_norm_rpow_mul_exp`), the closed disc `D̄(γ, η₁)` is compact and
   nonempty; let `q γ` be a point of it where `F` is minimal (`exists_minimiser`, from
   `IsCompact.exists_isMinOn` and `choose`). Then `dist (q γ) γ ≤ η₁` and `F(q γ) ≤ F` on
   `D(γ, η₁) ⊆ D̄(γ, η₁)`.
8. `∑_Γ F(γ) ≤ ∑_Γ F(q γ) + ∑_Γ |F(q γ) − F(γ)|` (`tsum_le_tsum_perturbed_add`: termwise,
   `a ≤ b + |b − a|` and `ofReal (x + y) ≤ ofReal x + ofReal y`), and the last sum is
   `≤ ofReal (C₀ η₁) N` by step 3. With step 1: `N ≤ K (S + c N)` where `S = ∑_Γ F(q γ)`,
   `c = ofReal (C₀ η₁)`, `K c ≤ 1/2`.
9. Absorption (`le_two_mul_of_le_mul_add`), in additive form to stay in `ℝ≥0∞`: `N ≤ K S + N/2`,
   `N = N/2 + N/2` and `N/2 < ∞` (this is where `N < ∞`, the second component of `MemFock`, is
   used), hence `N/2 ≤ K S` (`ENNReal.le_of_add_le_add_right`) and `N ≤ 2 K S`.
10. The open discs `D(γ, η₁)`, `γ ∈ Γ`, are pairwise disjoint because `2 η₁ ≤ σ`
    (`pairwise_disjoint_ball_of_separated`, `Metric.ball_disjoint_ball`), they are measurable and
    `Γ` is countable (`IsSeparated.countable`), so (`mul_tsum_le_weightedIntegral`)
    `δ₁ S = ∑_Γ δ₁ F(q γ) ≤ ∑_Γ μ(D(γ, η₁)) F(q γ) ≤ ∑_Γ ∫_{D(γ, η₁)} F dμ
    = ∫_{⋃_Γ D(γ, η₁)} F dμ ≤ W` (`setLIntegral_const`, `setLIntegral_mono'`, `lintegral_iUnion`,
    `setLIntegral_le_lintegral`; no measurability of `F` is needed).
11. `N ≤ 2 K S ≤ 2 K δ₁⁻¹ W`.

**Assembly** (`IsCarlesonMeasure.isSamplingMeasure`). From `W ≤ K₁ N` and `N ≤ K₂ W` take
`K' = K₁ + K₂ + 1 > 0`: `K'⁻¹ N ≤ W` is `N ≤ K' W` (`ENNReal.inv_mul_le_iff`), and `W ≤ K' N`.

**Degenerate cases.** None needs a separate treatment: `Γ = ∅` (excluded by `hdens`, but all the
sums are then `0` and the lemmas hold), `C = 0` (the Carleson constant is `0`; `K' ≥ 1` anyway).

## 3. Helper lemmas (all in `Sufficiency.lean`)

| Lean name | Content |
|---|---|
| `IsCarlesonMeasure.isSamplingMeasure` | Carleson + reverse Carleson ⟹ sampling |
| `pairwise_disjoint_ball_of_separated` | `Γ` `σ`-separated, `2η ≤ σ` ⟹ the discs `D(γ, η)` are pairwise disjoint |
| `mul_tsum_le_weightedIntegral` | step 10, for any countable `Γ`, any `δ : ℝ≥0∞`, any `f`, `q` |
| `exists_minimiser` (private) | step 7 |
| `exists_radius` (private) | step 4 |
| `tsum_le_tsum_perturbed_add` (private) | step 8, first inequality |
| `le_two_mul_of_le_mul_add` (private) | step 9 |
| `isReverseCarlesonMeasure_of_concentration` | the lower inequality (steps 1–11) |
| `isSamplingMeasure_of_concentration` | the pinned theorem |

```lean
theorem IsCarlesonMeasure.isSamplingMeasure {φ : ℂ → ℝ} {p : ℝ} {μ : Measure ℂ}
    (h : IsCarlesonMeasure φ p μ) (h' : IsReverseCarlesonMeasure φ p μ) :
    IsSamplingMeasure φ p μ

theorem pairwise_disjoint_ball_of_separated {Γ : Set ℂ} {σ η : ℝ}
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → σ ≤ dist a b) (hη : 2 * η ≤ σ) :
    Pairwise (Disjoint on fun γ : Γ ↦ ball (γ : ℂ) η)

theorem mul_tsum_le_weightedIntegral {Γ : Set ℂ} (hΓ : Γ.Countable) {η : ℝ}
    (hdisj : Pairwise (Disjoint on fun γ : Γ ↦ ball (γ : ℂ) η)) {μ : Measure ℂ} {δ : ℝ≥0∞}
    (hδ : ∀ γ ∈ Γ, δ ≤ μ (ball γ η)) (φ : ℂ → ℝ) (p : ℝ) (f : ℂ → ℂ) {q : Γ → ℂ}
    (hq : ∀ γ : Γ, ∀ z ∈ ball (γ : ℂ) η,
      ‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ)) ≤ ‖f z‖ ^ p * Real.exp (-p * φ z)) :
    δ * ∑' γ : Γ, ENNReal.ofReal (‖f (q γ)‖ ^ p * Real.exp (-p * φ (q γ))) ≤
      weightedIntegral φ p μ f

theorem isReverseCarlesonMeasure_of_concentration {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ} {Γ : Set ℂ}
    (hsep : IsSeparated Γ) (hdens : criticalDensity < lowerDensity ν Γ)
    (hconc : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Γ, ENNReal.ofReal δ ≤ μ (ball γ η)) :
    IsReverseCarlesonMeasure φ p μ
```

## 4. Implementation notes

* **Open discs instead of closed discs** (with respect to the outline of README §4 and rv0 §2,
  step 6). The integral is restricted to the *open* discs `D(γ, η₁)`: `hconc` bounds their mass
  directly and disjointness only needs `2η₁ ≤ σ`. The minimiser `q γ` is still taken on the
  closed disc (compactness); it bounds `F` from below on the open disc.
* **`η₁`** is `min(1/2, σ/2, 1/(2(K C₀ + 1)))` (the `+ 1` avoids dividing by `K C₀`; nothing
  about `K > 0` is needed in `exists_radius`).
* **Constant.** The sampling constant produced is `K₁ + 2K/δ₁ + 1`, where `K₁` is the Carleson
  constant from `isCarlesonMeasure_iff` (`K_{M,p} · C`), instead of `max(K₁, 2K/δ₁)`: the assembly
  lemma `IsCarlesonMeasure.isSamplingMeasure` takes two arbitrary constants `K₁, K₂ : ℝ≥0`
  (possibly `0`), and `K₁ + K₂ + 1` is positive and `≥` both without any case distinction.
* `open … Function` was added to the header of the file (for the notation
  `Pairwise (Disjoint on _)`).
* The git tag `scaffold-reviewed` does not exist in this worktree, so
  `scripts/check_statements.py` cannot run with its default reference; the pinned statement was
  compared textually with README §4 (identical), and `check_statements.py 05dab2f` (the commit
  before this module) reports no change.

## 5. NOTEBOOK candidates

None new. Two remarks that could be added to N-02:

* The lower sampling inequality follows from (b) alone
  (`isReverseCarlesonMeasure_of_concentration`): hypothesis (a) `sup_z μ(D(z,1)) < ∞` is used only
  for the upper (Carleson) inequality.
* The proof uses (b) for the single radius `η₁`, but `η₁` depends on `Γ` (through `K`, `σ` and
  `C₀`), so "for every `η > 0`" cannot be replaced by a radius fixed in advance.

## 6. Requests

* Root file `SamplingMeasures.lean` (not edited by this module): add
  `import SamplingMeasures.Sufficiency` (at present it imports only `Defs`, `Bridge`,
  `LocalEstimates`; `Sufficiency` imports `Carleson`).
