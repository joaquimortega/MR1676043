# Referee report rv1: definitions and main statements

Paper: J. Ortega-Cerdà, *Sampling measures*, Publ. Mat. 42 (1998), 559–566 (MR1676043).

Read: the printed PDF (all 8 pages, through a `pdftotext` dump; p. N of the PDF = journal p. 558 + N).
I also checked the page images of pp. 559, 561, 562 and 563 against the formal text. They confirm `K > 0`
and `K⁻¹‖f‖^p ≤ ∫F dμ ≤ K‖f‖^p`; `m < Δφ < M`; the strict `>` in Theorem A and in (1); `Γ' ⊂ Γ`;
`μ(s) ≥ δ`; and the Lemma with `D(z,1)` and "provided `f(z) ≠ 0`". Also read: `SamplingMeasures/Defs.lean`,
`comparator/statements.lean` (16 theorems), `blueprint/README.md` §§1–2, `NOTEBOOK.md` (N-01..N-20),
`README.md` (draft), `formalization.yaml` (draft, `fidelity`), `BeurlingDensity/Defs.lean`,
`BeurlingDensity/Sufficiency.lean` (`BD.theorem1`), the declaration list of
`SamplingMeasures/Counterexample.lean` and `SamplingMeasures/Bridge.lean`. I also checked that the `SM`
block of `Defs.lean` occurs verbatim in `SMChallenge.lean`, and the end of `comparator/last_run.log`
("Your solution is okay!").

Method: I did not re-check proofs. I checked what each definition and statement says, under Lean's
conventions, against the printed text and the documented corrections (N-01, N-02, N-15). Claims about
junk values and non-vacuity were tested with `example`s compiled by `lake env lean` against the built
library (`import SamplingMeasures`). All of them compile with no errors. The ones the findings rely on
are reproduced in §5.

## 0. Verdict

**Blockers: none.** Every definition is faithful to the paper and none is vacuous; every
statement is true to the paper or to the documented correction. No statement is trivialized by `ℝ≥0∞`
division, `fderiv`, `liminf` or empty-square junk values. The junk regions exist (§5), but every
statement excludes them.

**Majors: 1.** F1: "every grid" in the corrected grid form means *every translate of the
axis-parallel grid*. The README, NOTEBOOK N-02, `formalization.yaml` and the docstring of
`sampling_measure_iff_grid` do not say so. This changes no mathematics, but a modelling note is missing.

**Minors: 9** (F2–F10): wording, docstrings, README placeholders, and modelling notes that should be
made explicit.

## 1. The normalization of `Δ` and of the critical density

* Mathlib's `Δ` on `ℂ` is `∂²/∂x² + ∂²/∂y²`. This is
  `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane` (§5, ex. 2): the real inner product
  on `ℂ` makes `{1, i}` orthonormal. Consistently, `isBoundedLapWeight_normSq` proves
  `∫ ‖z‖² Δχ = 4 ∫ χ dm`, that is `Δ|z|² = 4`.
* Seip / Seip–Wallstén: for `F²_α = {f entire : ∫ |f|² e^{-α|z|²} dm < ∞}`, a separated set is
  sampling iff its lower uniform density, in points per unit area, is `> α/π`. Check: for `α = π`
  the critical lattice is `ℤ + iℤ`, of density 1. The dilation `z = s w` with `s² = π/α` maps `F²_α`
  onto `F²_π` and `Γ` onto `Γ/s`, whose density is `(π/α) D(Γ)`, so the threshold is `α/π`.
* Take `φ = |z|²` and `p = 2`. Then `|f|^p e^{-pφ} = |f|² e^{-2|z|²}`, so `α = 2` and the critical
  density is `2/π` points per unit area. Since `∫_D Δφ = 4|D|`, the paper's quotient
  `#(Γ ∩ D)/∫_D Δφ` has threshold `(2/π)/4 = 1/(2π)`, which is `SM.criticalDensity`. This reading of
  "weight `e^{-|z|²}`" is `|f| e^{-|z|²} ∈ L²`. The other reading, `|f|² e^{-|z|²} ∈ L²`, is
  `φ = |z|²/2`, with `α = 1`, `1/π` points per unit area and `Δφ = 2`. It gives the same quotient
  threshold `1/(2π)`, as it must: the quotient does not depend on the scaling. For general `p` the
  threshold does not depend on `p` ([OS98]).
* Bridge to [OS98]: `IsBoundedLapWeight.toBD` maps `ν` to `4⁻¹ • ν`, and `BD.paperLap = Δ/4`. So
  `BD.lowerDensity = 4 · SM.lowerDensity`, and `4 · 1/(2π) = 2/π = BD.criticalDensity`.
  `isSamplingSeq_iff_bd` connects the two notions of sampling (both `#check`ed). The printed
  `1/(2π)` is correct for the standard Laplacian, and N-06 is right.

## 2. Definitions (`SamplingMeasures/Defs.lean`)

| # | Definition | Verdict | Notes |
|---|---|---|---|
| 1 | `IsSubharmonicWeight` | OK | The test functions are C^∞, not analytic: `(⊤ : ℕ∞)` elaborates to `ContDiff ℝ ↑⊤`, and a `ContDiffBump` qualifies (ex. 1). The Bochner integrals have no junk zeros: `φ Δχ` is continuous with compact support, and `χ` is continuous with compact support for a locally finite `ν`. `ν` is determined by `φ`, since a Radon measure is fixed by its values on test functions, so the pair `(φ, ν)` adds no freedom. |
| 2 | `IsBoundedLapWeight` | OK | `0 < m ≤ M` and `m·dm ≤ ν ≤ M·dm` on measurable sets. The non-strict bounds give the same class of weights as the paper's `m < Δφ < M` once the constants are adjusted (N-05). Satisfiable: `isBoundedLapWeight_normSq`. |
| 3 | `weightedIntegral` | OK | `∫⁻ ofReal(‖f‖^p e^{-pφ}) dμ`. The integrand is `≥ 0` for `p ≥ 1`, and `rpow` at `0` gives `0`. The lower integral equals the integral, because the integrand is continuous for `f` entire. |
| 4 | `MemFock` | OK | Non-vacuous for every admissible weight. If it contained only `f` with `‖f‖ = 0`, the zero measure would be sampling. Ex. 4 proves `¬ IsSamplingMeasure φ p 0` for every `hφ`. |
| 5 | `IsCarlesonMeasure` | OK | `∃ K : ℝ≥0` (p. 559–560). |
| 6 | `IsReverseCarlesonMeasure` | OK | `K = 0` is allowed but forces `‖f‖ = 0` for every `f`, which is impossible (ex. 4). |
| 7 | `IsSamplingMeasure` | OK | `∃ K > 0` with `K⁻¹‖f‖^p ≤ ∫F dμ ≤ K‖f‖^p`, exactly p. 559. `K⁻¹ < ∞`. Not trivial either way: `volume` is sampling (ex. 3) and `0` is not (ex. 4). |
| 8 | `countMeasure` | OK | `Measure.sum` of Diracs. `weightedIntegral_countMeasure` gives `∑' γ : Γ, F(γ)`. Uncountable `Γ` is harmless: Theorem A rules it out. |
| 9 | `IsSamplingSeq` | OK | The paper's definition, p. 561. `isSamplingSeq_iff_bd` connects it to [OS98]. |
| 10 | `IsSeparated` | OK | |
| 11 | `IsFiniteUnionSeparated` | OK | `n = 0` gives `Γ = ∅`, which is harmless. |
| 12 | `lowerDensity` | OK | `ν(ball z r) ∈ (0,∞)` for `r > 0` under `hφ`, so there is no `x/0` or `x/⊤`, and `liminf` over `atTop` only sees `r > 0`. It is `⊤` when `Γ` is not locally finite (ex. 11, `Γ = univ`), but every use pairs it with `IsSeparated` (lines 15, 110–111, 119, 130 of `statements.lean`). `lowerDensity ν ∅ = 0` (ex. 10). Some separated `Γ` has density `> 1/(2π)` (ex. 5). |
| 13 | `criticalDensity` | OK | `1/(2π)`; see §1. |
| 14 | `gridSquare` | OK | Half-open (N-13). Empty for `r ≤ 0`; every statement requires `0 < r`. |
| 15 | `bigSquare` | OK | The `N × N` block at vertex `(j,k)`; empty for `N = 0`. |
| 16 | `heavyCount` | OK | `n(S)`, counting `μ(s) ≥ δ` as on pp. 561 and 564. `0` for `N = 0`. |
| 17 | `DensityCondition` | OK (wording: F5) | The infimum is over the blocks at *every* vertex (N-13). It is junk-true in two cases. (a) `r ≤ 0 ∧ δ ≤ 0 ∧ N > 0`: the squares are empty and every one counts as heavy, so each quotient is `N²/0 = ⊤`. I compiled `r = 0, δ = 0, N = 1` (ex. 7); the other values follow by the same computation. If `r ≤ 0` but `δ > 0`, the count is `0`, the quotient is `0/0 = 0` and the condition is false. (b) `ν(S) = 0` with a positive count for a non-empty `S`, which `m > 0` excludes. It is false for `N = 0`, since `0/0 = 0` (ex. 8), so `∃ N` forces `N > 0`. All four statements that use it require `0 < r`, `0 < δ`, and either have `hφ` or fix `ν = 4·dm`. `ν(S) = ⊤` is impossible under `hφ`. |
| 18 | `IsRelativelyDense` | OK | `inf_z |E ∩ D(z,R)| > 0` (p. 562), with outer measure for non-measurable `E`. `univ` is relatively dense and `∅` is not (ex. 13). |
| 19 | `strip` | OK | For `‖u‖ = 1`, `Im(ū z)` is the signed distance to the line `ℝu`. For `u = 1` the strip is `{|Im z − c| ≤ W}` (ex. 14). Empty for `W < 0`, which is harmless. |

## 3. Main statements (`comparator/statements.lean`)

| # | Statement | Verdict | Notes |
|---|---|---|---|
| 1 | `theoremA` | OK | Matches Theorem A, p. 561, word for word: finite union of separated sets, plus a separated `Γ' ⊆ Γ` with `D⁻ > 1/(2π)`, for `1 ≤ p < ∞`. It is the SM transcription of `BD.theorem1`, with `ν/4` and `2/π` (§1). Sequences are sets, so multiplicities are lost; this is documented. |
| 2 | `lemma_pointwise` | OK | Local form, constant `K(M,p)` quantified before the weight, `f` only entire. Stronger than p. 563, as N-03 says. The right-hand side `∫_{D(z,1)} F dm` is finite for every entire `f`, since `F` is continuous on a bounded disc. So the right-hand side of this bound, and of the two below, is a finite number for every entire `f`, and none of the three is vacuous. |
| 3 | `lemma_lipschitz` | OK | The estimate printed on p. 564, for `|z−w| ≤ 1/2` with `|z−w|` in place of `r` (N-04). |
| 4 | `lemma_grad` | OK (F3) | Not trivialized by `fderiv = 0`. Since `Δφ ∈ L^∞`, `φ` is `C^{1,α}`, so `F` is differentiable wherever `f(z) ≠ 0`, and everywhere if `p > 1`. The junk value occurs only at zeros of `f` when `p = 1`, which the paper excludes. A concrete instance is differentiable (ex. 15). Adds nothing beyond `lemma_lipschitz`. |
| 5 | `weightedIntegral_le_of_ball_le` | OK | `K(M,p) · C`, so the Carleson constant tends to `0` with `C` (p. 563). `C = ⊤` is harmless, and `C = 0` forces `μ = 0`. |
| 6 | `isCarlesonMeasure_iff` | OK | p. 563. |
| 7 | `densityCondition_of_isSamplingMeasure` | OK (F1) | `∃ r₀ > 0, ∀ r ∈ (0, r₀], ∃ δ > 0, ∀ z₀, ∃ N > 0, (1)`. `δ` is uniform in `z₀` and `N` depends on `z₀` (N-19, N-20). This implies the printed "only if" (`∃ r, grid, N, δ`) and is the paper's argument on pp. 564–565. |
| 8 | `isBoundedLapWeight_normSq` | OK | `Δ|z|² = 4` (§1). `m = M = 4` is allowed; with strict bounds take `3 < 4 < 5`. |
| 9 | `printed_theorem_false` | OK (F4) | `DensityCondition (4•dm) μ 1 0 1 1` is equivalent to "every unit square of the grid with a vertex at `0` has `μ(s) ≥ 1`" (ex. 6). That is the printed (1) with `r = N = δ = 1` and `∫_S Δφ = 4`, and `4•dm` is `Δ|z|²` by #8. Together with #8 it refutes the printed "if" direction in its literal quantifier form (ex. 12). |
| 10 | `isSamplingMeasure_of_forall_densityCondition` | OK (F1) | The weakest hypothesis: `N` and `δ` may depend on the translate `z₀`. |
| 11 | `sampling_measure_iff_grid` | OK, **F1** | This is "the printed Theorem with 'every grid' in place of 'a grid'" under the reading `∃ r > 0, ∀ grid, ∃ N > 0, δ > 0`, where "grid" means a *translate of the axis-parallel grid*. See F1 and F10. |
| 12 | `isSamplingMeasure_of_concentration` | OK | N-02, sequence form, "if". |
| 13 | `exists_concentration_of_isSamplingMeasure` | OK | N-02, sequence form, "only if". Gives ex. 5. |
| 14 | `sampling_measure_iff` | OK | N-02. The condition `inf_{γ ∈ Γ} μ(D(γ,η)) > 0` for every `η` is correctly `∀ η > 0, ∃ δ > 0, ∀ γ ∈ Γ`. On the counterexample it forces `Γ ⊆ supp μ` (the atoms), which is consistent with N-01. |
| 15 | `corollary_JPR` | OK (F8) | p. 562. For non-measurable `E` both sides are those of the measurable hull `toMeasurable volume E` (ex. 9), so dropping measurability is harmless and adds no content. |
| 16 | `isSamplingMeasure_restrict_compl_strip` | OK | p. 562, "erasing its mass on an arbitrary big strip": every finite width, direction and offset. `‖u‖ = 1` is needed: for `u = 0` and `|c| ≤ W` the strip is `ℂ`. |

## 4. Findings

**F1 (major; documentation only).** In the corrected grid form, "every grid" means "every translate
of the axis-parallel grid of side `r`". `∀ z₀ : ℂ` moves only the vertex: `gridSquare` is always
`z₀ + r([j,j+1) × [k,k+1))`. The blueprint (§1 N-02, "(every translate)") and the docstring of
`isSamplingMeasure_of_forall_densityCondition` say so. The README ("every grid of side `r`"),
NOTEBOOK N-02, `formalization.yaml` and the docstring of `sampling_measure_iff_grid` ("for every grid of
squares of side `r`") do not. The paper's "a grid made out of squares of side-length r" does not fix an
orientation, so a reader will take "every grid" to include rotated grids. Effect: the formal "if" is
*stronger* than the rotated reading, since it needs fewer grids. The formal "only if" is *narrower*,
since it says nothing about rotated grids. The rotated version follows from rotation covariance:
`f ↦ f(e^{-iθ}·)` is an isometry from `𝓕^p_φ` onto `𝓕^p_{φ(e^{-iθ}·)}`, and the weight class is
invariant. That argument is not formalized. Fix: in the four places, say "for every translate of the
axis-parallel grid of side `r` (rotated grids give an equivalent condition by rotation covariance; not
formalized)".

**F2 (minor).** The README modelling list omits items that only `formalization.yaml` (`fidelity`) has:
blocks at every vertex (N-13), open discs, and the sampling inequalities stated for `p`-th powers. It
also omits items that appear in neither: F1; F10; the `fderiv` convention of `lemma_grad` (F3);
non-measurable `E` read through its measurable hull (F8); the Lemma's constants being uniform over all
weights with the same `M`, with `f` only entire (stronger than the paper); and the loss of multiplicities
when sequences are sets. Fix: copy the `fidelity` list into the README and add these items.
Why minor, although the rubric makes a missing modelling note major: each of these items is
documented somewhere a reader of the formalization will look, whether `formalization.yaml`, the
NOTEBOOK, the blueprint or a docstring. Only the README's short list leaves them out. The caller may
re-grade. F1 is different: the README, N-02, the yaml and the main docstring all say "every grid"
without qualification, which misleads. So I grade F1 major.
Are the listed choices reasonable? Yes, all of them. They are the following:
- the standard `Δ` with `1/(2π)` (§1);
- the weight as a pair `(φ, ν)` with a distributional identity (`ν` is determined by `φ`);
- `ℝ≥0∞`-valued lower integrals against an arbitrary Borel `μ`;
- sets for sequences;
- half-open squares;
- blocks at every vertex (equivalent to coarse blocks after changing `N`; identical for `N = 1`, so
  harmless for the counterexample);
- open discs (open and closed give equivalent conditions everywhere they are used).

None of them makes a statement weaker than the paper's, except the loss of multiplicities in
Theorem A, which concerns sequences with repeated points only.

**F3 (minor).** The docstring of `lemma_grad` ("which makes `F` differentiable at `z` when `φ` is"),
NOTEBOOK N-03 ("the gradient makes sense where `φ` is differentiable") and blueprint §5 ("needs `φ`
differentiable") suggest that `φ` might fail to be differentiable. Under `m ≤ Δφ ≤ M`, `φ` is `C^{1,α}`
for every `α < 1`. So `fderiv` takes its junk value only at zeros of `f` when `p = 1`, and the statement
has the paper's content everywhere else. Fix: say this in the docstring and in N-03. It is the
argument that `lemma_grad` is not vacuous.

**F4 (minor).** `printed_theorem_false` refutes the printed Theorem only together with
`isBoundedLapWeight_normSq`, which identifies `4•dm` as `Δ|z|²`. The docstring should say so. I suggest
adding the packaged negation, ex. 12, as a main statement (e.g. `not_printed_theorem`), so the
refutation has the printed Theorem's quantifier shape. N-01's claims that (1) also holds "for every
`N`, and for the grids of side `1/L`" are prose only. I compiled every `N` at `r = 1` (ex. 6′); side
`1/L` remains prose. `densityCondition_cexMeasure` in `Counterexample.lean` also has only `N = 1`, and
there is no side-`1/L` version. Fix: say so in N-01, or add ex. 6′.

**F5 (minor).** The docstring of `DensityCondition` says "It is necessary for `μ` to be a sampling
measure". For given `r, z₀, N, δ` this is false: it holds for *some* parameters, in fact for every
small `r`, every `z₀` and suitable `N, δ`. The docstring also does not mention the junk region. Fix:
"Meaningful for `0 < r`, `0 < δ`, `0 < N`. For `r ≤ 0` and `δ ≤ 0` it holds trivially (`N²/0 = ∞`), and
for `N = 0` it fails (`0/0 = 0`). For a sampling measure it holds for every grid of small side and
suitable `N, δ` (`densityCondition_of_isSamplingMeasure`)."

**F6 (minor).** The docstring of `lowerDensity` could note that it is `⊤` for a `Γ` that is not
locally finite (ex. 11), so `criticalDensity < lowerDensity ν Γ` is meaningful only with
`IsSeparated Γ`. All four uses have it.

**F7 (minor; README draft).** "The NN main theorems" should be 16. `QUALITY_PASS_PLACEHOLDER` is
still present. The `reviews/` row says "The independent referee report", in the singular; there are
now rv0, rv1 and rv2. `formalization.yaml` has `LINES_PLACEHOLDER`, `MAIN_RESULTS_PLACEHOLDER` and
`WALLTIME_PLACEHOLDER`.

**F8 (minor).** `corollary_JPR` "holds for every set `E`" is accurate, but `volume.restrict E =
volume.restrict (toMeasurable volume E)` and `|E ∩ D(z,R)| = |toMeasurable E ∩ D(z,R)|` (ex. 9). The
statement for `E` is literally the statement for its measurable hull. Fix: one sentence in N-15 and in
the docstring.

**F9 (minor).** The docstring of `sampling_measure_iff_grid` should state the quantifier order
explicitly: `N` and `δ` may depend on the translate, and by #7 `δ` can be taken uniform. It is clear
from the formula. But the README presents it as "the printed Theorem with 'a grid' replaced by 'every
grid'", and the blueprint (N-02) as "the printed Theorem with one word changed". Under the replacement
the scope of "an integer `N`" and "a positive `δ`" is ambiguous; see F10.

**F10 (minor).** The alternative reading of "every grid", `∃ r, N, δ` uniform over all translates, is
not decided. Its "if" follows from #10, but its "only if" would need `N` uniform in `z₀`. #7 gives `N`
depending on `z₀`, through the radius in Theorem A for the heavy centres of each translate. Fix: one
sentence in N-02 saying that uniformity of `N` is not claimed.

## 5. Compiled examples (all compile against the built library)

```lean
import SamplingMeasures
open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate
namespace SM

-- ex. 1: test functions are C^∞ (not ω); bump functions qualify
example : ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ χ 0 = 1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨b, b.contDiff, b.hasCompactSupport, b.one_of_mem_closedBall (by simpa using b.rIn_pos.le)⟩

-- ex. 2: Mathlib's Δ on ℂ is ∂xx + ∂yy
example (f : ℂ → ℝ) : Δ f = fun x ↦
    iteratedFDeriv ℝ 2 f x ![1, 1] + iteratedFDeriv ℝ 2 f x ![Complex.I, Complex.I] :=
  InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane f

-- ex. 3: volume is sampling
example (φ : ℂ → ℝ) (p : ℝ) : IsSamplingMeasure φ p volume := ⟨1, one_pos, fun f _ ↦ by simp⟩

-- ex. 4: the zero measure is never sampling (so MemFock has nonzero elements)
example {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ} (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ}
    (hp : 1 ≤ p) : ¬ IsSamplingMeasure φ p 0 := by
  intro h
  obtain ⟨-, Γ, -, hd, hc⟩ := (sampling_measure_iff hφ hp 0).1 h
  obtain ⟨δ, hδ, hγ⟩ := hc 1 one_pos
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨γ, hγΓ⟩
  · simp [lowerDensity] at hd
  · have := hγ γ hγΓ
    simp only [FunLike.coe_zero, Pi.zero_apply, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    linarith

-- ex. 5: some separated set has density > 1/(2π)
example : ∃ Γ : Set ℂ, IsSeparated Γ ∧ criticalDensity < lowerDensity ((4 : ℝ≥0∞) • volume) Γ := by
  obtain ⟨Γ, h1, h2, -⟩ := exists_concentration_of_isSamplingMeasure isBoundedLapWeight_normSq
    (p := 2) (by norm_num) (μ := volume) ⟨1, one_pos, fun f _ ↦ by simp⟩
  exact ⟨Γ, h1, h2⟩

-- ex. 6: the condition in printed_theorem_false is "every unit square has mass ≥ 1"
example (μ : Measure ℂ) :
    DensityCondition ((4 : ℝ≥0∞) • volume) μ 1 0 1 1 ↔ ∀ j k : ℤ, 1 ≤ μ (gridSquare 1 0 j k) := by
  have hb : ∀ j k : ℤ, bigSquare 1 0 1 j k = gridSquare 1 0 j k := by
    intro j k; simp [bigSquare]
  have hν : ∀ j k : ℤ, ((4 : ℝ≥0∞) • volume) (gridSquare (1 : ℝ) 0 j k) = 4 := by
    intro j k; rw [smul_apply, volume_gridSquare zero_le_one]; simp
  have hcrit : criticalDensity < 1 / 4 := by
    have h4 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [criticalDensity, h4, ENNReal.ofReal_lt_ofReal_iff (by norm_num),
      one_div_lt_one_div (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three]
  have hc : ∀ j k : ℤ, heavyCount μ 1 0 1 1 j k = if 1 ≤ μ (gridSquare 1 0 j k) then 1 else 0 := by
    intro j k
    rw [heavyCount, Finset.range_one, Finset.singleton_product_singleton, Finset.filter_singleton]
    by_cases h : 1 ≤ μ (gridSquare 1 0 j k)
    · simp [h]
    · simp [h]
  simp only [DensityCondition, hb, hν, hc]
  constructor
  · intro h j k
    by_contra hjk
    have := (iInf_le_of_le j (iInf_le _ k)).trans_lt' h
    simp [hjk] at this
  · intro h
    refine hcrit.trans_le (le_iInf fun j ↦ le_iInf fun k ↦ ?_)
    simp [h j k]

-- ex. 6′: the counterexample satisfies (1) at r = δ = 1, vertex 0, for every N ≥ 1
example (N : ℕ) (hN : 0 < N) : DensityCondition ((4 : ℝ≥0∞) • volume) cexMeasure 1 0 N 1 := by
  have hcount : ∀ j k : ℤ, heavyCount cexMeasure 1 0 1 N j k = N * N := by
    intro j k
    rw [heavyCount, Finset.filter_true_of_mem, Finset.card_product, Finset.card_range]
    intro ab _
    simpa using one_le_cexMeasure_gridSquare (j + ab.1) (k + ab.2)
  have hν : ∀ j k : ℤ, ((4 : ℝ≥0∞) • volume) (bigSquare (1 : ℝ) 0 N j k) = 4 * (N * N) := by
    intro j k
    rw [smul_apply, volume_bigSquare zero_le_one, mul_one, smul_eq_mul, sq,
      ENNReal.ofReal_mul (by positivity)]
    simp
  have hcrit : criticalDensity < 1 / 4 := by
    have h4 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [criticalDensity, h4, ENNReal.ofReal_lt_ofReal_iff (by norm_num),
      one_div_lt_one_div (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three]
  have hNN : ((N : ℝ≥0∞) * N) ≠ 0 := by positivity
  have hNN' : ((N : ℝ≥0∞) * N) ≠ ⊤ := by simp [ENNReal.mul_eq_top]
  refine hcrit.trans_le (le_iInf fun j ↦ le_iInf fun k ↦ ?_)
  rw [hcount, hν, Nat.cast_mul]
  refine le_of_eq ?_
  calc (1 : ℝ≥0∞) / 4 = 1 * ((N : ℝ≥0∞) * N) / (4 * ((N : ℝ≥0∞) * N)) :=
        (ENNReal.mul_div_mul_right _ _ hNN hNN').symm
    _ = _ := by rw [one_mul]

-- ex. 7: junk-true region of DensityCondition (r = 0, δ = 0)
example (ν μ : Measure ℂ) (z₀ : ℂ) : DensityCondition ν μ 0 z₀ 1 0 := by
  have hsq : ∀ j k : ℤ, gridSquare 0 z₀ j k = ∅ := by
    intro j k; ext z; simp [gridSquare]
  have hb : ∀ j k : ℤ, bigSquare 0 z₀ 1 j k = ∅ := by
    intro j k; simp [bigSquare, hsq]
  have hc : ∀ j k : ℤ, heavyCount μ 0 z₀ 0 1 j k = 1 := by
    intro j k; simp [heavyCount, hsq]
  simp only [DensityCondition, hb, hc, measure_empty, Nat.cast_one, ENNReal.div_zero one_ne_zero,
    iInf_const]
  exact ENNReal.ofReal_lt_top

-- ex. 8: N = 0 makes DensityCondition false
example (ν μ : Measure ℂ) (r : ℝ) (z₀ : ℂ) (δ : ℝ) : ¬ DensityCondition ν μ r z₀ 0 δ := by
  simp [DensityCondition, heavyCount, bigSquare]

-- ex. 9: non-measurable E is read through its measurable hull, on both sides of corollary_JPR
example (E : Set ℂ) : volume.restrict E = volume.restrict (toMeasurable volume E) :=
  (Measure.restrict_toMeasurable_of_sfinite E).symm
example (E : Set ℂ) (z : ℂ) (R : ℝ) :
    volume (E ∩ ball z R) = volume (toMeasurable volume E ∩ ball z R) := by
  rw [inter_comm, ← Measure.restrict_apply measurableSet_ball, inter_comm,
    ← Measure.restrict_apply measurableSet_ball, Measure.restrict_toMeasurable_of_sfinite]

-- ex. 10: the empty set has density 0
example (ν : Measure ℂ) : lowerDensity ν ∅ = 0 := by simp [lowerDensity]

-- ex. 11: without separation the density is junk-⊤
example : lowerDensity ((4 : ℝ≥0∞) • volume) (univ : Set ℂ) = ⊤ := by
  have h : ∀ r : ℝ, 0 < r → ∀ z : ℂ,
      ((univ ∩ ball z r).encard : ℝ≥0∞) / ((4 : ℝ≥0∞) • volume) (ball z r) = ⊤ := by
    intro r hr z
    have hinf : (ball z r).Infinite := infinite_of_mem_nhds z (ball_mem_nhds z hr)
    rw [univ_inter, hinf.encard_eq]
    refine ENNReal.top_div_of_ne_top ?_
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne
  have hev : (fun r : ℝ ↦ ⨅ z : ℂ, ((univ ∩ ball z r).encard : ℝ≥0∞) /
      ((4 : ℝ≥0∞) • volume) (ball z r)) =ᶠ[atTop] fun _ ↦ ⊤ := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact (iInf_congr (h r hr)).trans iInf_const
  rw [lowerDensity, liminf_congr hev, liminf_const]

-- ex. 12: the printed "if" direction, in its literal quantifier form, is refuted
example : ¬ (∀ (φ : ℂ → ℝ) (ν : Measure ℂ) (m M : ℝ), IsBoundedLapWeight φ ν m M →
    ∀ p : ℝ, 1 ≤ p → ∀ μ : Measure ℂ,
      ((∃ C : ℝ≥0, ∀ z : ℂ, μ (ball z 1) ≤ C) ∧
        ∃ r : ℝ, 0 < r ∧ ∃ (z₀ : ℂ) (N : ℕ) (δ : ℝ), 0 < N ∧ 0 < δ ∧
          DensityCondition ν μ r z₀ N δ) →
      IsSamplingMeasure φ p μ) := by
  intro h
  obtain ⟨μ, hC, hD, hns⟩ := printed_theorem_false
  exact hns 2 (by norm_num) (h _ _ _ _ isBoundedLapWeight_normSq 2 (by norm_num) μ
    ⟨hC, 1, one_pos, 0, 1, 1, one_pos, one_pos, hD⟩)

-- ex. 13: IsRelativelyDense is non-trivial; via corollary_JPR the zero measure is not reverse Carleson
example : IsRelativelyDense (univ : Set ℂ) :=
  ⟨1, 1, one_pos, one_pos, fun z ↦ by
    rw [univ_inter, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul]
    exact_mod_cast (show (1 : ℝ≥0) ≤ NNReal.pi from by
      rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_real_pi]; linarith [Real.pi_gt_three])⟩
example {φ : ℂ → ℝ} {ν : Measure ℂ} {m M : ℝ} (hφ : IsBoundedLapWeight φ ν m M) {p : ℝ}
    (hp : 1 ≤ p) : ¬ IsReverseCarlesonMeasure φ p (volume.restrict (∅ : Set ℂ)) := by
  rw [corollary_JPR hφ hp]
  rintro ⟨R, η, -, hη, h⟩
  have := h 0
  simp at this; linarith

-- ex. 14: the strip for u = 1
example (c W : ℝ) : strip 1 c W = {z : ℂ | |z.im - c| ≤ W} := by ext z; simp [strip]

-- ex. 15: lemma_grad has content: for φ = ‖·‖², f = 1, F is differentiable
example (p : ℝ) (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ ↦ ‖(1 : ℂ)‖ ^ p * Real.exp (-p * ‖w‖ ^ 2)) z := by
  have : Differentiable ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) :=
    (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero
  exact (((this z).const_mul (-p)).exp).const_mul _

end SM
```

`#check`ed as well: `weightedIntegral_countMeasure`, `isSamplingSeq_iff_bd`, `IsBoundedLapWeight.toBD`
(`BD.IsBoundedLapWeight φ (4⁻¹ • ν) (m / 4) (M / 4)`), `volume_gridSquare`, `volume_bigSquare`, and
`#print SM.IsSubharmonicWeight` (`ContDiff ℝ ↑⊤ χ`).
