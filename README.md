# Formalization of Ortega-Cerdà, *Sampling measures* (1998)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, *Sampling measures*, Publ. Mat. **42** (1998), no. 2, 559–566.
> [doi:10.5565/PUBLMAT_42298_16](https://doi.org/10.5565/PUBLMAT_42298_16), MR1676043.

Page references ("p. 563") are to the journal pagination. The formalization found that the
"if" direction of the main Theorem is **false as printed**; it proves a counterexample and two
corrected forms of the Theorem. A corrected version of the paper is in
[`fixed/sampling_measures_fixed.pdf`](fixed/sampling_measures_fixed.pdf).

## What the paper proves

Let `φ` be subharmonic on `ℂ` with `0 < m ≤ Δφ ≤ M`, and let `𝓕^p_φ` (`1 ≤ p < ∞`) be the space
of entire functions `f` with `‖f‖^p = ∫ |f|^p e^{-pφ} dm < ∞`. A positive measure `μ` on `ℂ` is a
*sampling measure* if `∫ |f|^p e^{-pφ} dμ ≃ ‖f‖^p` for all `f ∈ 𝓕^p_φ`. The paper reduces the
description of sampling measures to that of sampling *sequences*, due to Ortega-Cerdà and Seip
(Theorem A, quoted from [OS98]): a sequence is sampling iff it is a finite union of uniformly
separated sequences and contains a uniformly separated subsequence of lower density
`> 1/(2π)` (densities relative to `Δφ`).

**The Theorem (p. 561).** `μ` is a sampling measure iff (i) `μ(D(z,1)) ≤ C` for all `z`, and
(ii) there are `r > 0`, a grid of squares of side `r`, an integer `N` and `δ > 0` such that
`inf_S n(S)/∫_S Δφ > 1/(2π)`, where `S` runs over the squares made of `N²` little squares and
`n(S)` counts the little squares `s ⊂ S` with `μ(s) ≥ δ`. The proof discretizes `μ` on the grid:
remove the light squares, replace `μ` on each heavy square by a point mass at its centre, and
apply Theorem A to the centres.

**Corollary (Janson–Peetre–Rochberg, p. 562).** `‖f‖^p ≲ ∫_E |f|^p e^{-pφ} dm` for all `f` iff
`E` is relatively dense.

## What the formalization found

**The "if" direction of the Theorem is false** (NOTEBOOK N-01). Take `φ = |z|²` and one unit point
mass in each unit square, the masses placed in pairs that straddle the lines `x = 2a + 1` at
distances tending to `0`. Then `μ(D(z,1)) ≤ 9` and (ii) holds with `r = N = δ = 1`, but a uniformly
separated subset of the atoms has lower density `≤ 1/8 < 1/(2π)`, so by Theorem A `μ` is not
sampling. The proof fails on p. 565, in "if `μ₁*` is sampling … `μ₁` is sampling as well": the
constant of the sampling measure `μ₁*` depends on `r`, so the error term `r ∫ F dm` cannot be
absorbed.

**Two corrected forms are proved** (N-02).
- *Grid form* (the printed Theorem with "a grid" replaced by "every grid"): `μ` is sampling iff
  (i) holds and there is `r > 0` such that **every** grid of side `r` (every translate of the
  axis-parallel grid) satisfies (ii) for some `N`, `δ`, which may depend on the translate. Moreover a sampling measure satisfies (ii) for every grid of side `r ≤ r₀`, with `δ`
  independent of the position of the grid (this is the paper's own argument). The new direction
  averages over the translates of the grid.
- *Sequence form*: `μ` is sampling iff (i) holds and there is a uniformly separated `Γ` with
  lower density `> 1/(2π)` such that `inf_{γ ∈ Γ} μ(D(γ, η)) > 0` for every `η > 0`.

The Corollary is a direct consequence of the grid form, as the paper says; it holds for every set
`E` (measurability is not needed). Twenty entries in [`NOTEBOOK.md`](NOTEBOOK.md) record the
errors, gaps and clarifications found, among them: the Lemma of p. 563 is used in a local form
that is not the one stated in [OS98] (N-03), the oscillation estimate on p. 564 does not follow
from the gradient bound as stated (N-04), and the passage from the disc densities of Theorem A to
the square counts of (1) is not written (N-19).

## Status

**Everything is proved, with no `sorry` and no hypotheses standing for external results.**
Theorem A is not assumed: it is derived from the formalization of [OS98]
([joaquimortega/MR1655834](https://github.com/joaquimortega/MR1655834)), vendored unchanged. The
17 main theorems of `comparator/statements.lean` depend only on `propext`, `Classical.choice` and
`Quot.sound`, and are checked by [comparator](https://github.com/leanprover/comparator) against
the self-contained statement file `SMChallenge.lean` (see `comparator/README.md`).

| Paper | Lean (namespace `SM`) |
|---|---|
| Theorem A (p. 561, from [OS98]) | `theoremA` |
| Lemma (p. 563): pointwise, Lipschitz and gradient estimates with local right-hand side | `lemma_pointwise`, `lemma_lipschitz`, `lemma_grad` |
| `μ(D(z,1)) ≤ C` ⟺ Carleson inequality, with constant `≲ C` (p. 563) | `weightedIntegral_le_of_ball_le`, `isCarlesonMeasure_iff` |
| Theorem (p. 561), "only if": (ii) for every grid of small side | `densityCondition_of_isSamplingMeasure` |
| Theorem (p. 561), "if": **false**, counterexample | `printed_theorem_false` (with `isBoundedLapWeight_normSq`); the negation of the printed implication: `printed_theorem_if_false` |
| Corrected Theorem, grid form | `isSamplingMeasure_of_forall_densityCondition`, `sampling_measure_iff_grid` |
| Corrected Theorem, sequence form | `isSamplingMeasure_of_concentration`, `exists_concentration_of_isSamplingMeasure`, `sampling_measure_iff` |
| Corollary (Janson–Peetre–Rochberg, p. 562) | `corollary_JPR` |
| Remark (p. 562): erasing the mass on a strip | `isSamplingMeasure_restrict_compl_strip` |

**Not formalized.** The analogues for the Paley–Wiener space, the weighted Bergman spaces and
several variables (pp. 560, 562: prose claims without statements), and the remark of p. 562 that
(1) persists on finer grids (N-14; true for subdivisions, not used).

**Modelling choices** (details in `formalization.yaml`, `fidelity`).
- `Δ` is the standard Laplacian (so the critical density is `1/(2π)`, as printed); a weight is a
  pair `(φ, ν)`, `φ` continuous, with `Δφ = ν` in the sense of distributions and
  `m · dm ≤ ν ≤ M · dm`, `0 < m`.
- `∫ |f|^p e^{-pφ} dμ` is an `ℝ≥0∞`-valued lower Lebesgue integral against an arbitrary Borel
  measure `μ`; `𝓕^p_φ` is the set of entire `f` for which it is finite with `μ = dm`; `p` is a
  real number `≥ 1`; the sampling and Carleson inequalities are stated for `p`-th powers.
- Sequences are sets; a sampling sequence is a set `Γ` with `∑_{γ ∈ Γ} δ_γ` sampling; densities
  use open discs and are `ℝ≥0∞`-valued.
- The grid of side `r` with a vertex at `z₀` consists of half-open axis-parallel squares; the big
  squares are the `N × N` blocks with a corner at any vertex. "Every grid" in the corrected
  Theorem means every translate.
- The Lemma of p. 563 is stated with local right-hand sides and in Lipschitz form; the Corollary
  for every set `E` (`|E ∩ D(z,R)|` is outer measure).

## Layout

| Path | Content |
|---|---|
| `SamplingMeasures/Defs.lean` | Every definition used in the main statements (imports only Mathlib; copied verbatim into `SMChallenge.lean`). |
| `SamplingMeasures/*.lean` | The modules M01–M10 (see `blueprint/README.md`); `Main.lean` imports every module with a main result. |
| `BeurlingDensity/`, `BerndtssonOrtegaCerda/` | Vendored from [MR1655834](https://github.com/joaquimortega/MR1655834) (see `VENDORED.md`). |
| `blueprint/` | The design (`README.md`, with the statements pinned before the implementation), one document per module with detailed proofs, and the guides given to the agents. |
| `reviews/` | The independent referee reports: the counterexample and the corrected Theorem (rv0), the definitions and main statements (rv1), the corrected paper (rv2). |
| `NOTEBOOK.md` | Errors, gaps, clarifications and simplifications found in the paper. |
| `fixed/sampling_measures_fixed.pdf` | The corrected paper (its TeX source and a version with the changes in red are kept locally). |
| `comparator/`, `SMChallenge.lean`, `SMSolution.lean` | Comparator setup. |
| `formalization.yaml` | Metadata in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format. |
| `scripts/` | Challenge generator, statement extraction and freeze check, worktree and merge helpers. |

## Building and checking

```sh
lake exe cache get                         # prebuilt Mathlib (Lean v4.37.0-rc2 / Mathlib a7bad5a)
lake build                                 # SamplingMeasures and the vendored libraries
python3 scripts/extract_statements.py      # comparator/statements.lean from the project
python3 scripts/make_challenge.py          # SMChallenge.lean and comparator/config.json
lake comparator --config comparator/config.json
```

## Quality pass (Tau Ceti filters)

Final pass on the completed formalization (details: `blueprint/QUALITY_PASS.md`). Mechanical
filters, all passing on the final tree (run again after the port to Lean v4.37.0-rc2):

- no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `have _ := h` / `_h`
  workarounds in `SamplingMeasures/`; axioms of the 17 main results: `propext`,
  `Classical.choice`, `Quot.sound`;
- `lake build SamplingMeasures SMChallenge SMSolution` with the Mathlib standard linter set:
  0 errors, 0 warnings (only the 17 intended `sorry` warnings of `SMChallenge.lean`);
- Mathlib environment linters (`#lint in SamplingMeasures`): 0 errors in 321 declarations;
- every file has a copyright header and a module docstring; no line over 100 characters; no
  declaration over 100 lines; 5,330 lines in 18 files (plus 34,065 vendored).

Q1–Q5: library duplicates replaced by Mathlib or vendored lemmas; project duplicates (absorption
lemmas, rectangle areas, `countMeasure` evaluation, disc masses of bounded-Laplacian weights)
reduced to one public copy; no unused hypotheses or section variables; proofs at most 89 lines.
Not applied: Tau Ceti asks every file to be a `module`; 5 of the 18 are (`Defs`, `Grid`,
`Profile`, `GridSufficiency/Blocks`, `GridSufficiency/Counting`); the other 13 import the vendored
library, which is not a module.

## License

Apache License 2.0 (see `LICENSE`).
