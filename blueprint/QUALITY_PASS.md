## Quality pass (Tau Ceti filters)

Final pass (December 2026) on the completed formalization: no `sorry`, and the 16 main theorems
accepted by `lake comparator` (`comparator/last_run.log`; the coordinator reruns it after this
pass). The criteria are those of the pass of the companion project
(`../MR1612330/blueprint/QUALITY_PASS.md`). The starting commit was `3cabeae`.

The mechanical filters all pass on the final tree:

* `grep` finds no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`,
  `have _ := h` or `_h` workaround in `SamplingMeasures/`.
* The axioms of all 16 main results are `propext`, `Classical.choice` and `Quot.sound`
  (`#print axioms`).
* `lake build SamplingMeasures SMChallenge SMSolution` gives 0 errors and 0 warnings, apart from
  the 16 intended `sorry` warnings of `SMChallenge.lean`. The library is linted with the Mathlib
  standard set: `weak.linter.mathlibStandardSet`, `unusedVariables.analyzeTactics` and
  `longFile = 1500`.
* Every file of `SamplingMeasures/` (18 files) has a Mathlib-style copyright header and a module
  docstring. All 18 are in the import closure of `SamplingMeasures.lean`.
* No line is longer than 100 characters. No file is longer than 1500 lines; the longest is
  `Grid.lean`, at 895.
* The Mathlib environment linters (`#lint in SamplingMeasures`) report 0 errors in 320 (321 after the 17th main theorem was added)
  declarations, plus 130 automatically generated ones.
* `scripts/extract_statements.py` followed by `scripts/make_challenge.py` regenerates
  `comparator/statements.lean`, `SMChallenge.lean` and `comparator/config.json` byte for byte.
  `SamplingMeasures/Defs.lean` is unchanged.
* `scripts/check_statements.py 3cabeae` reports no main statement. It lists only the 14 helper
  declarations that were removed or moved and made public; the table below gives the reason for
  each one.

```
Quality pass:
- Q1 Mathlib duplicates: changed — abs_exp_sub_exp_le was BD.abs_exp_sub_exp_le of the vendored
  library (removed, its caller uses the library lemma); the private volume_ball_eq_ofReal
  (Counterexample) and the inline area of a disc in Discs.measure_ball_le_add were
  BOC.volume_ball_complex (removed / replaced; the new IsBoundedLapWeight.ofReal_mul_le_measure_ball
  uses it too); norm_mul_cexp_neg_le is now a 3-line corollary of BD.norm_mul_cexp_neg_le (kept: its
  hypothesis is on |f| e^{-ψ} instead of the norm of the product); the four inline proofs of √2 < 2
  use Mathlib's Real.sqrt_two_lt_three_halves; SM.IsSeparated.countable was a one-line wrapper of
  BOC.IsSeparated.countable (removed; its single caller applies the vendored lemma, SM.IsSeparated
  being definitionally BOC.IsSeparated). Checked by `exact?` (Mathlib, BD and BOC in scope,
  maxHeartbeats 10^6 per lemma) over the 23 general-purpose helpers whose statements use only
  Mathlib notions (volume_rect, volume_re_im_mem, volume_preimage_Ico_prod, sum_range_mul,
  countMeasure_apply, ofReal_le_add_of_abs_sub_le, the absorption lemmas (2 forms),
  ofReal_one_sub_mul_le, coe_mul_ofReal_le_inv_two, abs_exp_sub_exp_le, abs_rpow_sub_rpow_le,
  le_mul_toReal_of_ofReal_le, norm_rpow_mul_exp_eq, rpow_le_coe_rpow_mul_rpow_iff,
  dist_conj_mul_conj_mul, pairwise_disjoint_ball_of_separated, exists_maximal_separated,
  setLIntegral_measure_ball_eq, exists_finset_ball_subset_biUnion, measurability of axisSquare,
  card_Icc_floor_le, lintegral_setLIntegral_ball_le, volume_ball_eq_ofReal): two hits (above), two
  timeouts (norm_rpow_mul_exp_eq, dist_conj_mul_conj_mul; `rw?` and grep: the latter is a one-line
  special case of Mathlib's dist_smul₀, kept private), no other hit; and by grepping the vendored
  libraries for 29 helper names and for keywords (volume, measure_ball, dirac, separated, maximal,
  ...). Kept: SM copies of the *private* BD lemmas abs_rpow_sub_rpow_le, abs_rpow_sub_rpow_le_of_le,
  exists_mollify_seq, exists_maximal_separated (not usable from outside BD);
  pairwise_disjoint_ball_of_separated (BOC.pairwiseDisjoint_ball_of_sep is Set.PairwiseDisjoint for
  radius exactly ε/2, ours is Pairwise on the subtype for any η ≤ σ/2; 4 lines from Mathlib's
  ball_disjoint_ball); exists_maximal_separated (Mathlib's Metric.IsSeparated /
  IsCover.of_maximal_isSeparated use the opposite strictness, ε < edist and covers by closed balls,
  and do not contain the Zorn step).
- Q2 project duplicates: changed — reduced to one public copy with a docstring, in the lowest module
  imported by all users (one exception, noted below): the absorption `x ≤ a + e x, e ≤ 1/2 ⟹ x ≤ 2a`
  (3 copies: Sufficiency, Necessity, GridNecessity; now Bridge.le_two_mul_of_le_add_mul, the K (S +
  c N) callers use `h.trans_eq (by ring)`); `a x ≤ 1/n ⟹ a · ofReal x ≤ n⁻¹` (Necessity's
  coe_mul_ofReal_le_inv_two, an inline copy in Sufficiency and the ℝ≥0∞ halves of GridNecessity's
  coe_mul_ofReal_le_quarter / coe_mul_ofReal_div_le_quarter; now Bridge.coe_mul_ofReal_le_inv for a
  numeral n ≥ 2, the two quarter lemmas keep only their real computations); countMeasure_apply (2:
  Discretization, Counterexample's private countMeasure_apply_eq_encard; moved to Bridge next to
  weightedIntegral_countMeasure); the area of a rectangle (3: Grid.volume_rect,
  Counting.volume_re_im_mem, Counterexample's private volume_preimage_Ico_prod; now
  Grid.volume_re_im_mem with volume_rect a corollary; Counterexample imports Grid and uses
  bigSquare_one and volume_gridSquare instead of its private gridSquare_one_zero_eq); the mass of
  discs and squares for a bounded-Laplacian weight (Strip's private
  IsBoundedLapWeight.ofReal_mul_le_measure_ball / measure_ball_ne_zero / measure_ball_ne_top and 8
  inline copies in Discs, GridNecessity and Corollary; now in Bridge, with the general
  IsBoundedLapWeight.measure_ne_top / measure_ne_zero for measurable sets of finite / positive
  area); card_Icc_floor_le (Strip's private copy and the inner step of Grid.card_gridCover_le; now
  in Grid); measure_gridUnion_inter_closedBall_le (moved from Discretization to Grid, so that
  Profile, which imports only Grid, uses it instead of an inline copy); the finset construction of
  heavyCount_eq_encard, repeated in encard_gridPoints_inter_bigSquare (the latter now follows from
  the former, 37 → 17 lines); IsSamplingMeasure.isCarlesonMeasure / isReverseCarlesonMeasure (moved
  from Necessity to Sufficiency, so that sampling_measure_iff_grid uses it instead of an inline
  copy: proof only; Sufficiency rather than the lower Carleson, to sit next to the converse
  IsCarlesonMeasure.isSamplingMeasure); `0 < M` re-proved inline four times in Discs, and `0 ≤ M`
  once in GridNecessity (now IsBoundedLapWeight.M_pos). Discs now imports Bridge and Grid instead of
  Discretization. Kept: ofReal_one_sub_mul_le (Discs; a different absorption, (1 − η) x ≤ y for real
  η); exists_radius (Sufficiency) and exists_small_param (Necessity), two different private
  single-use choices of a small parameter; lintegral_setLIntegral_ball_le (Carleson) and
  setLIntegral_measure_ball_eq (GridNecessity), two different Tonelli computations; measure_cell_le
  and measure_ball_le_add (Discs), the same pattern on different sets. No duplicated definition or
  instance.
- Q3 hypotheses: checked — the unused-variables linter (with analyzeTactics) and #lint (whose
  unusedArguments linter is among the 15 run) report no unused hypothesis or instance argument,
  before and after the pass; the new shared lemmas have none. No hypothesis was dropped.
- Q4 section variables: checked — the three `variable` lines (Grid: {r} {z₀} {j k}; Discretization:
  {r} {z₀}; GridSufficiency/Blocks: {ν μ} {r} {z₀}) bind only implicit non-instance variables, which
  are included only where mentioned; linter.unusedSectionVars and #lint unusedArguments are silent.
- Q5 proofs: checked — no declaration exceeds 100 lines (docstring included); the longest is
  exists_isSamplingSeq_heavyCentres, at 89 lines (93 before the pass); 11 declarations have 51–100
  lines. As a by-product of Q2, encard_gridPoints_inter_bigSquare, the two quarter lemmas,
  norm_mul_cexp_neg_le and the weight facts in GridNecessity, Discs and Corollary are shorter.
```

### Not applied

* **The `module` requirement of Tau Ceti.** Now 5 of the 18 files are modules:
  - `Defs.lean`, which must be one for the comparator challenge;
  - `Grid.lean`, `Profile.lean`, `GridSufficiency/Blocks.lean` and `GridSufficiency/Counting.lean`,
    converted in this pass with `public import` and `@[expose] public noncomputable section`.

  Those four import only `Defs` and Mathlib, so the vendored libraries were not the reason they
  stayed out. The reason does hold for the other 13: `Bridge`, `LocalEstimates`, `Carleson`,
  `Counterexample`, `Discretization`, `Sufficiency`, `Necessity`, `GridNecessity`,
  `GridSufficiency`, `GridSufficiency/Discs`, `Corollary`, `Strip` and `Main`. Each imports
  `Bridge`, directly or through another file, and `Bridge` imports the vendored
  `BeurlingDensity.Main`. That file is not a module: of the 69 vendored files only
  `BeurlingDensity/Defs.lean` and `BerndtssonOrtegaCerda/Defs.lean` are. A module cannot import
  it; tested in this pass, Lean reports
  ``cannot import non-`module` BeurlingDensity.Main from `module` ``.

  Splitting off the `BeurlingDensity`-free part of `Bridge` into a module would make one more file
  eligible, `GridSufficiency/Discs`. That part is the elementary facts on `weightedIntegral` and
  `countMeasure`, the bounded-Laplacian weight facts and the absorption lemmas. `Discs` would also
  need Mathlib's `Complex.volume_ball` in place of `BOC.volume_ball_complex`. This was not done.
* **Unused API lemmas.** Nineteen non-main declarations are used nowhere in the project:
  - `Grid`: `mem_gridSquare_add_vertex`, `gridSquare_add_lattice`, `gridSquare_div_subset_iff`,
    `gridSquare_eq_union_half`, `measure_gridSquare_eq_add_half`, `gridSquare_half_subset`,
    `measure_closedBall_le_of_gridSquare_le`, `measure_ball_one_le_of_gridSquare_le`,
    `measure_eq_tsum_gridSquare`, `notMem_heavySet`, `heavyCount_le`, `heavyCount_one`;
  - `Bridge`: `weightedIntegral_restrict_mono`, `weightedIntegral_add_measure`,
    `weightedIntegral_smul_measure`, `fockNorm_eq_weightedIntegral_rpow`, `isSeparated_iff_bd`,
    `isFiniteUnionSeparated_iff_bd`;
  - `Carleson`: `weightedIntegral_le_restrict_add_compl`.

  They are reviewed scaffold statements (the API of M01, M03 and M04), not duplicates, and were
  kept.
* **The blueprint documents** (`blueprint/Mxx_*.md`) describe the code as it was implemented.
  They still name the old locations of the declarations moved here, which are listed below.
* No hypothesis of a main theorem was dropped, and no main statement or docstring changed; they
  are copied verbatim into `comparator/statements.lean`. Only the proof of
  `sampling_measure_iff_grid` changed (Q2).
* The vendored libraries `BeurlingDensity/` and `BerndtssonOrtegaCerda/` were outside the pass.

### Declarations removed, moved or made public

`scripts/check_statements.py 3cabeae` reports the 14 `REMOVED` lines marked "yes" below; a
`private` declaration made public counts as removed. The moves marked "no" keep their statement
and are accepted by the script.

| Declaration (before) | Reported | Now |
|---|---|---|
| `Counterexample`: `countMeasure_apply_eq_encard` (private) | yes | `Bridge.countMeasure_apply` |
| `Counterexample`: `volume_preimage_Ico_prod` (private) | yes | `Grid.volume_re_im_mem` (+ `Real.volume_Ico`) |
| `Counterexample`: `volume_ball_eq_ofReal` (private) | yes | `BOC.volume_ball_complex` (vendored) |
| `Counterexample`: `gridSquare_one_zero_eq` (private) | yes | `Grid.bigSquare_one`, `Grid.volume_gridSquare` |
| `LocalEstimates`: `abs_exp_sub_exp_le` | yes | `BD.abs_exp_sub_exp_le` (vendored) |
| `Bridge`: `IsSeparated.countable` | yes | `BOC.IsSeparated.countable` (vendored) |
| `Sufficiency`: `le_two_mul_of_le_mul_add` (private) | yes | `Bridge.le_two_mul_of_le_add_mul` |
| `Necessity`: `le_two_mul_of_le_mul_add'` (private) | yes | `Bridge.le_two_mul_of_le_add_mul` |
| `GridNecessity`: `le_two_mul_of_le_add_mul` (private) | yes | `Bridge.le_two_mul_of_le_add_mul` (public, same statement) |
| `Necessity`: `coe_mul_ofReal_le_inv_two` (private) | yes | `Bridge.coe_mul_ofReal_le_inv` (any numeral `n ≥ 2`) |
| `Strip`: `IsBoundedLapWeight.ofReal_mul_le_measure_ball` (private) | yes | `Bridge`, public, same statement |
| `Strip`: `IsBoundedLapWeight.measure_ball_ne_zero` (private) | yes | `Bridge`, public, same statement |
| `Strip`: `IsBoundedLapWeight.measure_ball_ne_top` (private) | yes | `Bridge`, public, same statement |
| `Strip`: `card_Icc_floor_le` (private) | yes | `Grid`, public, same statement |
| `Discretization`: `countMeasure_apply` | no (moved) | `Bridge` |
| `Discretization`: `measure_gridUnion_inter_closedBall_le` | no (moved) | `Grid` |
| `GridSufficiency/Counting`: `volume_re_im_mem` | no (moved) | `Grid` |
| `Necessity`: `IsSamplingMeasure.isCarlesonMeasure`, `.isReverseCarlesonMeasure` | no (moved) | `Sufficiency` |

New public declarations in `Bridge`: `IsBoundedLapWeight.measure_ne_top` and
`IsBoundedLapWeight.measure_ne_zero`, for measurable sets of finite or positive area.

**After the pass (coordinator).** Docstring corrections asked by the referee of the statements
(`reviews/rv1_statements.md`: `DensityCondition`, `lowerDensity`, `lemma_grad`,
`sampling_measure_iff_grid`, `corollary_JPR`) and a 17th main theorem, `printed_theorem_if_false`
(the negation of the printed implication, a three-line consequence of `printed_theorem_false`),
were added; `lake comparator` was rerun on the final tree: all 17 theorems accepted.
