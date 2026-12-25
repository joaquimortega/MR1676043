# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) is a trustworthy judge for Lean proofs; Lean ships it (since v4.36)
as `lake comparator`. For every theorem listed in `config.json` it checks that:
1. it is stated in `SMSolution` exactly as in `SMChallenge`, and every declaration used in the statements (here:
   the definitions of `SamplingMeasures/Defs.lean`) coincides;
2. it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`;
3. it is accepted by the Lean kernel.

## Files

| File | Role |
|---|---|
| `../SMChallenge.lean` | **The self-contained file with the main results.** It imports only `Mathlib`, contains every definition used in the statements (a verbatim copy of `SamplingMeasures/Defs.lean`), and states the 17 main theorems with `sorry`. Generated, do not edit. |
| `statements.lean` | The main statements: docstring, name, binders and statement copied verbatim from the project by `../scripts/extract_statements.py`, proof `by sorry`. |
| `../scripts/make_challenge.py` | Generates `SMChallenge.lean` and `config.json` from `Defs.lean` and `statements.lean`, after checking that every docstring + statement occurs verbatim in exactly one file of `SamplingMeasures/`. |
| `../SMSolution.lean` | `import SamplingMeasures`: the project proves the theorems with the same names (namespace `SM`). |
| `config.json` | The comparator configuration (17 theorems). |
| `last_run.log` | The log of the last run. |

## The 17 theorems

| Name | Paper |
|---|---|
| `SM.theoremA` | Theorem A (p. 561; Theorem 1 of [OS98]), derived from the vendored formalization of [OS98] |
| `SM.lemma_pointwise`, `SM.lemma_lipschitz`, `SM.lemma_grad` | the Lemma (p. 563), with local right-hand sides; Lipschitz form (NOTEBOOK N-03, N-04) |
| `SM.weightedIntegral_le_of_ball_le`, `SM.isCarlesonMeasure_iff` | `μ(D(z,1)) ≤ C` ⟺ Carleson inequality, with constant `≲ C` (p. 563) |
| `SM.densityCondition_of_isSamplingMeasure` | the Theorem (p. 561), "only if": (1) for every grid of small side (pp. 564–565) |
| `SM.isBoundedLapWeight_normSq`, `SM.printed_theorem_false`, `SM.printed_theorem_if_false` | the Theorem (p. 561), "if", is false as printed: a counterexample, and the negation of the printed implication (N-01) |
| `SM.isSamplingMeasure_of_forall_densityCondition`, `SM.sampling_measure_iff_grid` | corrected Theorem, grid form: (1) for every grid of side `r` (N-02) |
| `SM.isSamplingMeasure_of_concentration`, `SM.exists_concentration_of_isSamplingMeasure`, `SM.sampling_measure_iff` | corrected Theorem, sequence form (N-02) |
| `SM.corollary_JPR` | Corollary (Janson–Peetre–Rochberg, p. 562), for every set `E` (N-15) |
| `SM.isSamplingMeasure_restrict_compl_strip` | remark (p. 562): erasing the mass on a strip (N-18) |

## How to run

From the repository root:

```sh
lake exe cache get                         # prebuilt Mathlib
python3 scripts/extract_statements.py      # comparator/statements.lean
python3 scripts/make_challenge.py          # SMChallenge.lean and comparator/config.json
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json
```

`lake comparator` builds and exports `SMChallenge` and `SMSolution` inside a `bwrap` sandbox (bubblewrap must be
installed) and runs the Lean kernel on the export. Here `.lake/packages` is a symlink to a shared prebuilt Mathlib
outside the project, which would dangle inside the sandbox; `scripts/bwrap-pkgs` is a wrapper for `bwrap` that
adds a read-only bind of the symlink target. Without such a symlink, plain
`lake comparator --config comparator/config.json` suffices.

**Result (2026-12-25, Lean v4.37.0-rc2, Mathlib `a7bad5a`; before, 2026-12-09 with Lean and Mathlib v4.36.0): all 17
theorems accepted.** `last_run.log` ends with:

```
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```
