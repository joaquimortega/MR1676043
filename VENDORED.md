# Vendored libraries

Two Lean libraries are vendored from the companion project

> J. Ortega-Cerdà, K. Seip, *Beurling-type density theorems for weighted `L^p` spaces of entire
> functions*, J. Analyse Math. **75** (1998), 247–266 (MR1655834) — formalization at
> `github.com/joaquimortega/MR1655834`, commit `e116d8e23b46dac4e85c63e5bbdd9c0ea6ead54d`
> (same author, Apache-2.0), with the port to Lean v4.37.0-rc2 / Mathlib `a7bad5a` of 25 December 2026 (see the last section).

This is reference [OS98] of *Sampling measures*: the paper quotes from it Theorem A (the
description of the sampling sequences of `𝓕^p_φ`) and the Lemma of p. 563.

| Directory | Namespace | Content |
|---|---|---|
| `BeurlingDensity/` (52 files) | `BD` | the whole formalization of [OS98] |
| `BerndtssonOrtegaCerda/` (17 files) | `BOC` | the plane subset of the formalization of Berndtsson–Ortega-Cerdà (1995, MR1340337) that [OS98] itself vendors; see `BerndtssonOrtegaCerda/VENDORED.md` |

Obtained with `git archive e116d8e BeurlingDensity BerndtssonOrtegaCerda BeurlingDensity.lean
BerndtssonOrtegaCerda.lean`.  No file was edited until the port to Lean v4.37.0-rc2.

## What is used

`SamplingMeasures/Bridge.lean` translates between the conventions of this paper (standard
Laplacian, critical density `1/(2π)`, `p`-th powers of norms, real exponent `p`) and those of
[OS98] (`∂²/∂z∂z̄ = Δ/4`, critical density `2/π`, norms, exponent in `ℝ≥0∞`).  Used results:

- `BD.theorem1` — Theorem 1 of [OS98], which is Theorem A of this paper;
- `BD.exists_local_pointwise_bound`, `BD.exists_local_holo_approx_deriv`,
  `BD.exists_smooth_mollification` — the local estimates behind the Lemma of p. 563;
- `BD.local_oscillation_sum` — stability of sampling sums under small perturbations of the points
  (equation (3.4) of [OS98]);
- `BD.exists_uniform_peak` — uniform peak functions (the fact, quoted from [BO95] on p. 563, that
  a single point is an interpolating sequence with a uniform constant);
- `BD.isBoundedLapWeight_of_contDiff`, `BD.isBoundedLapWeight_quadratic` and the other weight
  lemmas of `BeurlingDensity/Regularization.lean`; `BD.ennreal_mul_liminf`;
  `BOC.IsSeparated.countable`.

The vendored libraries are outside the quality pass of this project (they had their own).

## Port to Lean v4.37.0-rc2 (25 December 2026)

The two libraries are the copies of MR1655834 after its own port to Lean v4.37.0-rc2 / Mathlib `a7bad5a`. No statement of a main
theorem and no definition changed; the changes are listed in section 4 of the `NOTEBOOK.md` of that project and in
`BerndtssonOrtegaCerda/VENDORED.md`.
