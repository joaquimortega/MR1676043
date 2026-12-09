/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import SamplingMeasures.Bridge
import SamplingMeasures.LocalEstimates
import SamplingMeasures.Carleson
import SamplingMeasures.Counterexample
import SamplingMeasures.Sufficiency
import SamplingMeasures.Necessity
import SamplingMeasures.GridNecessity
import SamplingMeasures.GridSufficiency
import SamplingMeasures.Corollary
import SamplingMeasures.Strip

/-!
# Main results

J. Ortega-Cerdà, *Sampling measures*, Publ. Mat. **42** (1998), 559–566 (MR1676043).

This file imports every module of the project that contains a main result (see
`blueprint/README.md` §1); the results, all in namespace `SM`:

* `SM.theoremA` (`Bridge.lean`): Theorem A (p. 561), the description of sampling sequences of
  [OS98];
* `SM.lemma_pointwise`, `SM.lemma_lipschitz`, `SM.lemma_grad` (`LocalEstimates.lean`): the Lemma
  of p. 563;
* `SM.isCarlesonMeasure_iff` (`Carleson.lean`): `μ` is a Carleson measure iff
  `sup_z μ(D(z, 1)) < ∞` (p. 563);
* `SM.printed_theorem_false`, `SM.printed_theorem_if_false` (`Counterexample.lean`): the "if"
  direction of the Theorem of p. 561 is false as printed (NOTEBOOK N-01);
* `SM.isSamplingMeasure_of_concentration` (`Sufficiency.lean`) and `SM.sampling_measure_iff`
  (`Necessity.lean`): the corrected Theorem, sequence form (N-02);
* `SM.densityCondition_of_isSamplingMeasure` (`GridNecessity.lean`): the "only if" direction of
  the Theorem of p. 561, for every grid of small side;
* `SM.sampling_measure_iff_grid` (`GridSufficiency.lean`): the corrected Theorem, grid form
  (N-02);
* `SM.corollary_JPR` (`Corollary.lean`): the Corollary of Janson–Peetre–Rochberg (p. 562);
* `SM.isSamplingMeasure_restrict_compl_strip` (`Strip.lean`): erasing the mass of a sampling
  measure on a strip (remark of p. 562).
-/
