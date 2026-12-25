# Notebook

Mistakes, gaps, clarifications and possible simplifications found in

> J. Ortega-Cerdà, *Sampling measures*, Publ. Mat. **42** (1998), 559–566

while formalizing it. Page numbers are those of the journal. `F` stands for `|f|^p e^{-pφ}` and
`‖f‖^p` for `‖f‖^p_{φ,p} = ∫ F dm`. Entries are numbered N-xx (source) and I-xx (implementation
log: approved changes of frozen statements). Classification: **E** error, **G** gap,
**T** typo, **C** clarification, **S** simplification.

## Summary

| Entry | Page | Kind | Subject |
|---|---|---|---|
| N-01 | 561, 565 | **E** | The "if" direction of the Theorem is false as printed |
| N-02 | 561 | **E** (fix) | Corrected Theorem: "for every grid of side `r`"; equivalent sequence form |
| N-03 | 563 | C | The Lemma is not the statement of [OS98]; gradient part |
| N-04 | 564 | G | `|F(z) − F(w)| ≲ r ∫_{D(z,1)} F` needs a dilation of the Lemma |
| N-05 | 559 | C | `m > 0` is implicit |
| N-06 | 559, 561 | C | Normalisation of `Δ` and of the critical density |
| N-07 | 563 | G | Necessity of `μ(D(z,1)) ≤ C`: the sketch needs a fixed radius and a covering |
| N-08 | 563 | T | `‖f_n‖_{p,φ}` for `‖f_n‖_{φ,p}` |
| N-09 | 563 | C | The Carleson estimate holds for all entire `f` and all Borel `μ` |
| N-10 | 565 | T | "`δ < μ₁(s) < C`" should be "`δ ≤ μ₁(s) ≤ C`" |
| N-11 | 564 | C | The "`𝒪(δ)`" is `16 K δ / r²` |
| N-12 | 564–565 | C | The discretization error, and where the disc must be centred |
| N-13 | 561 | C | Half-open squares; big squares at every vertex of the grid |
| N-14 | 562 | C | The remark on small `r` and big `N` |
| N-15 | 562 | C | The Corollary holds for every set `E`; it is a direct consequence of the corrected Theorem |
| N-16 | 562 | C | "We can also pick an arbitrary big `N`": every multiple of `N`, not every `N' ≥ N` |
| N-17 | 562, 566 | T | References: Janson–Peetre–Rochberg; Logvinenko and Sereda |
| N-18 | 562 | C | The strip remark |
| N-19 | 565 | G | From the disc density of Theorem A to the square counts of (1) |
| N-20 | 564–565 | C/S | Order of the constants; one absorption suffices |

## N-01 (E). The "if" direction of the Theorem (p. 561) is false as printed

**Printed.** "The measure `μ` is a sampling measure if and only if (•) there is a constant `C`
such that `μ(D(z,1)) ≤ C` for all disks of radius 1; (•) there is an `r > 0` and a grid made out
of squares of side-length `r`, an integer `N > 0` and a positive `δ > 0` such that
`inf_S n(S)/∫_S Δφ > 1/(2π)` (1)."

**Counterexample** (`SM.printed_theorem_false`; the negation of the printed implication is
`SM.printed_theorem_if_false`). `φ(z) = |z|²`, so `Δφ ≡ 4` (the classical
Bargmann–Fock space). Unit grid with a vertex at `0`. Put a unit point mass in each unit square
`[j, j+1) × [k, k+1)`, at `(j + 1 − ε_{j,k}) + (k + ½) i` if `j` is even and at
`(j + ε_{j,k}) + (k + ½) i` if `j` is odd, with `ε_{j,k} = 1/(4 + |j| + |k|)`. Let `μ` be the sum of
these point masses and `B` the set of their positions. Then:

* `μ(D(z,1)) ≤ 9` for all `z`;
* every little square has mass exactly `1`, so with `r = 1`, `N = 1`, `δ = 1`:
  `n(S)/∫_S Δφ = 1/4 > 1/(2π)` for every `S`, i.e. (1) holds (it also holds for every `N`, and for
  the grids of side `1/L` with a vertex at `0`, `L = 1, 2, …`);
* `μ` is not a sampling measure. Indeed `μ = ∑_{b ∈ B} δ_b`, and if `B` were a sampling sequence,
  Theorem A would give a uniformly separated `Γ' ⊂ B` with lower density `> 1/(2π) ≈ 0.159`. But
  the atoms of the squares `(2a, k)` and `(2a+1, k)` are at distance
  `ε_{2a,k} + ε_{2a+1,k} → 0`, so a `σ`-separated `Γ'` contains at most one atom of each such pair
  outside a bounded set, and `#(Γ' ∩ D(z,R))/∫_{D(z,R)} Δφ ≤ (R+4)²/(8R²) → 1/8` for discs far away.

**Where the proof fails.** p. 565: "On the other direction the same is true, if `μ₁*` is sampling
we get `∫ F dm ≲ ∫ F dμ₁* ≲ ∫ F dμ₁ + r ∫ F dm`, and we conclude that `μ₁` is sampling as well."
The constant implicit in the first `≲` is the sampling constant of `μ₁*`, which depends on `r` (and
`δ`), so the last term cannot be absorbed by taking `r` small. In the converse direction (p. 564)
the constant is that of `μ₁`, which is controlled by the constant of `μ` and does not depend on
`r`; that direction is correct. In the example, for every grid of side `1/L` with a vertex at
`0`, `μ₁*` is sampling (by Theorem A: the centres of the heavy squares are separated and dense
enough) while `μ₁ = μ` is not. The remark of p. 562 ("if (1) holds for some `r, N, δ` it also holds
for an arbitrary small `r`") is true for the refinements of the same grid, but does not help.

Checked by an independent referee (`reviews/rv0_counterexample.md`, §1), who also verified that
no reading of "a grid" / "squares `S` made out of `N²` little squares" / open or closed squares in
which the grid is chosen existentially makes the statement true.

## N-02 (E, fix). The corrected Theorem

The statement is false only because the grid is quantified existentially. Two correct forms
are proved.

**Grid form** (`SM.sampling_measure_iff_grid`): `μ` is a sampling measure if and only if
`μ(D(z,1)) ≤ C` for all `z` and there is an `r > 0` such that **for every grid** made out of
squares of side-length `r` there are an integer `N > 0` and a `δ > 0` with (1). Formally,
"every grid" means every translate of the axis-parallel grid of side `r`, and `N`, `δ` may depend
on the translate. Rotated grids give an equivalent condition (rotate the whole problem: `φ ∘ ρ`
is a weight with the same bounds), but this is not formalized. The stronger reading with `N` and
`δ` uniform over all translates is not claimed: its "only if" would need `N` independent of the
position, which the proof does not give (`δ` is independent of it).
Moreover, if `μ` is sampling then this holds for every `r ≤ r₀` and with `δ` independent of the
position of the grid (`SM.densityCondition_of_isSamplingMeasure`; this is the paper's argument of
pp. 564–565).

**Sequence form** (`SM.sampling_measure_iff`): `μ` is a sampling measure if and only if
`μ(D(z,1)) ≤ C` for all `z` and there is a uniformly separated sequence `Γ` with
`liminf_{r→∞} inf_z #(D(z,r) ∩ Γ)/∫_{D(z,r)} Δφ > 1/(2π)` such that
`inf_{γ ∈ Γ} μ(D(γ, η)) > 0` for every `η > 0`.

**Proofs.** Sequence form, "if": Theorem A makes `Γ` a sampling sequence with some constant `K`;
by (3.4) of [OS98], moving each point of `Γ` by at most `η₁` changes `∑_Γ F` by at most
`C η₁ ‖f‖^p`; taking the minimiser `q(γ)` of `F` on the closed disc `D̄(γ, η₁)` (the discs are
disjoint) gives `∫ F dμ ≥ ∑_γ μ(D̄(γ,η₁)) F(q(γ)) ≥ δ₁ (K⁻¹ − C η₁) ‖f‖^p`. "Only if": discard the
union `L` of the dyadic squares of side `2^{-k}` with mass `< ε 8^{-k}` (`μ(L ∩ D(w,1)) ≤ 18ε`, so
`μ|_{Lᶜ}` is still sampling); pick one point of `Lᶜ` in each square of a fine grid; by the paper's
discretization argument these points form a sampling sequence, and Theorem A extracts `Γ`. Grid
form, "if": a maximal `σ`-separated subset of `Lᶜ` has, by averaging over the translates of the
grid, at least `(1 − o(1)) n(S)` points in (a neighbourhood of) every big block `S`, hence lower
density `> 1/(2π)`; then the sequence form applies.

The Corollary (p. 562) is a direct consequence of the grid form, as the paper says.

**Remarks.** (1) In the sequence form the lower inequality `‖f‖^p ≲ ∫ F dμ` follows from (b) alone
(`SM.isReverseCarlesonMeasure_of_concentration`); `sup_z μ(D(z,1)) < ∞` is used only for the
Carleson inequality. (2) The proof uses (b) at a single radius `η₁`, but `η₁` depends on `Γ`
(through its sampling constant and its separation), so "for every `η`" cannot be replaced by a
radius fixed in advance: this is exactly the circularity of N-01.

## N-03 (C). The Lemma (p. 563) and Lemma 1 of [OS98]

The Lemma is said to be "proved in [OS98]". Lemma 1 of [OS98] has the global norm on the right
(`|f(z)| e^{-φ(z)} ≲ ‖f‖`, `|∇(|f| e^{-φ})(z)| ≲ ‖f‖`); the local form with
`∫_{D(z,1)} |f|^p e^{-pφ}` used here is what the proof in [OS98] gives, and it is the form needed
for the Fubini arguments of pp. 563–565. It is proved here (`SM.lemma_pointwise`,
`SM.lemma_lipschitz`, `SM.lemma_grad`) from the local estimates of the formalization of [OS98].
Since `Δφ` is bounded, `φ` is `C¹` (indeed `C^{1,α}`), so the gradient of `|f|^p e^{-pφ}` exists
except at the zeros of `f` when `p = 1`; the formal statement is a Lipschitz estimate, valid
for every `φ` with `m ≤ Δφ ≤ M` and also at the zeros of `f`.
The constants depend only on `M` and `p`, and `f ∈ 𝓕^p_φ` is not needed (the estimates are local:
`f` entire suffices). The hypothesis `f(z) ≠ 0` of the gradient inequality is superfluous for
`p > 1` and is needed only at the zeros of `f` when `p = 1`; in the formal statement
(`SM.lemma_grad`) no hypothesis is needed, because the derivative of a function that is not
differentiable at `z` is `0` by convention.

## N-04 (G). p. 564: the oscillation estimate

"We know that if `|z − w| ≤ r < 1/2` then `||f(z)|^p e^{-pφ(z)} − |f(w)|^p e^{-pφ(w)}| ≲
r ∫_{D(z,1)} |f(x)|^p e^{-pφ(x)} dm(x)`, because of the inequality for the gradient in the lemma."
Integrating the gradient bound of the Lemma along the segment `[z, w]` gives the integral over
`∪_{ζ ∈ [z,w]} D(ζ,1) ⊂ D(z, 3/2)`, not over `D(z,1)`. The estimate as printed is true, and follows
from the Lemma after a dilation: its constants depend only on an upper bound `M` of `Δφ` and on
`p`, and applied to `f(·/2)`, `φ(·/2)` (Laplacian `≤ M/4`) the gradient bound gives
`|∇(|f|^p e^{-pφ})(ζ)| ≲ ∫_{D(ζ,1/2)} |f|^p e^{-pφ} dm`, with `D(ζ,1/2) ⊂ D(z,1)` for `ζ ∈ [z,w]`;
the finitely many zeros of `f` on the segment are no obstruction (`|f|^p e^{-pφ}` is continuous).
The formalization proves the Lipschitz estimate directly (`SM.lemma_lipschitz`) and derives the
gradient bound from it (`SM.lemma_grad`). The corrected paper states it as a third inequality of
the Lemma, with the dilation argument (reviews/rv2_fixed_paper.md, F-2).

## N-05 (C). p. 559: `m > 0`

"Given a subharmonic function `φ`, under the restriction `m < Δφ < M`": `m > 0` is needed (and
assumed in [OS98]). The formal hypothesis is `0 < m`, `m · dm ≤ Δφ ≤ M · dm`.

## N-06 (C). Normalisation

Here `Δ` is the standard Laplacian and the critical density is `1/(2π)` (for `φ = |z|²`, `p = 2`:
`Δφ = 4` and the critical number of points per unit area is `2/π`, as in Seip's theorem). In [OS98]
`Δ` denotes `∂²/∂z∂z̄ = Δ/4` and the critical density is `2/π`. The two agree
(`SM.theoremA` is derived from `BD.theorem1` through this change of normalisation).

## N-07 (G). p. 563: necessity of `μ(D(z,1)) ≤ C`

"If it did not hold, for any `ε > 0` and `n > 0`, there would be disks `D(z_n, ε)` with
`μ(D(z_n, ε)) > n`. … Because of the inequality on the gradient in the lemma, the function
`|f_n|^p e^{-pφ}` is close to 1 in an `ε` neighborhood of `z_n`." Two points are implicit. First,
passing from discs of radius `1` to discs of radius `ε` needs a covering of a unit disc by
`N(ε)` discs of radius `ε`, so `ε` has to be fixed before `n`. Second, "close to 1" needs `ε`
small with respect to the constants: the Lipschitz form of the Lemma and `‖f_n‖^p ≤ K₁` give
`F_n ≥ 1/2` on `D(z_n, ρ)` with `ρ = 1/(2(K K₁ + 1))`, which depends only on `M`, `p` and the
uniform bound for the peak functions (and the gradient inequality as stated does not give this
directly, see N-04). The direct argument (`SM.measure_ball_le_of_carleson`) shows that the
Carleson constant and `sup_z μ(D(z,1))` are comparable in both directions. What is used from
[BO95] is that a single point is an interpolating sequence *with a constant independent of the
point* (`SM.exists_peak`, from `BD.exists_uniform_peak`).

## N-08 (T). p. 563

"`‖f_n‖_{p,φ} ≲ 1`" should be "`‖f_n‖_{φ,p} ≲ 1`" (the notation of p. 559).

## N-09 (C). p. 563: scope of the Carleson estimate

The inequality `∫ F dμ ≤ K C ‖f‖^p` (`K = K(M,p)`, `C = sup_z μ(D(z,1))`) holds for every entire
`f` and every Borel measure `μ` (`SM.weightedIntegral_le_of_ball_le`); `σ`-finiteness of `μ`,
needed for Fubini, follows from `C < ∞`. In `∫_ℂ K (∫_{D(z,1)} F dm) dμ(z) ≤ C K ∫_ℂ F dm` the
inner integral is with respect to `dm(w)` and the outer one with respect to `dμ(z)`.

## N-10 (T). p. 565: the weights of `μ₁*`

"since for any little square `s` of the grid `δ < μ₁(s) < C` or `μ₁(s) = 0`" should read
"`δ ≤ μ₁(s) ≤ C`": heavy means `μ(s) ≥ δ` (pp. 561, 564), and the upper bound uses that a square
of side `r` lies in a disc of radius `1` (`r < √2`). Quantitatively, with `Γ` the centres of the
heavy squares, `δ ∑_Γ F ≤ ∫ F dμ₁* ≤ C ∑_Γ F` (`SM.heavy_weight_bounds`).

## N-11 (C). p. 564: "`𝒪(δ)`"

"`μ₂` is a Carleson measure with a Carleson constant that goes to `0` as `δ → 0`": at most
`16/r²` squares of side `r ≤ 1` meet a unit disc, so `μ₂(D(z,1)) ≤ 16 δ/r²` and the term
`𝒪(δ) ∫ F dm` is `16 K δ r^{-2} ∫ F dm` with `K = K(M,p)`
(`SM.measure_gridUnion_inter_ball_le`, `SM.weightedIntegral_restrict_gridUnion_le`). "Small with
respect to `r`" means `δ ≤ c r²`.

## N-12 (C). pp. 564–565: the discretization

In `|∫ F dμ₁ − ∫ F dμ₁*| ≲ r ∫ F dm` the constant is `K C (√2/2)` with `K = K(M,p)` and
`C = sup_z μ(D(z,1))`, for `r ≤ √2/2` (`SM.weightedIntegral_discretization`). In the oscillation
estimate the disc must be centred at the integration variable `z` (as printed), not at the centre
`a_n` of the square, so that Fubini applies to `∫ (∫_{D(z,1)} F dm) dμ₁(z)`.

## N-13 (C). p. 561: the grid

For the little squares to split the plane they must be half-open,
`z₀ + r([j, j+1) × [k, k+1))`. "All squares `S` made out of `N²` little squares" is read as: the
`N × N` blocks with a corner at any vertex of the grid (not only the blocks of a coarser grid of
side `Nr`); the two readings give equivalent conditions after changing `N`.

## N-14 (C). p. 562: small `r`, big `N`

"if this density condition (1) holds for some `r, N, δ` it also holds for an arbitrary small `r`
(eventually decreasing `δ` and increasing `N`)": true for the grids of side `r/n` with the same
vertices (a square of mass `≥ δ` contains one of the `n²` subsquares with mass `≥ δ/n²`; `N` has to
be increased because the big squares of the fine grid are not unions of big squares of the coarse
one). The remark is not formalized: it cannot be used to make `r` small in the proof of the "if"
direction (N-01).

## N-15 (C). p. 562: the Corollary

"A measurable set `E ⊂ ℂ` satisfies `∫_ℂ F dm ≲ ∫_E F dm` … if and only if `E` is relatively
dense": measurability of `E` is never used when `|E ∩ D(z,R)|` is read as Lebesgue outer measure
(all the sets that are measured are squares, blocks and discs intersected with `E`), so the
formal statement (`SM.corollary_JPR`) holds for every `E ⊆ ℂ`. (For a non-measurable `E` both
sides are those of a measurable hull of `E`, so nothing is gained or lost.) "The following corollary is a
direct consequence of the theorem": it is, for the corrected (grid) form of N-02. If
`|E ∩ D(z,R)| ≥ β` for all `z`, take `r = min(1, β/(M(2R+1)²))`, `N = ⌈2R/r⌉`, `δ = β/(2N²)`:
every big square `S` contains a disc of radius `R`, the light little squares carry at most
`N²δ = β/2` of `|E ∩ S|`, so `n(S) ≥ β/(2r²)` and `n(S)/∫_S Δφ ≥ 1/2 > 1/(2π)` for every grid of
side `r`. Conversely, (1) for one grid puts a little square with `|E ∩ s| ≥ δ` in every big
square, so `E` is relatively dense.

## N-16 (C). p. 562: "We can also pick an arbitrary big `N`"

(1) for `N` implies (1) for every multiple of `N` (a big square of side `kNr` is a union of `k²`
big squares of side `Nr`, and `n` and `∫ Δφ` are additive), and for every sufficiently large
`N'`, but not for every `N' ≥ N`. Example: `φ = |z|²`, the unit grid, `μ` with mass `1` in every
little square except those with both indices even. For `N = 2`, `n(S)/∫_S Δφ ≥ 3/16 > 1/(2π)`; for
`N = 3` a big square with four "even" little squares has `n(S)/∫_S Δφ = 5/36 < 1/(2π)`.

## N-17 (T). pp. 562, 566: references

"by Janson and Peetre in the Fock space [JPR87]": [JPR87] is Janson, Peetre and Rochberg (as in
the title of the Corollary). The reference [VL74] is printed "Y. F. Sereda and V. N. Logvinenko",
while the text says "Logvinenko and Sereda" and the label is VL; the authors are V. N. Logvinenko
and Yu. F. Sereda.

## N-18 (C). p. 562: the strip remark

"if we have a sampling measure `μ` and we alter it by erasing its mass on an arbitrary big strip
it will remain a sampling measure": true for every strip of finite width in any direction
(`SM.isSamplingMeasure_restrict_compl_strip`), but it rests on the sufficiency of the density
condition, i.e. on the corrected Theorem (N-01, N-02). In the sequence form the proof is short:
remove from `Γ` the points within distance `1` of the strip; a uniformly separated sequence has
`O(R)` points in `D(z,R)` within a strip of fixed width, which does not change its lower density.

## N-19 (G). p. 565: from discs to squares

"we get the theorem thanks to the characterization of the sampling sequences (Theorem A)":
Theorem A gives the lower density of the heavy centres `Γ` in terms of *discs*, while (1) counts
heavy squares in *big squares*. The passage (announced on p. 561 with a reference to [Lan67]) is
not written. It needs `m ≤ Δφ ≤ M` and an averaging over the centres of the discs: if
`#(Γ ∩ D(z,R)) ≥ c ∫_{D(z,R)} Δφ` for all `z`, integrating over the centres `z` with
`D(z,R) ⊂ S` gives `n(S) = #(Γ ∩ S) ≥ c (1 − 8MR/(mNr)) ∫_S Δφ` (Tonelli). Packing `S` with
disjoint discs of one radius does not work (it leaves a fixed proportion of `S` uncovered).
`N` depends on the position of the grid (through `R`); `δ` does not
(`SM.exists_densityCondition_of_lowerDensity`).

## N-20 (C/S). pp. 564–565: order of the constants

The constants are chosen in the order: the sampling constant `K` of `μ`; `C = sup_z μ(D(z,1))`;
`r₀ = r₀(K, C, M, p)`; for `r ≤ r₀`, `δ = c(K, M, p) r²`; then `N`, depending on the grid. The paper
chooses `δ` "small with respect to `r`" and then `r` small; this is consistent because the
discretization error `K₄ C r ‖f‖^p` does not depend on `δ`. Hence (1) holds for every grid of side
`r ≤ r₀` at every position, with the same `δ` (the "Moreover" of N-02). Simplification: the
intermediate claims "`μ₁` is sampling" and "`μ₁*` is sampling" are not needed; one absorption of
`(Cδ/r² + C r) ‖f‖^p` suffices, and only the upper bound `μ₁(s) ≤ C` of the weights is used (the
Carleson inequality for `Γ` holds because it has one point per square).

## Implementation log (changes of pinned statements)

The statements of `blueprint/README.md` §4 were pinned before the proofs. They were changed only by
the coordinator, in the following cases.

- **I-01. `SM.memFock_iff_bd`** (bridge to [OS98]). As pinned, without a hypothesis on `φ`, it is
  false: `BD.fockNorm` is an `eLpNorm`, which is `∞` for a function that is not a.e. strongly
  measurable, while `SM.weightedIntegral` is a lower integral (counterexample: `φ = ‖z‖² + 1_V` with
  `V` not null-measurable, `f = 1`, `p = 1`). Replaced by the version with `Continuous φ` and
  `0 < p`, which is all the weights of the paper need.
- **I-02. `SM.lintegral_setLIntegral_ball_le`** (Fubini bound, M03). As pinned,
  `∫⁻ z, ∫⁻ w in ball z 1, G w ∂μ` parses with `∂μ` attached to the *inner* integral and is false
  (`μ = δ₀`, `C = 1`, `G = 1_{0}` gives `π ≤ 0`). The inner integral was parenthesised.
- **I-03. `SM.corollary_JPR`.** The hypothesis `MeasurableSet E` is not used (N-15); it was
  dropped instead of being left as a linter warning.
- **I-04. `SM.printed_theorem_if_false`.** Added after the referee report rv1 (F4) as a 17th main
  theorem: the negation of the printed implication, a three-line consequence of
  `SM.printed_theorem_false`.
- **I-05. Quality pass.** No main statement changed; 14 helper declarations were removed or moved
  (list and reasons in `blueprint/QUALITY_PASS.md`).

- **I-06. Port to Lean v4.37.0-rc2** (25 December 2026; Mathlib `a7bad5a`). No statement of a main theorem and no definition
  changed: `SMChallenge.lean` is the same file.
