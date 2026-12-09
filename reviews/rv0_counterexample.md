# Referee report rv0: the counterexample to the main Theorem and the corrected theorem

Paper: J. Ortega-Cerdà, *Sampling measures*, Publ. Mat. 42 (1998), 559-566.
Sources read: the printed PDF (all 8 pages), `literature/sampling2.tex`, `BeurlingDensity/Defs.lean`,
`BeurlingDensity/Sufficiency.lean` (`theorem1`), `BeurlingDensity/LocalEstimates.lean`
(`exists_local_pointwise_bound`, `lemma1_lipschitz`, `local_osc_gamma_bound`, `local_oscillation_sum`),
`BeurlingDensity/BergmanAndDbar.lean` (`exists_uniform_peak`), `SamplingMeasures/Defs.lean`.

## 0. Verdicts

| Item | Verdict |
|---|---|
| Claim 1 (the "if" direction of the printed Theorem is false; diagnosis of the proof) | CORRECT |
| Claim 2, sufficiency | CORRECT (two cosmetic points) |
| Claim 2, necessity | CORRECT (one formalization caveat: the local Lipschitz estimate needed is a `private` lemma) |
| (c) Corollary "if" from the corrected theorem | GAP in the sketch (the parity-class / even-cells extraction fails); filled below; the conclusion is correct |
| (d) Corollary "only if" from the corrected theorem | CORRECT |
| (e) Necessity of the printed condition (ii) for every small r and every grid position | CORRECT; one omitted step (disc density to square count) filled below by a two-line averaging |

Extra finding (answer to "is there a reading under which the printed statement is true?"): yes.
If "there is ... a grid" is replaced by "for every grid of side r" (all translates of the grid, N and δ
allowed to depend on the translate), the "if" direction becomes true for any fixed r > 0; I prove this in
§1.5 from the sufficiency half of Claim 2 (my own argument, to be re-checked). Together with (e) this
gives a correct grid-form theorem. The statement is false whenever both r and the grid are existentially
quantified, including "a sequence r_n → 0 and some grid of side r_n" (§1.4).

## Conventions

Δ is the standard Laplacian, ν = Δφ dm, m·dm ≤ ν ≤ M·dm, crit = 1/(2π). F = |f|^p e^{-pφ},
‖f‖^p = ∫ F dm. Constants depending only on (M, p):

* A₁: F(z) ≤ A₁ ∫_{D(z,1)} F dm (`exists_local_pointwise_bound` with r = 1, raised to the power p).
* A₂: |F(w) − F(γ)| ≤ A₂ |w − γ| ∫_{D(γ,3)} F dm for |w − γ| ≤ 1/2 (`local_osc_gamma_bound`, which is
  `private` in `LocalEstimates.lean`; A₂ = p·C_pt^{p−1}·C₁).
* Carleson bound: for any Borel measure λ with Λ₀ = sup_w λ(D(w,1)) < ∞, ∫ F dλ ≤ A₁ Λ₀ ‖f‖^p
  (Tonelli; λ is σ-finite because it is locally finite).

Dictionary with the formal Theorem A (`BD.theorem1`): `paperLap` = Δ/4, so the BD measure is ν/4 and
`BD.criticalDensity` = 2/π corresponds to #/ν > 1/(2π). `BD.IsSampling` is stated with the ℓ^p norm
(power 1/p); a constant C there is the constant K = C^p in ‖f‖^p ≤ K Σ_Γ F(γ). `BD.lowerDensity` uses
open discs and a liminf over real radii. None of these conventions causes trouble below.

---

## 1. Claim 1: the "if" direction of the printed Theorem is false. CORRECT.

### 1.1 The example

φ(z) = (M₀/4)|z|², Δφ ≡ M₀, π < M₀ r² < 2π. Concrete instance: φ(z) = |z|², M₀ = 4, r = 1
(π < 4 < 2π; heavy-square density 1/4 > 1/(2π) ≈ 0.159 > 1/8 = pair density).
Atoms b_{j,k}, one in each half-open square s_{j,k} = r([j,j+1) × [k,k+1)), in pairs
r(2a+1) ∓ ε_{a,k} + i r(k+1/2), 0 < ε_{a,k} < r/4, ε_{a,k} → 0 as |a|+|k| → ∞. μ = Σ δ_b.

Checks.

* The atoms lie in the interior of their squares (x-distance ε > 0 from the line x = r(2a+1), at least
  3r/4 from the other vertical side, y at mid-height). So μ(s_{j,k}) = 1 whether squares are taken
  open, closed or half-open.
* (i): an open unit disc meets at most (2/r + 2)² little squares, so μ(D(z,1)) ≤ (2/r + 2)².
* (ii): with δ = 1 (any δ ∈ (0,1]) every little square is heavy, n(S) = N², ∫_S Δφ = M₀N²r², ratio
  1/(M₀r²) > 1/(2π), for every N ≥ 1 and for both notions of "square S made out of N² little squares"
  (all N×N blocks, `SM.DensityCondition`; or the blocks of the coarser grid,
  `SM.DensityConditionBlocks`).
* Not sampling, via Theorem A. If B = {b_{j,k}} were sampling there would be a σ-separated Γ' ⊂ B with
  D⁻(Γ') > 1/(2π). Only finitely many pairs have 2ε ≥ σ; let them lie in D(0,R₁). The rectangles
  [2ar,(2a+2)r) × [kr,(k+1)r) (area 2r², diameter √5 r) tile the plane, each contains exactly one pair.
  For |z| > R₁ + R + √5 r, Γ' has at most one point in each rectangle meeting D(z,R), all such
  rectangles lie in D(z, R + √5 r), so #(Γ' ∩ D(z,R)) ≤ π(R + √5 r)²/(2r²) and
  inf_z #(Γ' ∩ D(z,R))/ν(D(z,R)) ≤ (1 + √5 r/R)²/(2M₀r²) → 1/(2M₀r²) < 1/(2π). Contradiction.
  The quantifiers match `BD.lowerDensity` (liminf over R of inf over z).
* Not sampling, independent check without the necessity half of Theorem A. Let Λ be the set of
  midpoints r(2a+1) + i r(k+1/2), a translate of the lattice Λ₀ = 2rℤ + i rℤ (cell area 2r²). Cited
  standard fact, not re-derived here: the modified Weierstrass sigma function σ̃ of Λ₀ vanishes exactly
  on Λ₀ and |σ̃(z)| ≍ dist(z,Λ₀) e^{(π/(4r²))|z|²}. Let g be the Weyl translate (defined in the next
  sentence) of σ̃ by the point r + i r/2; then g vanishes exactly on Λ and
  |g| e^{-φ} ≍ dist(z,Λ) e^{-(M₀ − π/r²)|z − r − ir/2|²/4}; since M₀r² > π, g ∈ F^p_φ for every p, g ≠ 0.
  The Weyl translations T_w h(z) = h(z−w) e^{(M₀/2) z w̄ − (M₀/4)|w|²} (any w ∈ ℂ) are isometries of
  F^p_φ with F_{T_w h}(z) = F_h(z−w); for w ∈ Λ₀ = 2rℤ + i rℤ, T_w g = 0 on Λ. By the A₂ estimate, F_{T_w g}(c ± ε_c) ≤ A₂ ε_c
  ∫_{D(c,3)} F_g(·−w) dm for every midpoint c. Splitting the midpoints into |c − w| ≤ ρ (where
  ε_c ≤ sup_{|c| ≥ |w|−ρ} ε → 0 as w → ∞) and |c − w| > ρ (total contribution ≤ c·A₂·r·∫_{|z|>ρ−3} F_g dm,
  small for ρ large) gives ∫ F_{T_w g} dμ → 0 while ‖T_w g‖ = ‖g‖. So μ violates the lower inequality.

### 1.2 Robustness under the possible readings of the statement

* "a grid": the statement is existential in the grid, the example exhibits one (axis-parallel, vertex
  at 0). Nothing more is needed.
* "squares S made out of N² little squares": sliding blocks or coarse-grid blocks, both satisfied.
* N "large": all N ≥ 1 work, so "N large" changes nothing.
* Half-open, open or closed squares: same masses (atoms are interior). Under a closed-squares reading
  there is an even simpler exact counterexample: unit atoms at the points of 2rℤ² with
  π/2 < M₀r² < 2π; every closed little square contains exactly one such point, n(S) = N², but the
  support has density 1/(4M₀r²) < 1/(2π).
* The remark on p. 562 ("if (1) holds for some r, N, δ it also holds for an arbitrary small r,
  eventually decreasing δ and increasing N"). The remark is true in the form: (1) for (r, N, δ) implies
  (1) for the aligned subgrid of side r/L with δ/L² and a multiple of NL (a square of mass ≥ δ contains
  one of its L² subsquares of mass ≥ δ/L²). The example satisfies (1) at every scale r/L directly: the
  line x = r(2a+1) is a line of the subgrid, so the two atoms of a pair are always in different small
  squares; heavy squares (δ = 1) are exactly the squares containing an atom; the ratio is still
  1/(M₀r²). So "r arbitrarily small" (along r/L) does not rescue the statement.
* The example does not satisfy (1) for a generic translate of the grid or a generic side: if the
  vertical lines of the grid stay at distance ≥ d > 0 from the lines x = r(2a+1) (for instance side r/L
  shifted by r/(2L)), all pairs with ε < d fall in one square, far blocks have ≈ #pairs heavy squares
  and the ratio drops to ≈ 1/(2M₀r²) < 1/(2π). This is consistent with (e) and is exactly why the
  universal reading of §1.5 is true.

### 1.3 Diagnosis of the proof. CORRECT.

The steps of pp. 564-565, with the dependence of the constants:

1. μ sampling (constant K) ⇒ μ₁ sampling with constant 2K when δ ≤ c r²/K. Fine.
2. μ₁ sampling ⇒ μ₁* sampling: ‖f‖^p ≤ 2K ∫F dμ₁ ≤ 2K ∫F dμ₁* + 2K·c·A₂·C₀·r ‖f‖^p. The constant
   in front of r is independent of r and δ, so r ≤ r₀(K, C₀, M, p) absorbs. Fine.
3. "On the other direction the same is true, if μ₁* is sampling ...": ‖f‖^p ≤ K*(r,δ,grid) ∫F dμ₁* ≤
   K* ∫F dμ₁ + K*·c·A₂·C₀·r ‖f‖^p. Absorption needs K*(r)·r small. Hypothesis (ii) gives one r (or,
   through the remark of p. 562, the scales r/L) with no control at all on K*. This is the false step.
4. "Finally ...": Γ (heavy centres) sampling ⟺ μ₁* sampling, because δ ≤ μ₁(s) ≤ C on heavy squares.
   Fine. Theorem A plus the passage from discs to squares: fine.

In the example the failure is located exactly at step 3 and nowhere else: at every scale r/L, μ₁ = μ
(all squares containing an atom are heavy), the heavy centres form an (r/L)-separated sequence with
one point per original square, hence density 1/(M₀r²) > 1/(2π), hence μ₁* IS a sampling measure by
Theorem A, while μ₁ = μ is not. Necessarily K*(r/L)·(r/L) does not tend to 0. The claimant's
diagnosis is right, including the remark that the necessity direction is unaffected.

### 1.4 Readings under which the printed statement is still false

Any reading of the form "∃ r ∃ grid ...", including "∃ arbitrarily small r (a sequence r_n → 0) and
grids of side r_n", closed/open/half-open squares, sliding or coarse blocks, N large.

### 1.5 A reading under which it is true: all translates of the grid

**Proposition R.** Assume (i). Let r > 0 be arbitrary. Suppose that for every t in a subset T' of
positive outer Lebesgue measure of [0,r)² (in particular: for every t) there are N_t ≥ 1 and δ_t > 0
such that (1) holds for the grid G_t = {t + r(j,k) + [0,r)²} (sliding or coarse blocks). Then (b) of
the corrected theorem holds, hence μ is sampling.

This is my own argument; it uses only the sufficiency half of Claim 2 (§2). It should be re-checked
independently before being relied on.

Proof.

*Step 0 (uniform parameters).* For n ≥ 1 let A_n be the set of t such that
n_{t,1/n}(S) ≥ crit(1 + 1/n) ν(S) for all (n!)-blocks S of G_t. If (1) holds for G_t with (N_t, δ_t)
and margin inf_S n(S)/ν(S) ≥ crit(1+τ_t), then t ∈ A_n for all n ≥ max(N_t, 1/δ_t, 1/τ_t): an
n!-block is a disjoint union of N_t-blocks and lowering δ only adds heavy squares. A_n is Borel:
t ↦ μ(t + v + [0,r)²) is Borel for each v (Tonelli) and t ↦ ν(t + block) is continuous, and A_n is a
countable intersection of sets {Borel ≥ continuous}. Since T' ⊂ ∪ A_n, some A = A_n has |A| > 0.
Fix it; write N = n!, δ = 1/n, τ = 1/n ≤ 1.

*Step 1 (density point).* Let t₀ be a Lebesgue density point of A and T_ρ = t₀ + [0,ρ)². Fix
ρ < r/4 with |A ∩ T_ρ| ≥ (1 − τ/8) ρ².

*Step 2 (points heavy at all scales).* Let ε = δ/(36 c_r), c_r the number of unit discs needed to
cover a square of side r, and let P = P_ε be the complement of the union L of all light dyadic cells
(level k ≥ 0, side 2^{-k}, light means μ(cell) < ε 8^{-k}). At most 9·4^k level-k cells meet a unit
disc, so μ(L ∩ D(w,1)) ≤ 18 ε. Hence every square s of side r with μ(s) ≥ δ satisfies
μ(s ∩ L) ≤ δ/2 < δ and so s ∩ P ≠ ∅. Every p ∈ P has μ(D(p, √2·2^{-k})) ≥ ε 8^{-k} for all k ≥ 0
(a half-open cell containing p lies in the open disc of radius √2·side around p).

*Step 3 (covering count).* Fix σ ≤ ρτ/100 and let Γ_σ be a maximal σ-separated subset of P (Zorn).
Let S be a block of kN × kN squares of G_{t₀} (k large, fixed below), S_t the block of G_t with the
same indices, S⁺ the (σ+ρ)-neighbourhood of S. For t ∈ T_ρ and every heavy square s ⊂ S_t of G_t pick
p ∈ s ∩ P and γ(s) ∈ Γ_σ with |γ(s) − p| < σ (maximality). Then γ(s) ∈ S⁺; if γ(s) = γ(s') with
s ≠ s' then γ(s) is within σ of a line of G_t; a disc of radius σ < r/2 meets at most 4 squares.
Therefore

 n_t(S_t) ≤ #(Γ_σ ∩ S⁺) + 3·#{γ ∈ Γ_σ ∩ S⁺ : dist(γ, lines of G_t) < σ}.

For fixed γ the set of t ∈ T_ρ for which a line of G_t passes within σ of γ has measure ≤ 4σρ
(ρ + 2σ < r). Integrating over T_ρ:

 ∫_{T_ρ} n_t(S_t) dt ≤ #(Γ_σ ∩ S⁺)·(ρ² + 12σρ).

For t ∈ A ∩ T_ρ, n_t(S_t) ≥ crit(1+τ)(1 − 6M/(mk)) ν(S_t) (sum over the N-blocks, resp. the coarse
N-blocks, contained in S_t; at least (k−1)² of the latter) and ν(S_t) ≥ ν(S)(1 − 4Mρ/(m kNr)).
Hence, for k ≥ k₀(τ, M/m),

 #(Γ_σ ∩ S⁺) ≥ (1 − τ/8)(1+τ)(1 − o_k(1)) crit ν(S)/(1 + 12σ/ρ) ≥ crit(1 + τ/2) ν(S)

(numerically: (1 − τ/8)(1+τ) ≥ 1 + 3τ/4 and 1 + 12σ/ρ ≤ 1 + 0.12τ for τ ≤ 1, quotient ≥ 1 + 0.55τ).
Note the order: A (hence τ) is fixed first, then ρ by the density point, then σ. Using all of
[0,r)² instead of a density point would require |A| ≥ r²/(1+τ), which is not available.

*Step 4 (from squares to discs).* Given D(z,R), R large, take blocks S_i of G_{t₀} of side kNr placed
with period kNr + r (one row and one column of little squares skipped), those with S_i⁺ ⊂ D(z,R). The
S_i⁺ are disjoint (σ + ρ < r/2) and Σ ν(S_i) ≥ ν(D(z,R))(1 − c(M/m)(1/(kN) + kNr/R)). So
#(Γ_σ ∩ D(z,R)) ≥ crit(1+τ/2) Σ ν(S_i) ≥ crit(1+τ/4) ν(D(z,R)) for k and then R large: D⁻(Γ_σ) > crit.

*Step 5.* Γ_σ is σ-separated, D⁻(Γ_σ) > 1/(2π), Γ_σ ⊂ P gives inf_γ μ(D(γ,η)) > 0 for every η. This
is (b); with (i) the sufficiency half of Claim 2 applies. ∎

Consequence: the following grid-form statement is correct.

> μ is sampling ⟺ (i) and there is r > 0 such that for every grid of squares of side r (every
> translate) there are N and δ > 0 with (1).
> Moreover if μ is sampling this holds for every r ≤ r₀(μ) and every position/orientation (this is (e)).

Remark (lower confidence, sketch only). I also believe the reading "for every r in an interval (0,r₀)
there is some grid of side r with (1)" makes the "if" direction true. Sketch: uncountably many sides
give, for one common parameter n (N = n!, δ = τ = 1/n), J > 12/τ pairwise incommensurable sides
r_1,…,r_J with good grids G_1,…,G_J. If (b) failed, each Γ_σ would have a square S of fixed large side
with #(Γ_σ ∩ S⁺) ≤ crit(1+τ/10)ν(S); the count of Step 3 then forces, for each i, at least
(τ/5)·crit·ν(S) points of Γ_σ ∩ S⁺ within σ of the lines of G_i. For σ small (depending on the sides
and on the side of S) the σ-neighbourhoods of the vertical lines of G_i and G_j, i ≠ j, meet S⁺ in at
most one strip (incommensurability), likewise for horizontal lines; outside these ≤ J² strips, which
meet only O(J²·side/r) squares, a point of Γ_σ is near the lines of at most two of the grids (one
through a vertical, one through a horizontal line). Summing over i gives J(τ/5 − o(1)) ≤ 2.2, a
contradiction. Countably many scales do not suffice (the example of §1.1 has all scales r/L).

---

## 2. Claim 2, sufficiency. CORRECT.

Statement checked: (a) sup_z μ(D(z,1)) = C₀ < ∞ and (b) [Γ σ₀-separated, D⁻_φ(Γ) > 1/(2π),
∀η > 0: inf_Γ μ(D(γ,η)) > 0] ⇒ μ sampling.

Order of quantifiers and dependence of constants, as they must be in a complete proof:

1. Upper inequality: ∫F dμ ≤ A₁ C₀ ‖f‖^p (uses only (a); μ is σ-finite because locally finite).
2. K := (sampling constant of Γ)^p from `BD.theorem1` (sufficiency half, with Γ' = Γ; Γ is trivially
   a finite union of separated sequences). K depends on Γ and φ only.
3. C := the constant of `local_oscillation_sum` for this Γ (separation σ₀), φ, p. In the Lean
   statement the order is ∃C ∀η ∈ [0,1/2] ∀q ∀f, so C does not depend on η, q or f, and the map
   q : Γ → ℂ is completely arbitrary (no measurability, no injectivity), so it may be chosen
   depending on f.
4. η₁ := min(1/2, σ₀/3, 1/(2KC)). The sketch says "η₁ < sep/2 with Cη₁ ≤ 1/(2K)"; the hypothesis
   η₁ ≤ 1/2 of `local_oscillation_sum` must be added explicitly (cosmetic).
5. δ₁ := inf_Γ μ(D(γ,η₁)) ∈ (0, C₀·c] by (b) and (a).
6. For f ∈ F^p_φ let q(γ) be a minimiser of the continuous function F on the compact disc D̄(γ,η₁);
   dist(q(γ),γ) ≤ η₁. Γ is countable and the discs D(γ,η₁) are pairwise disjoint Borel sets, so
   ∫F dμ ≥ Σ_γ ∫_{D(γ,η₁)} F dμ ≥ δ₁ Σ_γ F(q(γ)). To stay inside [0,∞] write
   ‖f‖^p ≤ K Σ F(γ) ≤ K Σ F(q(γ)) + K C η₁ ‖f‖^p ≤ K Σ F(q(γ)) + ½‖f‖^p and use ‖f‖^p < ∞:
   ‖f‖^p ≤ 2K Σ F(q(γ)) ≤ (2K/δ₁) ∫F dμ.

Points I tried to break.

* Open or closed discs in (b): equivalent, because of "for every η"
  (μ(D̄(γ,η/2)) ≤ μ(D(γ,η)) ≤ μ(D̄(γ,η))). The proof works verbatim with either.
* Uniform separation of Γ in (b) is essential: in the example of §1.1 the non-separated set Γ = B
  has D⁻(B) > 1/(2π) and μ(D(b,η)) ≥ 1 for all b and η, and μ is not sampling.
* "For every η" is more than the proof uses (it uses the single radius η₁), but η₁ depends on Γ
  through K and C, so a version of (b) with a radius fixed in advance would be wrong in general;
  quantifying over all η is the clean way to state it, and it is what necessity delivers.
* Degenerate cases: Γ = ∅ or finite has D⁻ = 0 (in `BD.lowerDensity`, 0/ν = 0), so (b) forces Γ
  infinite; μ = 0 violates (b) and is not sampling (F^p_φ ≠ {0} by `exists_uniform_peak`); a μ with
  infinite mass on a bounded set violates (a) and is not Carleson (§3, step (a)).
* p = 1: every lemma used is stated for 1 ≤ p < ∞ (`local_oscillation_sum` has C₂ = p·C_pt^{p−1}·C₁).
* ℓ^p versus p-th powers: only K = C^p, see Conventions.
* The lower bound does not use (a); (a) is used only for the upper inequality.

---

## 3. Claim 2, necessity. CORRECT.

(a) Let C_pk be the constant of `exists_uniform_peak`, C_L that of `lemma1_lipschitz` (r = p). For
z ∈ ℂ take f_z with F_z(z) = 1, ‖f_z‖^p ≤ C_pk^p. Then F_z ≥ 1/2 on D(z,ρ), ρ = min(1, 1/(2C_L C_pk^p)),
and ½ μ(D(z,ρ)) ≤ ∫F_z dμ ≤ K C_pk^p. Cover D(z,1) by c/ρ² such discs. This uses only the upper
inequality and no σ-finiteness, so it also disposes of measures that are infinite on bounded sets.

(b) Constants in order: K (sampling constant), C₀ = sup μ(D(z,1)).

1. ε := 1/(36 A₁ K). L = union of all light dyadic cells (countable union of Borel sets), P = ℂ∖L.
   μ(L ∩ D(w,1)) ≤ Σ_k 9·4^k·ε 8^{-k} = 18ε, so ∫F dμ|_L ≤ 18 A₁ ε ‖f‖^p ≤ ‖f‖^p/(2K) and, since
   ‖f‖^p < ∞, ‖f‖^p ≤ 2K ∫F dμ', μ' = μ|_P. (In particular P ≠ ∅.)
2. For z ∈ P the level-k cell containing z is heavy and is contained in the open disc
   D(z, √2·2^{-k}); so μ(D(z,η)) ≥ ε 8^{-k} whenever √2·2^{-k} ≤ η. Open discs are fine.
3. σ-grid with √2 σ ≤ 1/2, p_s ∈ P ∩ s for the cells meeting P (countable choice, no measurability
   needed), Γ₀ = {p_s}. For z ∈ s: |F(z) − F(p_s)| ≤ A₂ √2 σ ∫_{D(p_s,3)} F dm. The sketch (and the
   paper, p. 564) write ∫_{D(p_s,1)}; that is mathematically fine (use the gradient lemma at radius
   1/2), but the estimate available in the Lean sources has radius 3, so I use that; only the
   numerical constant c'' changes. Then, with μ'(s) ≤ μ(s) ≤ C₀,
   ∫F dμ' ≤ C₀ Σ_s F(p_s) + A₂ √2 σ ∫ F(w) μ(D(w, 3 + √2σ)) dm(w) ≤ C₀ Σ_{Γ₀} F + c'' A₂ C₀ σ ‖f‖^p.
4. σ ≤ 1/(4K c'' A₂ C₀): ‖f‖^p ≤ 4K C₀ Σ_{Γ₀} F. Here K and C₀ are fixed before σ, so the absorption
   is legitimate (this is the direction in which the paper's argument is right).
5. Γ₀ has one point per σ-cell, so it is the union of the 4 parity classes, each σ-separated;
   `plancherel_polya` gives the upper inequality, so Γ₀ is sampling in the sense of `BD.IsSampling`.
   `BD.theorem1` (necessity) gives a separated Γ ⊂ Γ₀ with D⁻(Γ) > 1/(2π); Γ ⊂ P gives (b).

Formalization caveat (not a mathematical gap). Steps 3-4, and the same step in (e), need the
*pointwise local* Lipschitz bound with the weights μ(s): Σ_s μ(s)·|F(z_s) − F(p_s)|. This is not a
black-box consequence of the three public statements named in the brief:

* `lemma1_lipschitz` has the global norm on the right; summing it over cells diverges.
* `local_oscillation_sum` is unweighted and its constant is existentially quantified after Γ and
  depends on the separation; applied to the σ-separated classes of Γ₀ it gives C(σ)·σ ~ 1/σ, and the
  trick of selecting, per unit block, the cell with the largest oscillation makes Γ depend on f.

What is needed is `local_osc_gamma_bound` (currently `private`) or an equivalent statement with a
constant depending only on (M, p). For the sufficiency half `local_oscillation_sum` is enough as is.

---

## 4. (c) Corollary, "if" direction. GAP in the sketch; conclusion CORRECT.

Correct parts: μ = χ_E dm satisfies (a) with C₀ = π. With |E ∩ D(z,R)| ≥ β for all z, the light-cell
set L (light: |E ∩ cell| < ε 8^{-k}) has |E ∩ L ∩ D(w,1)| ≤ 18ε, so with ε = β/(36 c_R) (c_R unit
discs cover a disc of radius R) the set E' = E ∩ P satisfies |E' ∩ D(z,R)| ≥ β/2 for all z, and every
z ∈ E' has |E ∩ D(z, √2·2^{-k})| ≥ ε 8^{-k}.

The gap: extracting a uniformly separated subsequence from the σ-grid selection.

* "One of its 4 parity classes" does not work: which class carries a quarter of the points depends on
  the disc, and no single class need have positive lower density.
* "Keep cells with both indices even" does not work: E' may miss all those cells. Example: E = the
  union of the σ-cells with both indices odd; E is relatively dense, and E' ⊂ E.

Fix: let Γ be a maximal σ-separated subset of E' (Zorn). Then E' ⊂ ∪_Γ D(γ,σ), so for every z
β/2 ≤ |E' ∩ D(z,R)| ≤ πσ² #(Γ ∩ D(z,R+σ)). A disc D(z,ρ), ρ ≥ 2√2(R+σ), contains at least
ρ²/(8(R+σ)²) disjoint discs of radius R+σ, so
#(Γ ∩ D(z,ρ))/ν(D(z,ρ)) ≥ β/(16 π² M (R+σ)² σ²), which exceeds 1/(2π) once σ is small. Γ is
σ-separated, Γ ⊂ P, so (b) holds and the corrected theorem gives ‖f‖^p ≲ ∫_E F dm. No factor is lost
that matters: the density of Γ tends to infinity as σ → 0.

(With the grid-form statement of §1.5 the Corollary is also immediate: for every grid of side r,
δ = β r²/(8R²) gives n(S) ≥ N²β/(8R²) for Nr ≥ 2R·const, ratio ≥ β/(8R² M r²) > 1/(2π) for r small.)

## 5. (d) Corollary, "only if" direction. CORRECT.

If ‖f‖^p ≲ ∫_E F dm then μ = χ_E dm is sampling (the upper inequality is trivial with constant 1).
Necessity gives a separated Γ with D⁻(Γ) > 1/(2π) > 0 and δ₁ = inf_Γ |E ∩ D(γ,1)| > 0. From
liminf_R inf_z #(Γ ∩ D(z,R))/ν(D(z,R)) > 0 there is R₀ with inf_z (...) > 0 at R = R₀, so every
D(z,R₀) contains some γ ∈ Γ, D(γ,1) ⊂ D(z,R₀+1), |E ∩ D(z,R₀+1)| ≥ δ₁. Nothing to add.

## 6. (e) Necessity of the printed condition (ii). CORRECT; one step completed.

Let μ be sampling with constant K, C₀ = sup μ(D(z,1)).

1. r₀ := min(1/√2, 1/(4K c A₂ C₀)) (c absolute), depending only on (K, C₀, M, p), not on the grid.
   Fix any grid G of side r ≤ r₀ (any position, any orientation).
2. δ := r²/(32 A₁ K). Light squares: μ(s) < δ; at most 16/r² squares meet a unit disc, so
   μ₂(D(w,1)) ≤ 16δ/r² and ∫F dμ₂ ≤ ‖f‖^p/(2K); hence ‖f‖^p ≤ 2K ∫F dμ₁. δ does not depend on the
   position of the grid.
3. With a_s the centre of s (|z − a_s| ≤ r/√2 ≤ 1/2): ∫F dμ₁ ≤ C₀ Σ_{heavy} F(a_s) + c A₂ C₀ r ‖f‖^p,
   so ‖f‖^p ≤ 4K C₀ Σ_Γ F, Γ = heavy centres. Γ is r-separated, so it is a sampling sequence.
4. Theorem A: D⁻(Γ) > 1/(2π), i.e. there are τ > 0 and R₁ with #(Γ ∩ D(z,R)) ≥ crit(1+τ) ν(D(z,R))
   for all z and all R ≥ R₁.
5. Discs to squares. The sketch says only "because m ≤ Δφ ≤ M"; the omitted step is an averaging over
   centres (a packing of S by disjoint discs of one radius would NOT do: it leaves ≥ 9% of the area
   uncovered). Let S be an N-block, A = Nr its side, R = R₁, S⁻ = {z : D(z,R) ⊂ S},
   S⁻⁻ = {w : D(w,R) ⊂ S⁻} (a square of side A − 4R). By Tonelli
   ∫_{S⁻} #(Γ ∩ D(z,R)) dm(z) = Σ_{γ ∈ Γ ∩ S} |D(γ,R) ∩ S⁻| ≤ πR² #(Γ ∩ S), and
   ∫_{S⁻} ν(D(z,R)) dm(z) = ∫ |D(w,R) ∩ S⁻| dν(w) ≥ πR² ν(S⁻⁻) ≥ πR² (ν(S) − 8MRA).
   Hence n(S) = #(Γ ∩ S) ≥ crit(1+τ)(1 − 8MR₁/(mNr)) ν(S) ≥ crit(1 + τ/2) ν(S) once
   N ≥ 16MR₁(1+τ)/(mτr). This holds for every N-block (sliding, hence also coarse), so
   inf_S n(S)/ν(S) > 1/(2π). This is where m ≤ Δφ ≤ M enters.

So: for every r ≤ r₀ and every grid of side r there are δ (= c r²/K, independent of the position)
and N (depending on the grid through τ and R₁) with (1). The uniformity of N in the position is not
claimed and not needed. As in §3, step 3 needs the weighted pointwise local Lipschitz estimate.

---

## 7. List of real problems found

1. (c): the extraction of a separated subsequence by parity classes or by keeping the even cells is
   wrong; replace it by a maximal σ-separated subset of E ∩ P (§4).
2. (e): the passage from disc density to the square count is omitted in the sketch; it is a short
   Tonelli averaging over disc centres (§6, step 5), with N ≳ M R₁/(m τ r) depending on the grid.
   Minor, but it has to be written (a naive packing by discs of one radius fails).
3. Formalization: the necessity half of Claim 2 and (e) require the pointwise local Lipschitz bound
   |F(w) − F(γ)| ≤ A₂|w − γ| ∫_{D(γ,3)} F dm with a constant depending only on (M,p). In the Lean
   sources this is `local_osc_gamma_bound`, which is `private`; `local_oscillation_sum` and
   `lemma1_lipschitz` do not imply the weighted sum estimate as black boxes (§3).
4. Cosmetic: in the sufficiency proof add η₁ ≤ 1/2 (hypothesis of `local_oscillation_sum`); in the
   necessity proof the formalized Lipschitz estimate has ∫ over D(p_s,3) rather than D(p_s,1) (both
   are true; only a constant changes).
5. Not an error of the claims but relevant to how the correction is presented: the printed Theorem is
   false only because the grid is existentially quantified. With "for every grid of side r" (all
   translates; N, δ may depend on the translate) the "if" direction is true for any r (Proposition R,
   §1.5, my own proof, to be re-checked), and by (e) the "only if" direction holds for all small r.
   The Corollary is then a direct consequence of the grid statement, as the paper says.

No error was found in Claim 1 (example and diagnosis), in the statement of the corrected theorem, or
in (d).
