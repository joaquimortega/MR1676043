# Referee report rv2: the corrected version of "Sampling measures"

Paper: J. Ortega-Cerdà, *Sampling measures*, Publ. Mat. 42 (1998), 559–566.

Sources read:
* the printed PDF (all 8 pages);
* `fixed/sampling_measures_fixed.tex` and its PDF, all 8 pages rendered;
* `fixed/sampling_measures_fixed_red.pdf`, all 8 pages rendered, and `fixed/sampling_measures_fixed_red.tex`;
* `fixed/sampling_measures_base.tex`, `fixed/CHANGES.md`, `fixed/make_base.py`, `fixed/make_fixed.py`;
* `NOTEBOOK.md` (N-01 to N-20) and `reviews/rv0_counterexample.md`;
* `blueprint/M05_Sufficiency.md`, `blueprint/M08_GridNecessity.md` (§0–2), `blueprint/M09_GridSufficiency.md`;
* the Lean statements of `SMChallenge.lean`, `GridSufficiency.lean`, `GridNecessity.lean`, `LocalEstimates.lean` and `Counterexample.lean`.

[OS98] is not in `literature/`, so I could not check against the source the statements about what
its proof gives.

Page references "p. N" below are to the **corrected PDF** (pages 1–8). TeX line numbers are those of
`fixed/sampling_measures_fixed.tex`.

## 0. Verdict

**Errors: none. Gaps: none.** The corrected Theorem is correct and so is the counterexample. Every
inequality of the new text checks: the third inequality of the Lemma, the necessity of
`μ(D(z,1)) ≤ C`, the disks-to-squares step, the Claim and the new proof of sufficiency. Each has
enough detail for a reader of the journal, up to the minor points listed in §3. The bound `4σr`
is right; Lean's `12σr` is only a cruder count. The remarks on p. 3 (small `r`, multiples of `N`,
the strip) and the Corollary are true for the Theorem as now stated.

Every NOTEBOOK entry of kind E, G or T is handled (§2). The changes are close to minimal, and the
red version marks exactly the changes. The main remaining points are minor:
* a typo introduced by the correction ("Janson , Peetre", F-1);
* the explanatory sentence after the Lemma, which is partly misleading (F-2): "$f$ may vanish on
  $[z,w]$" is no obstruction, and a short derivation of the third inequality from the second one
  (by dilation, checked by hand only) is available;
* σ appears to be fixed after `S` is chosen in the sufficiency proof (F-5); its value does not in
  fact depend on `S`;
* two places where the text should say "every position of the grid" / "a corner at any vertex"
  (F-3, F-8);
* the parenthetical about the converse implication points to an example that does not discuss
  `μ₁*` (F-6);
* bookkeeping: CHANGES item 28 is missing the tag N-19, and the first-page note is inaccurate
  (F-12, F-13).

## 1. Verification of the new mathematics

Notation: `ν = Δφ dm`, `F = |f|^p e^{-pφ}`, `crit = 1/(2π)`. "Lean" means that the statement is
backed by a proved theorem of the formalization. "Hand" means that I checked it only by hand,
because the Lean route differs or the statement is not formalized.

| # | Item (corrected PDF) | Check | Status |
|---|---|---|---|
| 1 | Theorem, grid form (p. 3) | `∃ r ∀ grid ∃ N, δ` with (1); `N > 0` is forced by (1) | Lean `sampling_measure_iff_grid` (axis-parallel translates, blocks with a corner at any vertex) |
| 2 | "Moreover" (p. 3) | `∃ r₀ ∀ r ≤ r₀ ∃ δ ∀ position ∃ N` | Lean `densityCondition_of_isSamplingMeasure` |
| 3 | Example: `μ(D(z,1)) ≤ 9` | an open disk of radius 1 meets at most 3 columns and 3 rows of the half-open unit squares; one atom per square | Lean `cexMeasure_ball_le` (`⟨9, …⟩`) |
| 4 | Example: ratio `1/4` | `δ = N = 1`: every square is heavy (mass exactly 1, the atoms are interior), `∫_S Δφ = 4` | Lean `densityCondition_cexMeasure` |
| 5 | Example: density `≤ 1/8` | one pair per rectangle `[2a,2a+2)×[k,k+1)` of area 2; the two atoms are at distance `ε_{2a,k}+ε_{2a+1,k} → 0`; so `≤ 1/2` point per unit area against `Δφ = 4`, i.e. `1/8 < 1/(2π) ≈ 0.159` | Lean `not_isSamplingSeq_cexSet` |
| 6 | Lemma, third inequality (p. 4) | true for `|z−w| ≤ 1/2`, disk centred at `z`, constant `K(M,p)`; it also follows from the second inequality by dilation, see F-2 | Lean `lemma_lipschitz` (exact match). The dilation derivation of F-2 is hand only (Lean derives `lemma_grad` from `lemma_lipschitz`, the other way round). The local form of the first two inequalities in [OS98] is not checkable here (source absent) |
| 7 | Necessity of `μ(D(z,1)) ≤ C` (p. 5) | fix `ε ≤ min(1/2, 1/(2c))`; the third inequality gives `F_n ≥ 1 − cε ≥ 1/2` on `D(z_n, ε)`; covering of `D(z,1)` by disks of radius `ε` | Lean `measure_ball_le_of_carleson` |
| 8 | `O(δ/r²)` (p. 5) | at most `16/r²` squares meet a unit disk, so `μ₂(D(z,1)) ≤ 16δ/r²` | Lean (N-11) |
| 9 | `πR² n(S) ≥ (1+τ)/(2π) πR² ∫_{S'}Δφ` (p. 6) | Tonelli over `S⁻ = {z : D(z,R) ⊂ S}`: `∫_{S⁻} #(Γ∩D(z,R)) dz ≤ πR² #(Γ∩S) = πR² n(S)`, and `∫_{S⁻} ν(D(z,R)) dz ≥ πR² ν(S')`, where `S' = {w : D(w,R) ⊂ S⁻}` has side `Nr − 4R` | Lean M08 §2.2 |
| 10 | `∫_{S'}Δφ ≥ (1 − 8MR/(mNr)) ∫_SΔφ` | `ν(S∖S') ≤ M((Nr)² − (Nr−4R)²) ≤ 8MRNr ≤ (8MR/(mNr)) ν(S)`, using `ν(S) ≥ m(Nr)²`; trivially true if `Nr < 4R` | Lean M08 §2.3 |
| 11 | Claim and its proof (p. 6) | Theorem A (sufficiency) gives `K`; oscillation `≲ η Σ_γ ∫_{D(γ,1)} F ≲ η ∫F` (bounded overlap); `η` does not depend on `f`; `q_γ` is a minimiser on the closed disk; the disks are disjoint | Lean `isSamplingMeasure_of_concentration` (M05; it uses (3.4) of [OS98] where the paper uses the third inequality: same estimate) |
| 12 | `A_ℓ`, positive outer measure (p. 7) | `ℓ ≥ max(N_t, 1/δ_t, 1/τ_t)` gives `N_t ∣ ℓ!`; an `ℓ!`-block is a union of `N_t`-blocks; lowering `δ` adds heavy squares; countable subadditivity of the outer measure | Lean `goodSet`, `exists_volume_goodSet_pos` |
| 13 | `μ(L ∩ D(z,1)) ≤ 18ε` | `(2^{j+1}+1)² ≤ 9·4^j` for `j ≥ 0`; `Σ_j 9·4^j ε 8^{-j} = 18ε`; a point of `P` lies in a heavy dyadic square of every level, contained in `D(z, √2·2^{-j})` | Lean (Profile) |
| 14 | `γ(s) ∈ S⁺`; fibres of size `≤ 4`, and `≤ 1` away from the lines | `S_t ⊂ [jr,(j+kN+1)r)²`, `σ < r/2`; an open disk of radius `σ < r/2` meets at most 2 columns and 2 rows, and only one if its centre is at distance `≥ σ` from every line (half-open squares) | Lean (`K+3` version) |
| 15 | **`4σr`** | for fixed `γ = x+iy`, the map `t₁ ↦ x − t₁ mod r` is measure-preserving from `[0,r)` onto `ℝ/rℤ`, so `|{t₁ : dist(x−t₁, rℤ) < σ}| = 2σ` (needs `2σ ≤ r`); same for `t₂`; the union has measure `4σr − 4σ² ≤ 4σr`. **Right.** Lean's `12σr` comes from a crude 3-interval count | Hand (Lean: `12σr`) |
| 16 | Markov `48σr/τ` | `|{g > (τ/12)X}| ≤ 4σrX/((τ/12)X)`; if `X = 0` the set is empty; outer measure `a > 48σr/τ` gives `t ∈ A_ℓ` outside it | Lean (`144σr/τ`) |
| 17 | `(1+τ)/(1+τ/4)` and `|S⁺∖S_t| ≤ 8/(kN+4) |S⁺|` | `(8kN+16)/(kN+4)² ≤ 8/(kN+4)`; `(1+τ/4)² < 1+τ` for `τ < 8`, so `(1+τ)/(1+τ/4)·(1 − 8M/(m(kN+4))) ≥ 1+τ/4` for `k ≥ k₀(M/m, τ)` | Hand (Lean: `K+3`, factor `6M/(mP)`) |
| 18 | `S⁺` to disks, `(1+τ/8)/(2π)` | tiles `(kN+4)r([a,a+1)×[b,b+1))` meeting `D(z, R−d)`, `d = √2(kN+4)r`, lie in `D(z,R)`; annulus `ν ≤ 2πMRd ≤ (2Md/(mR)) ν(D(z,R))`; `(1+τ/4)(1−2Md/(mR)) ≥ 1+τ/8` for `R` large | Hand (Lean: `(1+τ/2)(1−τ/8)`) |
| 19 | Remark: side `r/k` (p. 3) | each grid of side `r/k` subdivides a grid of side `r`; a square of mass `≥ δ` has a subsquare of mass `≥ δ/k²`; `N'` a large multiple of `kN` absorbs the boundary layer (uses `m ≤ Δφ ≤ M`) | Hand (N-14, not formalized) |
| 20 | Remark: multiples of `N` | a `qN`-block is a union of `q²` `N`-blocks; `n` and `ν` are additive | Lean `blockDensity_mul` |
| 21 | Strip remark (p. 3) | from the grid form: by "Moreover" (1) holds for every grid of side `r ≤ r₀`; erasing a strip of width `w` loses `O(qN(w/r+1))` heavy squares in a `qN`-block, which is `o(ν(S)/r²)` as `q → ∞` | Lean via the sequence form (`isSamplingMeasure_restrict_compl_strip`); by hand from the grid form |
| 22 | Corollary, "direct consequence" (p. 4) | N-15 argument: `r = min(1, β/(M(2R+1)²))`, `N = ⌈2R/r⌉`, `δ = β/(2N²)`, giving ratio `≥ 1/2` for every grid of side `r`; conversely, (1) for one grid gives relative density | Lean `corollary_JPR` |

On the step the task singled out (`4σr` versus `12σr`): the corrected text is right and sharper
than the formalization. The other places where the corrected text differs from the Lean route (M09)
are:
* the symmetric `S⁺` with `kN+4` little squares per side, where Lean uses an asymmetric `K+3`;
* the final constant `1 + τ/8`, where Lean has `(1+τ/2)(1−τ/8)`;
* the use of the third inequality in the Claim, where Lean uses `oscillation_sum`.

All of these are equivalent routes and I found no step that is wrong. The order in which the
constants are chosen is correct: `r`, then `A_ℓ` (giving `N, δ, τ, a`), then `ε`, `L`, `P`, then
`σ` (depending on `r, τ, a`), `Γ`, then `k` (depending on `M/m, τ`), then `R`. Only the vertex `t`
depends on the square `S`. The text does not say this explicitly; see F-5.

## 2. NOTEBOOK coverage and CHANGES.md

| Entry | Kind | Handled in the corrected version | Change(s) |
|---|---|---|---|
| N-01 | E | Theorem changed to "every grid"; example added; false converse removed | 4–6, 8, 23, 25, 26, 28 |
| N-02 | E (fix) | grid form plus "Moreover"; new proof of sufficiency (Claim, `A_ℓ`, averaging) | 4–7, 28 |
| N-04 | G | third inequality added to the Lemma; p. 5 refers to it | 14, 15, 24 |
| N-07 | G | `ε` fixed first, covering, uniform constant, third inequality, `> 1/2` | 16, 17, 19–21 |
| N-08 | T | `‖f_n‖_{φ,p}` | 18 |
| N-10 | T | `δ ≤ μ₁(s) ≤ C` | 27 |
| N-17 | T | Janson, Peetre and Rochberg; Logvinenko and Sereda | 12 (with a new typo, F-1), 13 |
| N-19 | G | disks to squares by averaging over the centres (p. 6) | 28 (**not tagged N-19**, F-12) |
| N-05, N-06, N-11, N-13, N-14, N-16 | C | handled | 2, 22, 3, 9–10, 11 |
| N-03 | C | remark after the Lemma | 15 |
| N-09, N-12, N-15, N-18, N-20 | C/S | not applied; not needed. N-12: the printed disk is already centred at `z`. N-18: the strip remark is true for the corrected Theorem. N-20: the simplification is not applied, as the minimal-change policy requires | — |

Every item of `CHANGES.md` corresponds to a NOTEBOOK entry, except item 1 (the first-page note,
which is editorial). Every change is mathematically correct. Two changes have problems: item 12
introduces a stray space (F-1), and item 28 is incompletely tagged (F-12).

**Minimality.** The changes are essentially minimal:
* the new proof of sufficiency (about 1 page) is unavoidable, because the printed argument is wrong
  and has no local repair;
* the C-level insertions are short: "(where Δ is the usual Laplacian)", "(half-open)" and the
  remark after the Lemma;
* one change is unnecessary but harmless: item 6, "from the original grid" → "from the grid", while
  "of the original grid" is kept in the definition of `n(S)` (line 155).

The remark after the Lemma could be shorter and should be reworded (F-2).

**Base text and print.** I compared the words of the print with `sampling_measures_base.pdf`
(`pdftotext`, dehyphenated). The only differences are running heads, hyphenation and the layout
of the address and dates; there are no differences in the prose. Punctuation was not compared by
this check. One punctuation difference seen on the rendered pages: the abstract of the print ends
with "Paley-Wiener space." and the base and corrected versions lack the period (F-15).

**Red version.** I stripped the markup of `sampling_measures_fixed_red.tex`. Keeping the
insertions gives exactly `sampling_measures_fixed.tex`. Keeping the deletions gives
`sampling_measures_base.tex`, except for the three in-formula changes, where only the new formula is
shown (F-14), and the first-page note. So the red version marks exactly the changes.

## 3. Findings

The replacement texts proposed in F-2 (the dilation derivation), F-3 (rotated grids) and F-4 (the
shifted grid) contain statements that I checked by hand only; they are not formalized. The claim in
F-6 is already in NOTEBOOK N-01 and in `reviews/rv0_counterexample.md` §1.3.

### F-1. Typo introduced by change 12: "Janson , Peetre"
* **Location:** p. 3, paragraph "As a corollary of this theorem…", last line; TeX line 217. In the
  PDF the comma starts a line.
* **Severity:** minor.
* **Problem:** the replacement keeps the space before "and Peetre". The red version shows it too
  ("Janson ~~and Peetre~~, Peetre and Rochberg").
* **Replacement:** the TeX line becomes

```latex
in the Bergman space \cite{Luecking81}  and by Janson, Peetre and Rochberg in the
```

  In `make_fixed.py`, change 12 should replace `" and Peetre"` (with the leading space) by
  `", Peetre and Rochberg"`.

### F-2. The remark after the Lemma is partly misleading; the third inequality follows from the second one
* **Location:** p. 4, the paragraph after the Lemma ("The constants depend only on M and p…"); TeX
  lines 263–267.
* **Severity:** minor.
* **Problem:** the paragraph says the third inequality "does not follow from the second one by
  integration along the segment `[z,w]`, since the disks `D(ζ,1)`, `ζ ∈ [z,w]`, are not contained
  in `D(z,1)` and `f` may vanish on `[z,w]`". The first reason is literally true: direct
  integration gives `D(z,3/2)`. The second is no obstruction: `f ≢ 0` has finitely many zeros on
  the segment, `F` is continuous, and a continuous function that is `C¹` off finitely many points
  of a segment, with bounded derivative, is Lipschitz there.
* **The second inequality does give the third, at radius 1.** The constants depend only on (an
  upper bound) `M` and `p`. Apply the second inequality to `f(·/2) ∈ F^p_{φ(·/2)}`, whose weight
  has `Δ[φ(·/2)] = ¼(Δφ)(·/2) < M`. This gives `|∇F(ζ)| ≤ 8c ∫_{D(ζ,1/2)} F`. Moreover
  `D(ζ,1/2) ⊂ D(z,1)` for `ζ ∈ [z,w]`, `|z−w| ≤ 1/2`.
* **Why it matters:** this makes the third inequality, now used four times, self-contained.
  Otherwise it rests on "follows from the same proof" in [OS98], which states a different
  inequality and which I could not consult. Lean backs the inequality itself (`lemma_lipschitz`).
* **Caveats for the dilation derivation.** It is hand only: Lean goes the other way and derives
  `lemma_grad` from `lemma_lipschitz`. The integration along `[z,w]` needs `F` differentiable off
  the zeros of `f`, i.e. `φ ∈ C¹`. This holds because `Δφ` is bounded (`φ ∈ C^{1,α}`), but N-03
  flags the differentiability of `φ` as a subtlety.
* **Recommended fix (conservative):** delete "and $f$ may vanish on $[z,w]$" from line 267.
* **Optional alternative:** replace the last sentence of the paragraph by the dilation argument:

```latex
The third inequality follows from the second one: applied to $f(\cdot/2)$ and
$\phi(\cdot/2)$, whose Laplacian is bounded by $M/4$, the second inequality gives
$|\nabla(|f|^pe^{-p\phi})(\zeta)|\lesssim\int_{D(\zeta,1/2)}|f|^pe^{-p\phi}\,dm$, and
$D(\zeta,1/2)\subset D(z,1)$ for $\zeta$ in the segment $[z,w]$; we integrate along
$[z,w]$, on which $f$ has only finitely many zeros.
```

  This makes the paragraph self-contained, at the price of the caveat above.

### F-3. "Every grid" and "all squares S made out of N² little squares" should be made explicit
* **Location:**
  * p. 2, last paragraph ("We split the plane into a grid of (half-open) squares…"), TeX lines
    151–153;
  * p. 3, Theorem, second bullet, TeX lines 164–173.
* **Severity:** minor.
* **Problem 1: blocks.** The new proof of sufficiency uses blocks `S` with a corner at **any**
  vertex of the grid (the sliding-block reading of N-13). The inner square `S` of a tile `S⁺` with
  vertices in `(kN+4)rℤ²` has its corner offset by `2r`, so it is not a block of the coarse grid of
  side `Nr`. The Lean definition (`bigSquare r z₀ N j k`, all `j, k`) is the sliding one. N-13 was
  incorporated only half ("half-open"). The coarse reading gives an equivalent condition after
  changing `N` (N-13), but the proof as written needs the sliding one.
* **Problem 2: orientation.** "Every grid" is formalized as every *translate* of the axis-parallel
  grid. The statement is also true if rotated grids are included: the necessity proof is rotation
  invariant, and sufficiency uses only translates. Saying "in any position" aligns the text with
  the formal statement and with the "Moreover".
* **Replacement** (line 153):

```latex
squares of size $r$ forming a big square $S$ of side length $Nr$ (the corner of $S$ may be
any vertex of the grid).
```

  and in the Theorem (line 164):

```latex
There is an $r>0$ such that for every grid made out of squares of side-length $r$ (in any
position) there are
```

### F-4. The example should name the pairs, and could show a grid that fails
* **Location:** p. 3, paragraph "It is essential that (1) holds…"; TeX lines 184–187.
* **Severity:** minor (clarity).
* **Problem:** "each pair of atoms placed near the lines `x = 2a+1`" is not defined, and the reason
  why a separated subsequence keeps at most one atom of a pair (their distance tends to `0`) is
  left implicit. The example also does not show what goes wrong for another grid of side 1, which
  would illustrate the corrected statement in one sentence.
* **I checked the added claim.** For the grid with a vertex at `1/2`, both atoms of each pair lie
  in `[2a+1/2, 2a+3/2) × [k,k+1)`, because `ε ≤ 1/4`. The squares therefore have mass `2` or `0`,
  alternately by column. For `N = 1` the infimum is `0`; for `N ≥ 2`, a block starting at an empty
  column has `n(S) ≤ N⌊N/2⌋`, so the ratio is `≤ 1/8`. Hence (1) fails for every `N` and `δ`.
* **Replacement** for "But a uniformly separated … not a sampling measure.":

```latex
But the atoms in $[2a,2a+1)\times[k,k+1)$ and $[2a+1,2a+2)\times[k,k+1)$ are at distance
$\varepsilon_{2a,k}+\varepsilon_{2a+1,k}\to0$, so a uniformly separated subsequence of the
support of $\mu$ contains, far away, at most one of them; its lower density is at most
$1/8<1/(2\pi)$, and by Theorem~A the measure $\mu$ is not a sampling measure. (For the grid
of side $1$ with a vertex at $1/2$ both atoms of each pair lie in the same square, and
\eqref{star} fails for every $N$ and $\delta$.)
```

### F-5. In the sufficiency proof, σ appears to be fixed after S
* **Location:** p. 7, paragraph "Let `0<σ<r/2`, to be fixed later…"; TeX lines 428–443.
* **Severity:** minor. The mathematics is right.
* **Problem:** `Γ` is built from `σ` at the start of the paragraph. `σ` is then "fixed" (by
  `48σr/τ < a`) in the middle of the argument for a given square `S`. A reader may wonder whether
  `σ`, and hence `Γ`, depends on `S`. That would be fatal, and it is exactly the kind of
  dependence of constants that caused N-01. The condition does not involve `S`, but the text
  should say so. Similarly, "if `σ` is small" in the second sentence becomes unnecessary.
* **Replacement** (line 428):

```latex
Fix $\sigma$ with $0<\sigma<r/2$ and $48\sigma r/\tau<a$ (it depends only on $r$, $\tau$ and
$a$, not on the squares below), and let $\Gamma$ be a maximal $\sigma$-separated subset
```

  At line 430, "is larger than $1/(2\pi)$ if $\sigma$ is small." becomes "is larger than
  $1/(2\pi)$."

  At lines 442–443, "We fix $\sigma$ with $48\sigma r/\tau<a$; then there is $t\in A_\ell$" becomes

```latex
Since $48\sigma r/\tau<a$, there is $t\in A_\ell$ (depending on $S$)
```

### F-6. The parenthetical on the converse implication points to an example that does not mention `μ₁*`
* **Location:** p. 6, first paragraph, "(The converse implication cannot be proved in the same way,
  … see the example after the theorem.)"; TeX lines 363–364.
* **Severity:** minor (clarity).
* **Problem:** the example after the Theorem shows only that (1) for one grid is not sufficient. It
  says nothing about `μ₁*`. In fact the example shows that the converse is **false** at every scale
  `r = 1/L`.
* **I checked the added claim.** With vertex `0`, side `1/L` and `δ ≤ 1`, each little square
  contains at most one atom, because the line `x = 2a+1` is a grid line. So `μ₁ = μ`, and `μ₁*` is
  the sum of unit masses at the centres of the squares that contain an atom. These centres are
  `1/L`-separated with one point per unit area, so their density ratio is `1/4 > 1/(2π)`. By
  Theorem A, `μ₁*` is sampling, and `μ₁ = μ` is not.
* **Replacement:**

```latex
(The converse implication cannot be proved in the same way, because the constant of the
sampling measure $\mu_1^*$ depends on $r$. It is in fact false: in the example after the
theorem, for the grids of side $1/L$, $L=1,2,\dots$, with a vertex at $0$ and $\delta\le1$,
we have $\mu_1=\mu$, which is not sampling, while $\mu_1^*$ is sampling by Theorem~A.)
```

### F-7. End of the necessity proof: δ depends on r too; the integration is compressed
* **Location:** p. 6, paragraph "Finally, since for any little square…"; TeX lines 372–379.
* **Severity:** minor.
* **Problem 1:** "Since $r$ and $\delta$ only had to be small with respect to $C$, $M$, $p$ and the
  constant of the sampling measure $\mu$" is inaccurate. `δ` had to be small with respect to `r`
  ("δ very small (with respect to r)", p. 5); NOTEBOOK N-20 gives `δ = c r²`. The conclusion,
  that `δ` is independent of the position, is right.
* **Problem 2:** "Integrating this inequality over the centers…" hides two Tonelli computations
  (§1, row 9). They are correct and recoverable, but one parenthesis would help the reader.
* **Replacement:**

```latex
Integrating this inequality over the set of centers $z$ of the disks $D(z,R)\subset S$
(a point of $S$ lies in $D(z,R)$ for a set of such $z$ of area at most $\pi R^2$, and a
point of $S'$ for a set of area exactly $\pi R^2$) we get
```

  and

```latex
Since $r$ only had to be small with respect to $C$, $M$, $p$ and the constant of the
sampling measure $\mu$, and $\delta$ with respect to these and $r$, this proves
```

### F-8. The "spread out" remark is incomplete after the correction
* **Location:** p. 3, paragraph "Note that condition (1) controls…", last sentence; TeX lines
  205–207.
* **Severity:** minor (consistency).
* **Problem:** "In our case this is achieved by disregarding all little squares with small
  contribution of mass in the definition of `n(S)`." The counterexample shows that the threshold
  alone does not force `μ` to be spread out. Two unit atoms at distance `→ 0` on either side of a
  grid line are both "heavy". Spreading is forced by the threshold **and** by asking (1) for every
  position of the grid. The strip statement in the same paragraph is correct for the corrected
  Theorem (§1, row 21).
* **Replacement:**

```latex
In our case this is achieved by disregarding all little squares with small contribution of
mass in the definition of $n(S)$, and by asking \eqref{star} for every position of the grid.
```

### F-9. Necessity of `μ(D(z,1)) ≤ C`: the order "fixed ε … if ε is small enough"
* **Location:** p. 5, first paragraph; TeX lines 290–299.
* **Severity:** minor (wording).
* **Problem:** `ε` is fixed at the start and only later required to be "small enough". The logic is
  fine, but the dependence (on `M`, `p` and the uniform bound for `‖f_n‖`, not on `n`) should be
  visible.
* **Replacement:** at line 290, "for a fixed $\varepsilon>0$ (a disk…" becomes

```latex
for a fixed small $\varepsilon>0$, chosen below (a disk
```

  and at line 298, "if $\varepsilon$ is small enough the function" becomes

```latex
if $\varepsilon$ is small enough (depending only on $M$, $p$ and the bound for
$\|f_n\|_{\phi,p}$) the function
```

### F-10. Sufficiency: "ε small enough (depending on r and δ)"
* **Location:** p. 7, paragraph "Let `L` be the union of the dyadic squares…"; TeX lines 422–424.
* **Severity:** minor (clarity).
* **Problem:** the reason why a heavy square meets `P` is left to the reader. It is one line:
  cover the square by boundedly many unit disks.
* **Replacement:**

```latex
If $18c_r\varepsilon<\delta$, where $c_r$ is the number of disks of radius $1$ needed to
cover a square of side $r$, then $\mu(s\cap L)<\delta$ for every square $s$ of side $r$, so
every little square $s$ of any grid $G_t$ with $\mu(s)\ge\delta$ meets $P=\C\setminus L$.
```

### F-11. Sufficiency, last sentences: second use of `m ≤ Δφ ≤ M`; notation
* **Location:** p. 7, the paragraphs "It remains to find…" and "Since `m≤Δφ≤M`…"; TeX lines 407–455.
* **Severity:** minor.
* **Problem 1:** the passage from `D(z, R − √2(kN+4)r)` to `D(z,R)` uses `m ≤ Δφ ≤ M` again (the
  annulus has relative `ν`-mass `≤ 2√2M(kN+4)r/(mR)`). This is not said. Suggested insertion
  before "for $R$ large": "(again because $m\le\Delta\phi\le M$)".
* **Problem 2:** "$n(S)$ increases when $\delta$ decreases" (line 410) should read "$n(S)$ does not
  decrease when $\delta$ decreases".
* **Problem 3 (optional):** several letters change meaning. `N` and `δ` are redefined as `ℓ!` and
  `1/ℓ` (this is announced, so acceptable). `k` is an index in the example, the divisor in "side
  `r/k`" and the multiplier `kN` here. `j` is an index in the example and the dyadic level here. No
  change is needed for correctness.

### F-12. CHANGES.md: item 28 does not cite N-19 (a G entry)
* **Location:** `fixed/CHANGES.md` item 28 and the tag of the corresponding change in
  `make_fixed.py`.
* **Severity:** minor (bookkeeping).
* **Problem:** item 28 ("End of the proof of necessity (from disks to squares), and a new proof of
  sufficiency") is where N-19 (G) is handled, and it implements the order of constants of N-20. It
  is tagged only "N-01, N-02", so N-19 cannot be traced from CHANGES.md.
* **Replacement:** tag item 28 "**N-01, N-02, N-19, N-20.**", or split it into "N-19, N-20: end of
  the proof of necessity" and "N-01, N-02: new proof of sufficiency".

### F-13. First-page note: inaccurate, and the URL is unchecked
* **Location:** p. 1, second footnote; TeX line 30.
* **Severity:** minor.
* **Problem:** the note says the changes "are listed in the notebook". The list of changes is
  `fixed/CHANGES.md`; `NOTEBOOK.md` explains the errata. The repository has no git remote
  configured locally, so I did not and could not check the URL `github.com/joaquimortega/MR1676043`.
  The author should confirm that it exists and is public before distribution.
* **Replacement:**

```latex
\thanks{This corrected version (2026) incorporates the corrections found while formalizing
the paper in Lean; the errata are explained in \texttt{NOTEBOOK.md} and the changes are
listed in \texttt{fixed/CHANGES.md} of \texttt{github.com/joaquimortega/MR1676043}.}
```

### F-14. Red version: the three in-formula changes do not show the printed formula
* **Location:** `sampling_measures_fixed_red.pdf`: p. 5, first paragraph (`‖f_n‖_{φ,p}`); p. 5,
  display (`O(δ/r²)`); p. 6, "Finally…" (`δ ≤ μ₁(s) ≤ C`).
* **Severity:** minor.
* **Problem:** only the new formula is shown in red, so a reader of the red version cannot see what
  was changed (N-08, N-11, N-10). Everything else is marked exactly: §2, "Red version".
* **Replacement:** in `make_fixed.py`, use `kind="text"` for these three changes, which gives for
  example

```latex
\DIFdel{$\|f_n\|_{p,\phi}$}\DIFadd{$\|f_n\|_{\phi,p}$}
```

  and similarly `\DIFdel{$\order(\delta)$}\DIFadd{$\order(\delta/r^2)$}`, inside the `split`
  environment if needed. If `\sout` in math mode is a problem, write
  `{\color{red}[$\order(\delta)$ $\to$ $\order(\delta/r^2)$]}`.

### F-15. Abstract: final period missing (base text)
* **Location:** p. 1, abstract; TeX line 43 (and the base text).
* **Severity:** minor.
* **Problem:** the print ends the abstract with "the Paley-Wiener space." The author's TeX, and
  hence the base and corrected versions, lack the period. The base is meant to be aligned with the
  print.
* **Replacement:** `the Paley-Wiener space.` (in `make_base.py`, so that it is not marked in red).

### F-16. Page layout (cosmetic)
* **Location:** corrected PDF p. 5; red PDF pp. 1 and 6.
* **Severity:** minor (cosmetic).
* **Problem:** in the corrected PDF, p. 5 is stretched (`Underfull \vbox (badness 10000)` on
  p. 5): the displays on p. 5 are widely spaced. The last baselines of pp. 2–7 are at the same
  height (`pdftotext -bbox`). The red PDF
  has `Overfull \vbox (1.7pt)` on p. 1 and `Underfull \vbox (badness 2261)` on p. 6. There are no
  overfull lines and no undefined references; `(1)` and `(2)` resolve correctly.
* **Replacement (optional):** add `\raggedbottom` to the preamble of the corrected version.

## 4. Consistency of the remaining text with the corrected Theorem

* **p. 3, side `r/k`.** True (§1, row 19). The original "an arbitrary small `r`" was ambiguous; the
  new wording is correct and consistent with the "Moreover".
* **p. 3, multiples of `N`.** True (§1, row 20). The NOTEBOOK example (N-16: `N = 2` gives
  `3/16 > 1/(2π)`, `N = 3` gives `5/36 < 1/(2π)`) confirms that "any bigger `N`" was false.
* **p. 3, strip.** True, and it follows from the corrected Theorem (§1, row 21).
* **p. 4, the Corollary.** It is a direct consequence of the corrected Theorem (§1, row 22).
  Keeping "measurable" (N-15, C) is harmless.
* **p. 4, Lemma.** Its first two inequalities are unchanged. Their local form still rests on "the
  proof given there [OS98]". This is the same status as in the print; I could not check it against
  [OS98], which is absent. Lean proves all three.
* **Introduction (pp. 1–2), the Bergman and Paley–Wiener analogues.** These are stated without
  proof. They must now be understood in the corrected (every grid) form. The text does not state
  them precisely, so no change is needed.
* **Theorem A and the normalisation** (`Δ` the usual Laplacian, density `1/(2π)`). Consistent
  with N-06.

## 5. Summary list

* Errors: none.
* Gaps: none.
* Minor:
  * F-1: typo "Janson , Peetre";
  * F-2: the remark after the Lemma is partly misleading; delete "and $f$ may vanish on $[z,w]$"
    (optionally: the third inequality follows from the second by dilation, hand only);
  * F-3: "every position" and "corner at any vertex" should be stated;
  * F-4: the example's pairs are undefined; the shifted grid could be added;
  * F-5: σ appears to be fixed after S;
  * F-6: the converse parenthetical points to an example that does not discuss `μ₁*`;
  * F-7: δ depends on r; the integration is compressed;
  * F-8: the spread-out remark is incomplete;
  * F-9: wording of the choice of ε;
  * F-10: the covering behind ε in the sufficiency proof is left to the reader;
  * F-11: second use of `m ≤ Δφ ≤ M`, "increases", notation;
  * F-12: CHANGES item 28 is missing N-19;
  * F-13: the first-page note is inaccurate and the URL is unchecked;
  * F-14: the red version hides three printed formulas;
  * F-15: the abstract's period;
  * F-16: page layout.

Verdict: the corrected version is mathematically correct and complete at the level of the paper.
It can be released after the typo F-1 is fixed. F-2, F-5 and F-6 are recommended, and the rest are
optional.
