# Guide for blueprint authors (one agent per group of modules)

You write, for each module assigned to you, (1) a blueprint document `blueprint/Mxx_Name.md` and (2) a Lean
scaffold (all statements, proofs `sorry`) that compiles. Implementation agents (cheaper models) will later
prove every `sorry` from your document alone, so the document must be **complete and detailed**: every step,
every estimate with its constant, every case distinction, every Mathlib lemma you expect to use.

Read first: `blueprint/README.md` (design, binding), `SamplingMeasures/Defs.lean` (definitions), `VENDORED.md`,
the paper — the printed PDF `literature/10.5565_PUBLMAT_42298_16.pdf` (8 pages; Read tool; PDF page N =
journal page 558 + N; the printed version is authoritative) and the TeX `literature/sampling2.tex` — and the
parts of the vendored library `BeurlingDensity/` (namespace `BD`) that you use (read the *statements* you cite;
many lemmas there are `private` and cannot be used from this project).

## Where you work

You work in your own git worktree (given in your task); run every command there. Commit your work on your
branch there (`git add <your files by name>`; `git commit`), with the message ending in the two lines

    Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>
    Claude-Session: https://claude.ai/code/session_01EGoLKwjapLJP23Xntb4gxS

Do not push. Never `git add -A` or `git add .`; never commit `literature` (a symlink) or anything under
`fixed/`. Do not edit files owned by other modules, `SamplingMeasures/Defs.lean`, `blueprint/README.md`, or
the vendored `BeurlingDensity/`, `BerndtssonOrtegaCerda/` (write proposed changes in your doc, section
"Requests"). Scratch files go in a private subdirectory of the scratchpad named after your task.

Build single files with `lake build SamplingMeasures.File` (module name). The vendored libraries and Mathlib
are prebuilt; never run `lake update` or `lake exe cache get` (the package directory is shared with other
projects). `lake env lean <file>` also works for quick checks.

## The document `Mxx_Name.md`

1. Header: paper pages; **Depends on** (module → Lean names used); **Provides** (Lean names used by others).
2. Overview: what is proved, how it differs from the paper (route changes are NOTEBOOK items).
3. Detailed proofs, numbered, one subsection per Lean declaration (or group), each starting with the Lean
   name. Write the mathematics fully: quantifiers, all constants explicit or with their dependencies, the exact
   Mathlib lemmas (verify names with `grep -rn` in `.lake/packages/mathlib/Mathlib`), measurability and
   integrability side conditions, `ℝ≥0∞` vs `ℝ` conversions. Where the paper says "easy", "clearly", do the
   computation. Split long proofs into named helper lemmas (≤ ~60 lines of Lean each, by your estimate) and
   state each helper in the scaffold.
4. **Lean statements**: a verbatim copy of your scaffold files' statements (with docstrings).
5. **NOTEBOOK candidates**: every mistake, typo, gap, unclear step, or simplification you found in your pages,
   with journal page, printed form, correction, and justification (a counterexample or a computation for
   errors). Verify each against the PDF.
6. **Requests**: anything you need from another module that is not in the README's plan.

## The scaffold

- Files as in README §3, copyright header as in `Defs.lean`, a module docstring; namespace `SM`; plain
  `import` lines (not `module`).
- Every declaration of your document: definitions implemented (not `sorry`), theorems and lemmas with
  `sorry` proofs. Statements must be **true** (mind Lean conventions: `ℝ≥0∞` arithmetic, `x / 0 = 0`,
  `Real.rpow` of `0`, junk values of `fderiv`, empty sets, `r ≤ 0`), **faithful to the printed paper** (or to
  the corrected form, with a NOTEBOOK entry), with **minimal hypotheses** (each hypothesis must be needed by
  the proof you wrote; the unused-variables linter will flag the others and statements are frozen after
  review).
- The pinned statements of README §4 use exactly the pinned names and forms. If you find a pinned statement
  false or unprovable, stop and report it (do not silently change it).
- `lake build` of your files must succeed with only `declaration uses 'sorry'` warnings (fix every other
  linter warning by changing the code, never with `set_option`).
- You may (and are encouraged to) prove short lemmas right away instead of leaving `sorry`.

## Final report (your last message)

List: files written; main declarations (name + one line); open issues; NOTEBOOK candidates (one line each);
requests to other modules; whether everything compiles (paste the last lines of the build output).
