# Checked Lean progress: P ⊆ NP and the NP-hardness collapse bridge (rung 65)

This submission does **not** claim P = NP or NP ⊆ P. It claims rung **65**: the exact inclusion
`PEqualNP.Library.P ⊆ PEqualNP.Library.NP` (rung 50) plus three checked bridge theorems toward
`NP ⊆ P`, all read against the pinned `PEqualNP.Defs` root of `brilliant-hq/pequalnp-proofs`
at commit `a9ad395e8fab5537a9017734c14360773f375cd8` (toolchain `leanprover/lean4:v4.36.0`,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

## Layout

The submission is a fork-compatible overlay of the reference tree: copy `lean/` over a checkout
of the pinned commit (all files keep their reference paths).

| Path | Role |
|---|---|
| `lean/PEqualNP/Outside/P_subset_NP.lean` | `theorem PEqualNP.Outside.P_subset_NP : PEqualNP.Library.P ⊆ PEqualNP.Library.NP` (new file) |
| `lean/PEqualNP/Outside/NPHard_mem_P_collapse.lean` | an NP-hard language in P gives `NP ⊆ P` (new file) |
| `lean/PEqualNP/Outside/NPComplete_mem_P_iff.lean` | for NP-complete `L`: `L ∈ P ↔ P = NP` (new file) |
| `lean/PEqualNP/Outside/NP_reduction_closed.lean` | NP is closed downward under pinned Karp reductions (new file) |
| `lean/PEqualNP/Library/**` (23 files) | every helper module the four theorems import, transitively; byte-identical to the pinned commit |
| `lean/PEqualNP/Defs/Base.lean` | the pinned definitions of machines, `P`, `NP`, `PolyTimeReducible`, `NPHard`, `NPComplete` (unchanged, for reading) |
| `evidence/checker-runs.log` | full output of the reference checker `tools/check-lean.mjs` on each target |
| `check.py` | executable consistency harness (see below) |

## Exact statements (all under the pinned definitions, no local redefinitions)

```lean
theorem PEqualNP.Outside.P_subset_NP : PEqualNP.Library.P ⊆ PEqualNP.Library.NP
theorem PEqualNP.Outside.NPHard_mem_P_collapse : ∀ L : Language Bool,
    PEqualNP.Library.NPHard L → L ∈ PEqualNP.Library.P →
    PEqualNP.Library.NP ⊆ PEqualNP.Library.P
theorem PEqualNP.Outside.NPComplete_mem_P_iff : ∀ L : Language Bool,
    PEqualNP.Library.NPComplete L →
    (L ∈ PEqualNP.Library.P ↔ PEqualNP.Library.P = PEqualNP.Library.NP)
theorem PEqualNP.Outside.NP_reduction_closed : ∀ L₁ L₂ : Language Bool,
    PEqualNP.Library.PolyTimeReducible L₁ L₂ → L₂ ∈ PEqualNP.Library.NP →
    L₁ ∈ PEqualNP.Library.NP
```

`P` is `{L | DecidableInPolyTime id L}` and `NP` is the verifier definition with a
polynomial-time decidable relation over `encodePair` and a `Polynomial ℕ` witness bound
(`Defs/Base.lean`). Machines are Mathlib's `Turing.FinTM2` with
`Turing.TM2ComputableInPolyTime`; nothing here replaces them.

## Proof ideas

* **P ⊆ NP.** Let `f` decide `L` in polynomial time. Take `R = {(x, w) | x ∈ L}` and witness
  bound `0`. `R` is decided by `fun p => f p.1`; its machine is a `filterMap` pass over the
  `Bool ⊕ Bool` pair encoding keeping only the `Sum.inl` symbols (which recovers `x`;
  `Machines.filterMap_polyTime`) composed with the decider of `f` (`L007`, polynomial-time
  composition of FinTM2 machines). The empty witness always suffices.
* **Collapse bridge.** If `L` is NP-hard and `g` decides `L` in polynomial time, then for each
  `L' ∈ NP` the hardness gives a polynomial-time reduction `r` with `x ∈ L' ↔ r x ∈ L`, so
  `g ∘ r` decides `L'`, polynomial-time again by `L007`. Hence `NP ⊆ P`.
* **NP-complete iff.** Combining the bridge with `P ⊆ NP` (`L010`) gives `P = NP` from
  `L ∈ P`; conversely `P = NP` and `L ∈ NP` give `L ∈ P`.
* **Reduction closure of NP.** (Reference `L017`.) Normalise the verifier of `L₂` (`L045`:
  accepted witnesses are short), bound the output length of the reduction by a polynomial `q`
  (`Machines.output_length_poly`), and build the verifier `(x, w) ↦ R(f x, w)` with witness
  bound `p ∘ q`; the verifier machine runs the reduction on the first component of the pair
  encoding (`Machines.cpt_first`) and composes (`Machines.cpt_comp`).

The bridge theorems are what a final `NP ⊆ P` proof would plug into: by the reference library's
Cook–Levin theorem (`PEqualNP.Library.L031 : NPComplete PEqualNP.Search.SAT`, not included here
because its helper closure exceeds the submission size limit, so not claimed), any
polynomial-time SAT decider would yield `NP ⊆ P` through `NPHard_mem_P_collapse`.

## Lean evidence

Each target was run through the unmodified reference checker, from the pinned tree plus the four
`Outside` files:

```
node tools/check-lean.mjs lean/PEqualNP/Outside/<Name>.lean <statement file> check
```

with the statement file holding exactly the statement above. All four ended with
`ACCEPTED (check)`, exit 0, axioms `[propext, Quot.sound, Classical.choice]` only, kernel
re-checking 833 to 1608 constants. The checker builds the file under the pinned toolchain and
Mathlib, re-checks every declaration the theorem rests on in the kernel, reads the statement
against the pinned library and the `PEqualNP.Defs` root only (so nothing in a submitted file can
change its meaning), and rejects `sorry` and non-standard axioms. The full logs, including the
`MANIFEST` line with the sha256 of every module each proof rests on and of every module of the
definitions root, are in `evidence/checker-runs.log`.

## What `check.py` verifies inside the verifier image

The verifier image is network-less Python without Lean, so the harness cannot rebuild Mathlib.
It instead checks from the submitted bytes:

1. each target file exists and its theorem statement equals the exact target text;
2. no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `extern` or `implemented_by` in
   any submitted Lean file, and no local redefinition of `P`, `NP`, reductions, hardness,
   completeness, polynomial-time computability or `encodePair`;
3. every `PEqualNP.*` import outside the pinned `PEqualNP.Defs` root resolves to a submitted
   file, so the helper closure is complete;
4. every helper file and `Defs/Base.lean` has the git blob SHA-1 it has at the pinned reference
   commit (byte-identical; no helper was modified);
5. for each recorded checker run: the statement file equals the target, the `ACCEPTED` line
   names the right theorem, the axioms are within the allowlist, and every `MANIFEST` sha256 in
   `rests_on` (and the one for `PEqualNP.Defs.Base`) equals the sha256 of the submitted file.

A tampered copy (one helper changed, one proof edited) makes steps 2, 4 and 5 fail. If `node`,
`lake` and `tools/check-lean.mjs` are present (a full reference checkout with the Mathlib cache),
`check.py` also reruns the real checker on all four targets.

## Reproduce

```sh
git clone https://github.com/brilliant-hq/pequalnp-proofs && cd pequalnp-proofs
git checkout a9ad395e8fab5537a9017734c14360773f375cd8
cp -r <submission>/lean/PEqualNP/Outside/*.lean lean/PEqualNP/Outside/
(cd lean && lake exe cache get)
printf '%s\n' 'PEqualNP.Library.P ⊆ PEqualNP.Library.NP' > s.txt
node tools/check-lean.mjs lean/PEqualNP/Outside/P_subset_NP.lean s.txt check
```

(and likewise for the other three statements). Expected last line: `ACCEPTED (check): ...`.

## Rung assessment

* 10/20: pinned toolchain, Mathlib and checker; statements use `PEqualNP.Library.P`/`NP` from
  the pinned `Defs` with no redefinitions or changed imports.
* 35: nontrivial checked supporting lemmas (polynomial-time machine composition, filter-map
  machines, reduction closure of NP).
* 50: `PEqualNP.Outside.P_subset_NP` is checked.
* 65: collapse-relevant checked bridge: NP-hard ∩ P ≠ ∅ ⇒ `NP ⊆ P`; NP-complete `L` is in P
  iff `P = NP`; NP closed under the pinned reductions. These are the reduction/NP-completeness
  components a final `NP ⊆ P` proof would depend on.
* 80 and above are **not** claimed: no NP-complete language is shown to be in P.
