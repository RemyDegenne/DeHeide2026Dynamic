# Comparator setup

Machine-checkable verification, with comparator (Lean's `lake comparator`, formerly
[leanprover/comparator](https://github.com/leanprover/comparator)),
that this repository proves the headline results claimed in [`formalization.yaml`](../formalization.yaml)
without having to read or trust the Lean development in `DeHeide2026Dynamic/`.

**Status.** Phase 1 (2026-12-12): every challenge is generated and compiles; none is proved yet,
and `scripts/comparator-verify.sh` has not been run.

Each challenge is one file that imports modules of LMLExplore, LML, Tau Ceti and Mathlib only (those
the project uses), no project modules and no sibling helpers.

## The trust story

For each headline theorem `DeHeide2026Dynamic.<name>` there is a challenge file `Challenge_<name>.lean` and a
config `<name>.json`; the list is `targets.txt`:

| paper result | challenge(s) |
|---|---|
| Proposition2_9 | `proposition_2_9` |
| Remark2_7 | `remark_2_7` |
| FactB_2 | `fact_B_2` |
| PropositionB_3 | `proposition_B_3` |
| Proposition3_1 | `proposition_3_1` |
| Proposition3_2 | `proposition_3_2` |
| Lemma3_4 | `lemma_3_4` |
| Example3_5 | `example_3_5` |
| Theorem3_6 | `theorem_3_6` |
| Theorem3_7 | `theorem_3_7` |
| Theorem3_10 | `theorem_3_10` |
| Theorem3_11 | `theorem_3_11` |
| Theorem3_12 | `theorem_3_12` |
| Proposition3_13 | `proposition_3_13` |
| Theorem7_1 | `theorem_7_1` |
| Theorem7_2 | `theorem_7_2` |
| Theorem7_3 | `theorem_7_3` |
| CanonicalHull | `canonical_hull` |
| Theorem4_2 | `theorem_4_2` |
| Proposition4_7 | `proposition_4_7` |
| Theorem4_8 | `theorem_4_8` |
| Corollary4_10 | `corollary_4_10` |
| Example4_11 | `example_4_11` |
| Proposition4_12 | `proposition_4_12` |
| Corollary4_13 | `corollary_4_13` |
| Proposition5_1 | `proposition_5_1` |
| Corollary6_1 | `corollary_6_1` |
| Corollary6_2 | `corollary_6_2` |
| ClosedBY | `closed_by` |
| Example6_4 | `example_6_4` |

Each challenge states the theorem with `sorry`, with every definition of the project that the
statement rests on copied verbatim from its source by
[challenge-gen](https://github.com/LeanTrustBuilders/challenge-gen); the definitions of
LMLExplore, LML, Tau Ceti and Mathlib that it uses are imported. A reader checks the *statement*
(the challenge file) by hand and lets comparator check that the project proves exactly it, with
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, the proofs replayed through the
kernel. The config also lists the lemmas the definitions use, left `sorry` in the challenge and
proved by the project, and the theorems Lean makes of the proofs inside definitions.

## Regenerating and running

`scripts/make-challenges.py` regenerates every challenge and config from `targets.txt`;
`lake build Comparator` checks that they compile; `scripts/comparator-verify.sh [--insecure]`
runs comparator on every config (see the script header for the sandbox requirements).
