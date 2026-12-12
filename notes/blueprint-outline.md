# Blueprint outline

The contract between the blueprint chapters and the Lean files: every result, its label, its Lean
name and file, its proof route, and what LMLExplore already provides. Written before any blueprint
or Lean (2026-12-12), on LMLExplore `b3bb02f`.

## Source and scope

- **[dH26]** R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1, in `source/`. Numbering: one
  counter per section shared by all environments (Definitions 2.1–2.8, Proposition 2.9;
  Propositions 3.1–3.2, Remark 3.3, Lemma 3.4, Example 3.5, Theorems 3.6–3.7, Remarks 3.8–3.9,
  Theorems 3.10–3.12, Proposition 3.13; Definition 4.1, Theorem 4.2, Remark 4.3, Definition 4.4,
  Remarks 4.5–4.6, Proposition 4.7, Theorem 4.8, Remark 4.9, Corollary 4.10, Example 4.11,
  Proposition 4.12, Corollary 4.13; Proposition 5.1; Corollaries 6.1–6.2; Theorems 7.1–7.3;
  appendix B: Theorem B.1, Fact B.2, Proposition B.3).
- **Scope** (the user's rule for paper projects): the main text, and the appendix facts that the
  main text states: Fact B.2 and the normalization remark after Definition 2.7, Proposition B.3,
  the persistent closed BY of §6.3 (construction in Appendix B.4), the canonical-hull properties of
  §7.4 (proof in Appendix B.3). Remarks are not formalized; the finite canonical-hull example of
  Appendix B.1 is not either.
- **Already in LMLExplore** (`EValues/MultipleTesting/DynamicEClosure.lean`, `[dH26]`):
  Definitions 2.1–2.5 and 2.7, Lemma 3.4, Theorems 3.6–3.7 and 3.10–3.12, Proposition 3.13,
  Remark 3.8, Theorems 7.1–7.2, for general losses `f : Finset ι → Finset ι → ℝ≥0∞`. Their headline
  statements here are the paper's (FDP, or bounded monotone local losses), derived in one or two
  lines. LMLRoadmaps EValues Layer 8.1 covers exactly that part; the rest of the paper is new.

## Modelling

LMLExplore's formalization is the model: hypotheses indexed by a type `ι` with nulls
`H : ι → Set (Measure Ω)`; `I : ℕ → Finset ι` the arrived hypotheses, nondecreasing; a filtration
`ℱ : Filtration ℕ mΩ`; intersection collections `E : Finset ι → ℕ → Ω → ℝ≥0∞`, with `E ∅` the
bookkeeping value; candidate family processes `C : ℕ → Ω → Set (Finset ι)`; the loss `fdp N R`;
`dynamicEClosure f α E I`, `ControlsStoppedLoss`, `ControlsSupLoss`, `IsDynamicECollection`,
`IsFutureCoherent`, `activeTrueNulls`, `trueNullProcess`, `lossECollection`,
`runningLossECollection`. Guarantees hold for every probability measure on `Ω`; the paper's model
`M` is the probability measures (a measure outside every `H i` has no true null). The paper's
universe `I ⊆ ℕ` countable with `⋃ I t = I` is not needed by the proofs. E-processes are
LMLExplore's `IsEProcess` (bounded stopping times); where the paper's statement is about almost
surely finite stopping times (Proposition 2.9, Lemma 3.4), the headline statement says so.

New definitions (library-shaped, `ForLMLExplore/`, namespace `ProbabilityTheory`):

- `IsProjective E I ℱ` (Definition 2.6): `E ∅` adapted and `E S t = E (S ∩ I t) t`.
- `horizonClosure f α E I J t ω` ((3.2)): the closure with constraints over `S ⊆ J`.
- `canonicalHull f C I`, `runningCanonicalHull f C I` ((7.4)–(7.5)).
- `IsProcessMerger F` (Definition 4.1), for `F : (κ → ℝ≥0∞) → ℝ≥0∞` with `κ : Type`: measurable,
  and for every filtered space (`Ω : Type`), every null of probability measures and every family of
  e-processes, `t ↦ F (M · t)` is an e-process. Admissibility: `Filter.IsAdmissible` for the
  principal filter of the finite points, as LMLExplore's `IsAdmissibleEMerging`.
- `padOne x` (neutral padding (4.4)) for `x : B → ℝ≥0∞`, `B ⊆ S`; `IsProjectiveMergerFamily F`
  (Definition 4.4) for `F : (S : Finset ι) → (S → ℝ≥0∞) → ℝ≥0∞`; `weightedCertificate w x S =
  (1 - ∑ i ∈ S, w i) + ∑ i ∈ S, w i * x i` ((4.11)).

Paper-specific definitions (`DH2026/Defs.lean`): the shared-control process of §5, the closed-BY
calibrator `q_{k,α}` of Appendix B.4.

## Part I: the paper (namespace `DeHeide2026Dynamic`, one file per result in `DH2026/`)

### Chapter `setup.tex` (area A: Section 2 and the appendix facts on monotone processes)

| Label | Result | Lean | Route |
|---|---|---|---|
| `prop:monotone-eprocess` | Proposition 2.9: a nondecreasing adapted process is an e-process (at a.s. finite stopping times) iff `E[V_t] ≤ 1` for every `t` iff `E[sup V] ≤ 1` | `proposition_2_9` | library form (`isEProcess_iff_isEVar_iSup`, `isEProcess_iff_forall_isEVar`): monotone convergence; `V_τ ≤ sup V` |
| `rem:normalized-monotone` | after Definition 2.7: a nondecreasing e-process with `V_0 = 1` is a.s. `1` | `remark_2_7` | `V_t ≥ 1` and `E V_t ≤ 1` (`IsEProcess.ae_eq_of_ae_le`) |
| `fact:monotone-supermartingale` | Fact B.2: a nondecreasing integrable supermartingale is constant | `fact_B_2` | nonnegative increment with nonpositive conditional mean |
| `prop:nonadjuster` | Proposition B.3: `V_0 = 0`, `V_t = 1/2` is a nondecreasing e-process that is no adjusted running maximum of a normalized e-process | `proposition_B_3` | `A 1 = 0` forces `E_1 > 1`, which `IsEProcess.ae_eq_of_ae_le` excludes |

### Chapter `principles.tex` (area B: Sections 3 and 7)

| Label | Result | Lean | Route |
|---|---|---|---|
| `prop:horizon-invariance` | Proposition 3.1 | `proposition_3_1` | coherence |
| `prop:coherence-necessary` | Proposition 3.2 (counterexample on two points) | `proposition_3_2` | explicit |
| `lem:random-intersection` | Lemma 3.4 | `lemma_3_4` | LMLExplore `isEProcess_trueNullProcess`, `lintegral_iSup_trueNullProcess_le_one`, Fatou for a.s. finite times |
| `ex:stopped-not-sup` | Example 3.5 | `example_3_5` | explicit, fair coin |
| `thm:forward-stopped` | Theorem 3.6 | `theorem_3_6` | `controlsStoppedLoss_dynamicEClosure` |
| `thm:forward-persistent` | Theorem 3.7 | `theorem_3_7` | `controlsSupLoss_dynamicEClosure`, `monotone_dynamicEClosure` |
| `thm:char-stopped` | Theorem 3.10 | `theorem_3_10` | `controlsStoppedLoss_iff_exists_subset_dynamicEClosure` |
| `thm:char-sup` | Theorem 3.11 | `theorem_3_11` | `controlsSupLoss_iff_exists_subset_dynamicEClosure` |
| `thm:general-loss` | Theorem 3.12 (= B.1), forward and characterization parts | `theorem_3_12` | the LMLExplore lemmas of Theorems 3.6–3.11, for the loss `f`; locality only for persistence (`notes/statement-corrections.md`) |
| `prop:persistent-equivalence` | Proposition 3.13 | `proposition_3_13` | `controlsSupLoss_of_monotone`, `ControlsSupLoss.controlsStoppedLoss` |
| `thm:converse-stopped` | Theorem 7.1 | `theorem_7_1` | `ControlsStoppedLoss.isDynamicECollection_lossECollection` and companions |
| `thm:converse-persistent` | Theorem 7.2 | `theorem_7_2` | the running versions |
| `thm:minimality` | Theorem 7.3, for losses vanishing without true nulls | `theorem_7_3` | closure containment and coherence |
| `prop:hull` | §7.4: the current and running hulls are extensive, monotone and idempotent | `canonical_hull` | Appendix B.3 |

### Chapter `mergers.tex` (area C: Section 4)

| Label | Result | Lean | Route |
|---|---|---|---|
| `thm:process-merger` | Theorem 4.2: process mergers are e-merging functions, same admissible ones, which are the weighted means | `theorem_4_2` | stopped values are e-values; e-variables are e-processes constant in time, for the constant filtration; LMLExplore `isAdmissibleEMerging_iff` (Wang's theorem) |
| `prop:projective-merger` | Proposition 4.7 | `proposition_4_7` | Definition 4.1 for the intersection null |
| `thm:rigidity` | Theorem 4.8 | `theorem_4_8` | coefficient comparison under padding, for singletons `B` (`existsUnique_weight_of_le_padOne`) |
| `cor:weighted-projective` | Corollary 4.10 | `corollary_4_10` | weighted means are process mergers; Proposition 4.7 |
| `ex:three-hypotheses` | Example 4.11 | `example_4_11` | arithmetic |
| `prop:projective-adjustment` | Proposition 4.12 | `proposition_4_12` | LMLExplore e-lifting `IsEProcess.isEProcess_comp_max_partialSups`; Theorem 3.7 |
| `cor:symmetric-no-go` | Corollary 4.13 | `corollary_4_13` | Theorem 4.8 and symmetry |

### Chapter `applications.tex` (area D: Sections 5–6)

| Label | Result | Lean | Route |
|---|---|---|---|
| `prop:shared-control` | Proposition 5.1, for one arm and its control | `proposition_5_1` | Gaussian moment generating function under the conditional law |
| `cor:stopped-cebh` | Corollary 6.1 | `corollary_6_1` | `meanECollection` is an e-process for the intersection null; Theorem 3.6 with `I = univ` |
| `cor:persistent-cebh` | Corollary 6.2, with the eBH containment | `corollary_6_2` | e-lifting, Theorem 3.7, LMLExplore's eBH in closed eBH |
| `prop:closed-by` | §6.3 and Appendix B.4: persistent closed BY | `closed_by` | the calibrator is `byCalibrator` (`closedBYCalibrator_eq_byCalibrator`); persistent closed BY of the library |
| `ex:bh-stopping` | §6.4: stopped BH with fixed-time independence has FDR `α + (1 - α) α² / 4` | `example_6_4` | explicit construction; BH is `eBH` of the inverse p-values |

## Part II: library-shaped prerequisites

### Chapter `library.tex` (area E)

- `ForLMLExplore/EValues/MultipleTesting/ProjectiveCollection.lean`: `IsProjective`,
  `horizonClosure`, `canonicalHull`, `runningCanonicalHull`, with their API; `IsProjective`
  implies `IsFutureCoherent`. Horizon invariance and the adjusted running maxima, for general losses
  (`lem:horizon-invariance-loss`, `lem:adjusted-running-maxima`).
- `ForLMLExplore/EValues/MultipleTesting/CanonicalHull.lean`: minimality of the canonical
  collections, and the hulls: largest processes with the same losses, closure operators
  (`canonicalHullOperator`, `runningCanonicalHullOperator`), dynamic e-closures of the canonical
  collections (`lem:canonical-minimality`, `lem:hull-maximal`, `lem:hull-closure-operator`,
  `lem:hull-eclosure`).
- `ForLMLExplore/EValues/Merging/ProcessMerger.lean`: `IsProcessMerger`, its admissibility,
  `padOne`, `IsProjectiveMergerFamily`, `weightedCertificate`; the equivalence with
  `IsEMerging` (the library form of Theorem 4.2).
- `ForLMLExplore/EValues/Merging/ProjectiveFamily.lean`: the library forms of Theorem 4.8,
  Corollary 4.13, Proposition 4.7 and Corollary 4.10, for e-merging functions and in any universe,
  and the weighted self-consistent sets of online e-BH in the closure of the weighted certificates.
- `ForLMLExplore/EValues/MultipleTesting/BenjaminiYekutieli.lean`, with additions to
  `Truncation.lean` and `NumberTheory/Harmonic/Basic.lean`: the Benjamini–Yekutieli calibrator, and
  the Benjamini–Yekutieli procedure as e-BH of the calibrated p-values (`def:by-calibrator`,
  `lem:by-calibrator`, `thm:by-procedure`).
- `ForLMLExplore/EValues/MultipleTesting/ClosedBY.lean`: the means of p-variables with calibrators
  indexed by the size of the set, closed BY, its containment of BY and its persistent form
  (`def:closed-by`, `thm:closed-by-improves`, `thm:persistent-closed-by`).
- `ForLMLExplore/EValues/MultipleTesting/DynamicEClosure.lean`: only the probability measures of the
  nulls matter in a dynamic intersection e-process collection.
- `ForLMLExplore/EValues/EProcess/Monotone.lean`: Proposition 2.9 in library form, for processes
  that are nondecreasing quasi-surely: an e-process exactly when the values at fixed times, or the
  supremum over time, are e-variables, hence in every filtration to which the process is adapted;
  an e-process does not increase from a time where its expectation is `1`.

## Dependencies between areas

A, C, D and the library chapter E are independent at the start except that C uses E's merger
file and D uses Theorem 3.7 (already in LMLExplore). B uses only LMLExplore. So four areas (A, B,
C with E, D) can run in parallel.
