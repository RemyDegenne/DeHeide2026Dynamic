# Paper roadmap: Dynamic e-closure for online hypotheses with any-time-valid evidence

Paper: RemyDegenne/DeHeide2026Dynamic · LMLExplore b3bb02f8c364 · LMLRoadmaps 46bbb375594b · Refreshed 2026-12-12

## Items

| Id | Item | Tag | Link | Status | Files |
|---|---|---|---|---|---|
| R1 | Dynamic e-closure: intersection e-process collections, future-extension coherence, random-intersection localization, the forward principles for general losses and setwise persistence | exists | `ProbabilityTheory.controlsSupLoss_dynamicEClosure` | – | |
| R2 | Canonical current and running collections of a candidate family process, and the necessary and sufficient dynamic e-closure principles | exists | `ProbabilityTheory.controlsSupLoss_iff_exists_subset_dynamicEClosure` | – | |
| R3 | Adjusters, and the adjusted running maxima of e-processes | exists | `ProbabilityTheory.IsEProcess.isEProcess_comp_max_partialSups` | – | |
| R4 | E-merging functions under arbitrary dependence: the admissible ones are the weighted means | exists | `ProbabilityTheory.isAdmissibleEMerging_iff` | – | |
| R5 | Closed e-BH of e-processes at stopping times, and e-BH inside closed e-BH | exists | `ProbabilityTheory.controlsStoppedLoss_isMeanConsistent` | – | |
| R6 | P-processes, their running infima, and their calibration into e-processes | exists | `ProbabilityTheory.IsPProcess.isEProcess_comp` | – | |
| R7 | Test supermartingales as products of conditional e-variables, built from conditional laws | exists | `ProbabilityTheory.isTestSupermartingale_mul_prod` | – | |
| R8 | Nondecreasing e-processes: validity at fixed times, at stopping times and of the supremum over time are equivalent | refactor | `ProbabilityTheory.IsEProcess.of_lintegral_iSup_le_one` | proved | `ForLMLExplore/EValues/EProcess/Monotone.lean` |
| R9 | The Benjamini–Yekutieli p-to-e calibrator and the Benjamini–Yekutieli procedure as e-BH of the calibrated p-variables | target | EValues 8.2 | proved | `ForLMLExplore/EValues/MultipleTesting/BenjaminiYekutieli.lean`, `ForLMLExplore/EValues/MultipleTesting/Truncation.lean`, `ForLMLExplore/NumberTheory/Harmonic/Basic.lean` |
| R10 | Projectively consistent collections: implied coherence, horizon closures and horizon invariance, adjusted running maxima | staged | S1 | proved | `ForLMLExplore/EValues/MultipleTesting/ProjectiveCollection.lean` |
| R11 | Minimality of the canonical collections, and the canonical hulls as closure operators | staged | S2 | proved | `ForLMLExplore/EValues/MultipleTesting/ProjectiveCollection.lean`, `ForLMLExplore/EValues/MultipleTesting/CanonicalHull.lean` |
| R12 | Merging e-processes: the pointwise mergers of e-processes are the e-merging functions | staged | S3 | proved | `ForLMLExplore/EValues/Merging/ProcessMerger.lean` |
| R13 | Families of e-merging functions that are consistent under neutral padding: weighted certificates, rigidity, the symmetric case, and the collections they generate | staged | S4 | proved | `ForLMLExplore/EValues/Merging/ProcessMerger.lean`, `ForLMLExplore/EValues/Merging/ProjectiveFamily.lean` |
| R14 | Closed BY: the e-collection of size-dependent Benjamini–Yekutieli calibrators, at a fixed time and for p-processes | staged | S5 | proved | `ForLMLExplore/EValues/MultipleTesting/ClosedBY.lean`, `ForLMLExplore/EValues/MultipleTesting/DynamicEClosure.lean` |
| R15 | The shared-control process of one treatment arm, a test supermartingale in the global filtration | paper | | proved | `DH2026/Defs.lean`, `DH2026/Proposition5_1.lean` |

## Notes

- R1: it covers Definitions 2.1–2.5 and 2.7–2.8, Lemma 3.4, Remark 3.8, Theorems 3.6–3.7 and
  Proposition 3.13 of [dH26], for general losses. The companions of the linked declaration, in
  `EValues/MultipleTesting/DynamicEClosure.lean`, are `controlsStoppedLoss_dynamicEClosure`,
  `monotone_dynamicEClosure`, `isEProcess_trueNullProcess`,
  `lintegral_iSup_trueNullProcess_le_one`, `controlsSupLoss_of_monotone` and
  `dynamicEClosure_const_univ`. `IsEProcess` asks for validity at the bounded stopping times;
  `IsEProcess.lintegral_le_one_of_ae` gives the almost surely finite ones.
- R2: it covers Theorems 3.10–3.12 and 7.1–7.2 of [dH26]; the stopped version is
  `controlsStoppedLoss_iff_exists_subset_dynamicEClosure`, and the canonical collections are
  `lossECollection` and `runningLossECollection`.
- R4: LMLExplore compares e-merging functions along the principal filter of
  `Set.range fun (e : ι → ℝ≥0) i ↦ (e i : ℝ≥0∞)`, and the headline statements along that of
  `{x | ∀ k, x k ≠ ∞}`: the two sets are equal, and `isAdmissibleEMerging_iff_isAdmissible`
  applies after that rewriting.
- R5: the collection is `isDynamicECollection_meanECollection`; `mem_eClosure_meanECollection_iff`,
  `dynamicEClosure_const_univ` and `isMeanConsistent_eBH` give the rest. For the adjusted
  coordinates of Corollary 6.2, combine it with R3.
- R6: `IsPProcess.iInf` makes every p-process nonincreasing, so that its calibration is a
  nondecreasing e-process.
- R7: `HasCondDistrib.hasCondLaw` and `HasCondLaw.isCondEVar_comp` turn a conditional distribution
  given the past into a conditional e-variable.
- R8: what is missing is the converse of the linked lemma for a nondecreasing process: an adapted
  nondecreasing process is an e-process for a set of measures exactly when its supremum over time
  has expectation at most `1` under every member, and exactly when its value at every fixed time
  has. The null is any set of measures. The converse is monotone convergence, which
  `IsEProcess.lintegral_iSup_comp_max_le_one` (`EValues/EProcess/Adjuster.lean`) and
  `lintegral_iSup_trueNullProcess_le_one` (`EValues/MultipleTesting/DynamicEClosure.lean`) each
  prove inline: the pull request states it once, in `EValues/EProcess/Basic.lean`, which both files
  can import, and derives the two from it. The staged file states it for processes nondecreasing
  quasi-surely: `isEVar_iSup_iff`, for sequences of e-variables, gives
  `isEProcess_iff_isEVar_iSup`, `isEProcess_iff_forall_isEVar` and `IsEProcess.isEVar_iSup`; the
  two inline proofs are applications of the last one (checked in Lean). Two lemmas are additional:
  `IsEProcess.of_adapted`, the change of filtration, and `IsEProcess.ae_eq_of_ae_le`, from which the
  remark after Definition 2.7 and Proposition B.3 follow. `isEProcess_iff_isEVar_iSup` uses the
  linked lemma, which is in `EValues/EProcess/TimeUniform.lean`: the pull request moves that lemma
  to `EValues/EProcess/Basic.lean` too. Fact B.2 needs nothing from this item: it is Mathlib's
  `Supermartingale.setIntegral_le` with `integral_eq_iff_of_ae_le`.
- R9: the target asks for the procedure as e-BH applied to `T (α / (ℓ_K * p i)) / α`, with `ℓ_K` the
  harmonic number and `T` LMLExplore's `eBHTruncation K`, derived from the e-closure principle of
  EValues 8.1 with no separate proof. This is `byCalibrator K α`, with `ℓ_K` written
  `ENNReal.ofReal (harmonic K)`: it turns p-variables into e-variables at every level
  (`IsPVar.isEVar_byCalibrator_comp`), it is an `IsPToECalibrator` for `α ≤ ℓ_K`, of integral `1`
  when `K ≠ 0` and `α ≠ 0`, and e-BH of the calibrated p-values is BH at level `α / ℓ_K`
  (`eBH_byCalibrator_eq`), whose false discovery rate is at most `α * #N / K`
  (`lintegral_fdp_eBH_inv_div_harmonic_le`). The additions of `Truncation.lean` and
  `NumberTheory/Harmonic/Basic.lean` go to the LMLExplore files of the same names. The frozen
  `DeHeide2026Dynamic.closedBYCalibrator` is this calibrator written with a ceiling:
  `closedBYCalibrator_eq_byCalibrator`, in `DH2026/ClosedBY.lean`.
- R10: EValues 8.1 cites Definitions 2.1–2.8 of [dH26], which include projective consistency
  (Definition 2.6), but none of its bullets asks for it or uses it, and the rest of the item is in
  no target: hence `staged`. LMLExplore's `isFutureCoherent_lossECollection`,
  `isFutureCoherent_runningLossECollection` and `isFutureCoherent_arrivedECollection` already
  prove the equality that projective consistency states.
- R10, R11, R12, R13: the definitions of `ProjectiveCollection.lean` and `ProcessMerger.lean` are
  copied into the comparator challenges, so they stay as they are until the final bump; the results
  about them are added beside them.
- R11: state the results for a general loss `f`, as R1 and R2 do. Minimality needs `f ∅ R = 0` only
  for the sets `S` with no arrived hypothesis, and no condition on the level; the hull properties
  need no condition on the loss.
- R12: in library form there is no new definition, as with `isEMerging_iff_forall_isEVar`: an
  e-merging function maps e-processes to an e-process on every filtered space, in any universe, and
  a function that does so on the spaces of the universe of `ι` is e-merging. For the converse, use
  the constant filtration and processes constant in time. `IsProcessMerger`, with index and spaces
  in `Type`, is the paper's form. The library form is `IsEMerging.isEProcess_comp` and
  `isEMerging_iff_forall_isEProcess`; `isEProcess_const`, which they use, belongs to
  `EValues/EProcess/Basic.lean`.
- R13: prove the rigidity for families of admissible e-merging functions (`IsAdmissibleEMerging`),
  with no process, and derive the paper's statement through R12. The weighted certificate
  `weightedCertificate w x S` is `1 - ∑ i ∈ S, w i` plus LMLExplore's `weightedECollection`.
  `existsUnique_weight_of_le_padOne` is the rigidity; it only needs that padding one coordinate
  never decreases the value, the case of a singleton `B`.
- R14: needs R9. The e-collection is `closedBYECollection α p`, the case of the Benjamini–Yekutieli
  calibrators of `calibratedECollection q p`, for any calibrators `q` indexed by the size of the set.
  The results on closed BY hold at every level, since `byCalibrator` turns every p-variable into an
  e-variable, and only the comparison with the Benjamini–Yekutieli procedure needs `α ∉ {0, ∞}`.
  `IsDynamicECollection.of_isProbabilityMeasure` belongs to LMLExplore's `DynamicEClosure.lean`; it
  also serves Corollaries 6.1 and 6.2.
- R15: the definition is in the comparator challenges and stays as it is. The proof is R7 for the
  factor `exp (l * Z - l ^ 2 / 2)` of each round (`sharedControlFactor`), replaced by `1` before the
  activation; its mean, `exp (l * μ / √2)`, is `lintegral_sharedControlFactor`.

## Proposed targets

### S1. Projectively consistent collections

Proposed place: EValues 8.1, after the dynamic e-closure principle. In the setting of that item
(hypotheses `ι`, arrived sets `I t`, a filtration `ℱ`, a collection `E : Finset ι → ℕ → Ω → ℝ≥0∞`
and any loss `f`):

- Define projective consistency [dH26, Definition 2.6]: `E ∅` is adapted and
  `E S t = E (S ∩ I t) t` for every finite `S` and every `t`. Prove that it implies future-extension
  coherence, and that the canonical current and running collections of an adapted candidate family
  process, and the collection of a fixed e-collection along arrivals when its value at `∅` is
  adapted, are projectively consistent.
- Horizon invariance [dH26, Proposition 3.1]: for a finite `J` containing `I t`, define the closure
  at the horizon `J`, the sets `R ⊆ I t` with `f (S ∩ I t) R ≤ α * E S t` for every `S ⊆ J` that
  meets `I t`, and prove that for a coherent collection it is the dynamic e-closure: a decision does
  not depend on the number of hypotheses planned for the future.
- Persistent adjustment [dH26, Proposition 4.12; CR26, Theorem 2]: for an adjuster `A` and a
  projectively consistent dynamic intersection e-process collection, the processes
  `A (max 1 (⨆ u ≤ t, E S u))` form a projectively consistent and time-monotone one, so that its
  closure is setwise persistent and controls the supremum loss. Coherence alone is not preserved.

### S2. Minimal certificates and canonical hulls

Proposed place: EValues 8.1, after the necessary and sufficient principles. For any loss `f` and a
candidate family process `C` of sets of arrived hypotheses:

- Minimality [dH26, Theorem 7.3]: if the dynamic e-closure of a coherent collection `E` contains
  `C`, the canonical collection `α⁻¹ * ⨆ R ∈ C t ω, f (S ∩ I t) R` is at most `E S t`, at every
  level `α` and for every `S` that meets `I t`. If `E` is also time-monotone and the loss vanishes
  when there are no true nulls, the canonical running collection is at most `E` too.
- Hulls [dH26, Section 7.4 and Appendix B.3]: define the current hull, the sets `R ⊆ I t` with
  `f S R ≤ ⨆ R' ∈ C t ω, f S R'` for every `S ⊆ I t`, and the running hull, with the largest loss of
  the candidates up to time `t`. Prove that both are closure operators (Mathlib's
  `ClosureOperator`) on the candidate family processes of sets of arrived hypotheses, with `I`
  nondecreasing for the running hull; that the current hull of `C` is the largest candidate family
  process with the same largest losses as `C`, so that it controls the loss, at stopping times or
  in supremum, exactly when `C` does; and that, at a level `α ∉ {0, ∞}` and for a loss vanishing
  when there are no true nulls, the hulls are the dynamic e-closures of the canonical collections.
- Fixed time [XSF+26, Theorem 6]: with finitely many hypotheses, all present from the start, the
  hull is the e-closure of the normalized largest loss of the candidates.

### S3. Merging e-processes

Proposed place: EValues 7.1, after the characterization of the e-merging functions. For a finite
type `ι`:

- For an e-merging function `F` and e-processes `M i`, `i : ι`, for one null of probability measures
  and one filtration, with no assumption on their dependence, prove that
  `fun t ω ↦ F fun i ↦ M i t ω` is an e-process for this null and this filtration
  [dH26, Theorem 4.2; VW21]. The common filtration is needed: e-processes for smaller filtrations
  are first lifted by an adjuster (Layer 3.4) [CR26].
- Conversely, prove that a function with this property on every filtered space of the universe of
  `ι` is e-merging. Deduce that optional stopping changes neither the class of mergers nor the
  admissible ones, which are the weighted means [Wan25, Theorem 1; dH26, Theorem 4.2].

### S4. Families of e-merging functions consistent under neutral padding

Proposed place: EValues 7.1, after S3, and EValues 8.3 for the collections. For any type `ι`, finite
or not, and functions `F S : (S → ℝ≥0∞) → ℝ≥0∞`, one for every finite `S`:

- Define the padding of `x : B → ℝ≥0∞` to `S ⊇ B` by the neutral e-value `1`, and the weighted
  certificate `(1 - ∑ i ∈ S, w i) + ∑ i ∈ S, w i * x i` of weights `w : ι → ℝ≥0∞` with
  `∑' i, w i ≤ 1`. Prove that it is an admissible e-merging function for every `S`, and that padding
  does not change it.
- Rigidity [dH26, Theorem 4.8]: if every `F S`, `S` nonempty, is an admissible e-merging function,
  and padding one coordinate never decreases the value, `F {i} x ≤ F S (padOne x)` for `i ∈ S` and
  finite `x` (the case of a singleton `B`), then `F` is, at finite arguments, the
  weighted certificate of one family `w` with `∑' i, w i ≤ 1`, unique and read from the singletons;
  in particular padding changes nothing. When every `F S` is moreover symmetric, `F` is the constant
  `1` for infinitely many hypotheses, and has one weight `c ≤ 1 / K` for `K` hypotheses
  [dH26, Corollary 4.13].
- Collections [dH26, Proposition 4.7, Corollary 4.10]: for e-processes `M i` for the hypotheses, in
  one filtration and equal to `1` before the arrival of their hypothesis, the weighted certificates
  of the `M i t` form a projectively consistent (S1) dynamic intersection e-process collection,
  under arbitrary dependence. It dominates the weighted e-collection of online e-BH, so its dynamic
  e-closure contains the weighted self-consistent sets of [FXR26, Proposition 2.1].

### S5. Closed BY

Proposed place: EValues 8.3, beside closed e-BH and closed BH. With the calibrator of size `K` of
EValues 8.2, `q_K p = T_K (α / (ℓ_K * p)) / α`, for `α ∈ (0, 1]`:

- For finitely many hypotheses and p-variables `p i`, prove that the means
  `S ↦ (∑ i ∈ S, q_{#S} (p i)) / #S`, whose calibrator depends on the size of `S`, form an
  e-collection under arbitrary dependence [XSF+26, Lemma 27], and more generally for any family of
  calibrators indexed by the size of `S`. Deduce that closed BY, its e-closure for the false
  discovery proportion, controls the false discovery rate and contains every set `R` with
  `p i ≤ α * #R / (K * ℓ_K)` for `i ∈ R`, hence the rejection set of the Benjamini–Yekutieli
  procedure [BY01], and that for `K ≥ 2` it can reject more [XSF+26, Theorem 28].
- For p-processes in a common filtration, prove that the same means of their running infima form a
  time-monotone dynamic intersection e-process collection, so that closed BY of the running infima
  is setwise persistent and controls the supremum over time of the false discovery proportion
  [dH26, Section 6.3 and Appendix B.4].
