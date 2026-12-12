/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Adjuster
public import LMLExplore.EValues.MultipleTesting.OnlineEBH

/-!
# Projective collections, horizon closures and canonical hulls

Complements to the dynamic e-closure of `LMLExplore.EValues.MultipleTesting.DynamicEClosure`
[dH26]. Hypotheses are indexed by `ι`, `I t` is the finite set of hypotheses arrived at time `t`,
`E S` is the intersection process of the set `S`, with `E ∅` a bookkeeping process, and
`C t ω` is the candidate family of rejection sets at time `t`.

* A collection is **projectively consistent** (`ProbabilityTheory.IsProjective`) when its
  bookkeeping process is adapted and the evidence of a set only depends on its arrived hypotheses,
  `E S t = E (S ∩ I t) t` [dH26, Definition 2.6]: the equality version of future-extension
  coherence.
* The **horizon closure** (`ProbabilityTheory.horizonClosure`) at a finite horizon `J ⊇ I t` takes
  the closure constraints of all the sets `S ⊆ J` that meet `I t` [dH26, (3.2)]; for a coherent
  collection it is the dynamic e-closure [dH26, Proposition 3.1].
* The **canonical hulls** (`ProbabilityTheory.canonicalHull`,
  `ProbabilityTheory.runningCanonicalHull`) of a candidate family process add the rejection sets
  whose loss, under every configuration of true nulls, is at most the current, respectively
  running, largest loss of the candidates [dH26, (7.4)–(7.5)]. Their properties are in
  `CanonicalHull.lean`, in this folder.

Projective consistency holds for the canonical collections of a candidate family process and for
the collection of fixed evidence along arrivals. Unlike coherence, it passes to the adjusted
running maxima `A (max 1 (⨆ u ≤ t, E S u))` of an adjuster `A`: the running maximum up to time `t`
only reads, at each earlier time `u`, the hypotheses of `S` arrived at time `u`, which are the same
for `S` and for `S ∩ I t`. The dynamic e-closure of the adjusted collection is therefore setwise
persistent and controls the supremum loss [dH26, Proposition 4.12].

## Main definitions

* `ProbabilityTheory.IsProjective E I ℱ`: projective consistency.
* `ProbabilityTheory.horizonClosure f α E I J`: the closure at the horizon `J`.
* `ProbabilityTheory.canonicalHull f C I`, `ProbabilityTheory.runningCanonicalHull f C I`: the
  current and running hulls.

## Main statements

* `ProbabilityTheory.IsProjective.isFutureCoherent`: projective consistency implies
  future-extension coherence.
* `ProbabilityTheory.isProjective_lossECollection`,
  `ProbabilityTheory.isProjective_runningLossECollection`,
  `ProbabilityTheory.isProjective_arrivedECollection`: the canonical collections of a candidate
  family process and the collection of fixed evidence are projectively consistent.
* `ProbabilityTheory.IsFutureCoherent.horizonClosure_eq_dynamicEClosure`: the closure at a finite
  horizon is the dynamic e-closure [dH26, Proposition 3.1].
* `ProbabilityTheory.IsProjective.comp_max_partialSups`,
  `ProbabilityTheory.IsDynamicECollection.comp_max_partialSups`: the adjusted running maxima of a
  projectively consistent dynamic intersection e-process collection form one
  [dH26, Proposition 4.12].
* `ProbabilityTheory.IsProjective.controlsSupLoss_dynamicEClosure_comp_max_partialSups`,
  `ProbabilityTheory.IsProjective.monotone_dynamicEClosure_comp_max_partialSups`: the dynamic
  e-closure of the adjusted running maxima controls the supremum loss and is setwise persistent
  [dH26, Proposition 4.12].

## References

* [CR26] Y. J. Choe and A. Ramdas, *Combining evidence across filtrations*, arXiv:2402.09698v5.

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [DecidableEq ι]

/-- A dynamic intersection collection is **projectively consistent** when its bookkeeping process
`E ∅` is adapted and the evidence of every set only depends on its arrived hypotheses:
`E S t = E (S ∩ I t) t` [dH26, Definition 2.6]. -/
structure IsProjective (E : Finset ι → ℕ → Ω → ℝ≥0∞) (I : ℕ → Finset ι) (ℱ : Filtration ℕ mΩ) :
    Prop where
  /-- The bookkeeping process of the empty set is adapted. -/
  adapted_empty : Adapted ℱ (E ∅)
  /-- The evidence of a set is that of its arrived hypotheses. -/
  eq_inter (S : Finset ι) (t : ℕ) : E S t = E (S ∩ I t) t

/-- The closure at a finite horizon `J`: the sets `R` of arrived hypotheses with
`f (S ∩ I t) R ≤ α * E S t ω` for every `S ⊆ J` meeting the arrived hypotheses [dH26, (3.2)]. -/
def horizonClosure (f : Finset ι → Finset ι → ℝ≥0∞) (α : ℝ≥0∞) (E : Finset ι → ℕ → Ω → ℝ≥0∞)
    (I : ℕ → Finset ι) (J : Finset ι) (t : ℕ) (ω : Ω) : Set (Finset ι) :=
  {R | R ⊆ I t ∧ ∀ S ⊆ J, (S ∩ I t).Nonempty → f (S ∩ I t) R ≤ α * E S t ω}

/-- The **current canonical hull** of a candidate family process: the sets `R` of arrived
hypotheses whose loss `f S R` is at most the current largest loss of the candidates, for every set
`S` of arrived hypotheses [dH26, (7.4)]. -/
def canonicalHull (f : Finset ι → Finset ι → ℝ≥0∞) (C : ℕ → Ω → Set (Finset ι))
    (I : ℕ → Finset ι) (t : ℕ) (ω : Ω) : Set (Finset ι) :=
  {R | R ⊆ I t ∧ ∀ S ⊆ I t, f S R ≤ ⨆ R' ∈ C t ω, f S R'}

/-- The **running canonical hull** of a candidate family process: the sets `R` of arrived
hypotheses whose loss `f S R` is at most the largest loss of the candidates up to time `t`, for
every set `S` of arrived hypotheses [dH26, (7.5)]. -/
def runningCanonicalHull (f : Finset ι → Finset ι → ℝ≥0∞) (C : ℕ → Ω → Set (Finset ι))
    (I : ℕ → Finset ι) (t : ℕ) (ω : Ω) : Set (Finset ι) :=
  {R | R ⊆ I t ∧ ∀ S ⊆ I t, f S R ≤ ⨆ (u) (_ : u ≤ t), ⨆ R' ∈ C u ω, f (S ∩ I u) R'}

variable {ℱ : Filtration ℕ mΩ} {H : ι → Set (Measure Ω)} {I : ℕ → Finset ι}
  {E : Finset ι → ℕ → Ω → ℝ≥0∞} {C : ℕ → Ω → Set (Finset ι)}
  {f : Finset ι → Finset ι → ℝ≥0∞} {α : ℝ≥0∞} {A : ℝ≥0∞ → ℝ≥0∞} {t : ℕ} {ω : Ω}

/-! ### Projective consistency -/

/-- A projectively consistent collection is future-extension coherent, with equality. -/
lemma IsProjective.isFutureCoherent (hE : IsProjective E I ℱ) : IsFutureCoherent E I where
  le S t _ := (hE.eq_inter S t).ge

/-- The evidence at time `t` of two sets with the same arrived hypotheses is the same. -/
lemma IsProjective.congr (hE : IsProjective E I ℱ) {S T : Finset ι} (h : S ∩ I t = T ∩ I t) :
    E S t = E T t := by
  rw [hE.eq_inter S, h, ← hE.eq_inter T]

/-- The canonical collection of an adapted candidate family process of sets of arrived hypotheses
is projectively consistent. -/
lemma isProjective_lossECollection (hC : Adapted ℱ C) (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) :
    IsProjective (lossECollection f α C I) I ℱ where
  adapted_empty t := by
    rw [lossECollection_def]
    exact (Measurable.biSup_of_forall_subset (hC t) (hCI t) _).const_mul _
  eq_inter S t := by simp only [lossECollection_def, inter_assoc, inter_self]

/-- The canonical running collection of an adapted candidate family process of sets of arrived
hypotheses is projectively consistent. -/
lemma isProjective_runningLossECollection (hI : Monotone I) (hC : Adapted ℱ C)
    (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) :
    IsProjective (runningLossECollection f α C I) I ℱ where
  adapted_empty t := by
    rw [runningLossECollection_def]
    refine Measurable.const_mul
      (Measurable.biSup (Set.Iic t) (Set.to_countable _) fun u hu ↦ ?_) _
    exact (Measurable.biSup_of_forall_subset (hC u) (hCI u) _).mono (ℱ.mono hu) le_rfl
  eq_inter S t := by
    ext ω
    simp only [runningLossECollection_def]
    congr 1
    exact biSup_congr fun u hu ↦ by rw [inter_assoc, inter_eq_right.2 (hI hu)]

/-- The dynamic collection of fixed evidence `e` is projectively consistent when the value of `e`
at the empty set is measurable at time `0`. -/
lemma isProjective_arrivedECollection {e : Finset ι → Ω → ℝ≥0∞} (he : Measurable[ℱ 0] (e ∅)) :
    IsProjective (arrivedECollection e I) I ℱ where
  adapted_empty t := by
    rw [arrivedECollection_def, empty_inter]
    exact he.mono (ℱ.mono (Nat.zero_le t)) le_rfl
  eq_inter S t := by simp only [arrivedECollection_def, inter_assoc, inter_self]

/-! ### Horizon closures -/

@[simp]
lemma mem_horizonClosure {J R : Finset ι} : R ∈ horizonClosure f α E I J t ω ↔
    R ⊆ I t ∧ ∀ S ⊆ J, (S ∩ I t).Nonempty → f (S ∩ I t) R ≤ α * E S t ω :=
  Iff.rfl

/-- A longer horizon has more constraints: the closure at a horizon is nonincreasing in the
horizon. -/
lemma antitone_horizonClosure (t : ℕ) (ω : Ω) :
    Antitone fun J ↦ horizonClosure f α E I J t ω :=
  fun _ _ hJ _ hR ↦ ⟨hR.1, fun S hS ↦ hR.2 S (hS.trans hJ)⟩

/-- The closure at the horizon of the arrived hypotheses is the dynamic e-closure. -/
lemma horizonClosure_self (t : ℕ) (ω : Ω) :
    horizonClosure f α E I (I t) t ω = dynamicEClosure f α E I t ω := by
  ext R
  simp only [mem_horizonClosure, mem_dynamicEClosure]
  refine and_congr_right fun _ ↦ forall₂_congr fun S hS ↦ ?_
  rw [inter_eq_left.2 hS]

/-- **Horizon invariance** [dH26, Proposition 3.1]: for a future-extension coherent collection,
the closure at every finite horizon `J` containing the arrived hypotheses is the dynamic e-closure,
for every loss and every level. A decision does not depend on the number of hypotheses planned for
the future. -/
lemma IsFutureCoherent.horizonClosure_eq_dynamicEClosure (hE : IsFutureCoherent E I)
    {J : Finset ι} (hJ : I t ⊆ J) (ω : Ω) :
    horizonClosure f α E I J t ω = dynamicEClosure f α E I t ω := by
  refine Set.Subset.antisymm ?_ fun R hR ↦ ?_
  · rw [← horizonClosure_self]
    exact antitone_horizonClosure t ω hJ
  · obtain ⟨hRI, hR⟩ := mem_dynamicEClosure.1 hR
    refine ⟨hRI, fun S _ hS ↦ ?_⟩
    calc f (S ∩ I t) R ≤ α * E (S ∩ I t) t ω := hR _ inter_subset_right hS
      _ ≤ α * E S t ω := by
        gcongr
        exact hE.le S t hS ω

/-! ### Adjusted running maxima -/

/-- Composing an adjuster with `max 1` gives a nondecreasing function. -/
private lemma IsAdjuster.monotone_comp_max (hA : IsAdjuster A) : Monotone fun x ↦ A (max 1 x) :=
  fun _ _ h ↦ hA.monotoneOn (Set.mem_Ici.2 (le_max_left _ _)) (Set.mem_Ici.2 (le_max_left _ _))
    (max_le_max_left _ h)

/-- The adjusted running maximum of a process is nondecreasing in time. -/
lemma IsAdjuster.monotone_comp_max_partialSups (hA : IsAdjuster A) (M : ℕ → Ω → ℝ≥0∞) :
    Monotone fun t ω ↦ A (max 1 (partialSups M t ω)) :=
  fun _ _ htu ω ↦ hA.monotone_comp_max ((partialSups M).monotone htu ω)

omit [DecidableEq ι] in
/-- **Adjusted running maxima** [dH26, Proposition 4.12]: by the e-lifting of Theorem 2 of [CR26],
the adjusted running maxima of a dynamic intersection e-process collection form a dynamic
intersection e-process collection. -/
lemma IsDynamicECollection.comp_max_partialSups (hE : IsDynamicECollection E H ℱ)
    (hA : IsAdjuster A) :
    IsDynamicECollection (fun S t ω ↦ A (max 1 (partialSups (E S) t ω))) H ℱ where
  isEProcess S hS := (hE.isEProcess S hS).isEProcess_comp_max_partialSups hA
    (fun _ hP ↦ have := hP.1; prob_le_one) le_rfl

/-- **Persistent projective adjustment** [dH26, Proposition 4.12]: the adjusted running maxima of a
projectively consistent collection are projectively consistent. Before time `t`, the arrived
hypotheses of `S` and of `S ∩ I t` are the same. -/
lemma IsProjective.comp_max_partialSups (hE : IsProjective E I ℱ) (hI : Monotone I)
    (hA : IsAdjuster A) :
    IsProjective (fun S t ω ↦ A (max 1 (partialSups (E S) t ω))) I ℱ where
  adapted_empty t := hA.monotone_comp_max.measurable.comp (hE.adapted_empty.partialSups t)
  eq_inter S t := by
    have h : partialSups (E S) t = partialSups (E (S ∩ I t)) t := by
      simp only [partialSups_eq_biSup]
      exact biSup_congr fun u hu ↦ hE.congr (by rw [inter_assoc, inter_eq_right.2 (hI hu)])
    simp only [h]

/-- **Persistent projective adjustment**, persistence [dH26, Proposition 4.12]: the dynamic
e-closure of the adjusted running maxima of a projectively consistent collection is setwise
persistent, for a loss that vanishes when there are no true nulls and depends only on the rejected
true nulls. -/
lemma IsProjective.monotone_dynamicEClosure_comp_max_partialSups (hE : IsProjective E I ℱ)
    (hI : Monotone I) (hA : IsAdjuster A) (hf₀ : ∀ R, f ∅ R = 0)
    (hf : ∀ S R, f S R = f (S ∩ R) R) :
    Monotone (dynamicEClosure f α (fun S t ω ↦ A (max 1 (partialSups (E S) t ω))) I) :=
  monotone_dynamicEClosure hI hf₀ hf (hE.comp_max_partialSups hI hA).isFutureCoherent
    fun S _ ↦ hA.monotone_comp_max_partialSups (E S)

/-- **Persistent projective adjustment**, error control [dH26, Proposition 4.12]: the dynamic
e-closure of the adjusted running maxima of a projectively consistent dynamic intersection
e-process collection controls the supremum loss at every level, for a loss that vanishes when there
are no true nulls. -/
lemma IsProjective.controlsSupLoss_dynamicEClosure_comp_max_partialSups (hE : IsProjective E I ℱ)
    (hEH : IsDynamicECollection E H ℱ) (hI : Monotone I) (hA : IsAdjuster A)
    (hf₀ : ∀ R, f ∅ R = 0) :
    ControlsSupLoss f α (dynamicEClosure f α (fun S t ω ↦ A (max 1 (partialSups (E S) t ω))) I)
      H I :=
  controlsSupLoss_dynamicEClosure hI hf₀ (hEH.comp_max_partialSups hA)
    (hE.comp_max_partialSups hI hA).isFutureCoherent
    fun S _ ↦ hA.monotone_comp_max_partialSups (E S)

end ProbabilityTheory
