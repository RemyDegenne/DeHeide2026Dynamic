/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import DeHeide2026Dynamic.ForLMLExplore.EValues.MultipleTesting.ProjectiveCollection
public import Mathlib.Order.Closure

/-!
# Minimal certificates and canonical hulls

The canonical collections of a candidate family process `C`
(`ProbabilityTheory.lossECollection`, `ProbabilityTheory.runningLossECollection`) divide the current
or running largest loss of the candidates by the level `α`. They are the smallest certificates of
`C`: a coherent collection whose dynamic e-closure contains `C` is at least the canonical
collection, and at least the canonical running collection if it is time-monotone
[dH26, Theorem 7.3].

Their dynamic e-closures are the canonical hulls of `C` (`ProbabilityTheory.canonicalHull`,
`ProbabilityTheory.runningCanonicalHull`). The hulls add to the candidates every set of arrived
hypotheses whose loss is, for every configuration of true nulls, at most the current or the running
largest loss of the candidates. The current hull has the same largest losses as `C`, so it controls
the loss, at stopping times or in supremum, exactly when `C` does; the running hull has the same
running largest losses, so it controls the supremum loss exactly when `C` does. Both are closure
operators, in the order-theoretic sense, on the candidate family processes of sets of arrived
hypotheses [dH26, §7.4], and the current hull is the largest such process with the same largest
losses as `C`.

The results hold for an arbitrary loss `f : Finset ι → Finset ι → ℝ≥0∞`, except for the minimality
of the canonical running collection and the comparison of the hulls with the dynamic e-closures.
These ask for a loss that vanishes when there are no true nulls, because the dynamic e-closure has
no constraint for the empty configuration.

## Main definitions

* `ProbabilityTheory.CandidateFamilyProcess Ω I`: the candidate family processes of sets of
  arrived hypotheses, ordered by pointwise inclusion.
* `ProbabilityTheory.canonicalHullOperator f I`,
  `ProbabilityTheory.runningCanonicalHullOperator f hI`: the hulls as closure operators on
  `ProbabilityTheory.CandidateFamilyProcess Ω I`.

## Main statements

* `ProbabilityTheory.IsFutureCoherent.lossECollection_le`,
  `ProbabilityTheory.IsFutureCoherent.runningLossECollection_le`: minimality of the canonical
  collections [dH26, Theorem 7.3].
* `ProbabilityTheory.le_canonicalHull_iff`, `ProbabilityTheory.biSup_canonicalHull`: the current
  hull is the largest process with the same largest losses.
* `ProbabilityTheory.controlsStoppedLoss_canonicalHull_iff`,
  `ProbabilityTheory.controlsSupLoss_canonicalHull_iff`,
  `ProbabilityTheory.controlsSupLoss_runningCanonicalHull_iff`: the hulls control the same losses
  as the process.
* `ProbabilityTheory.dynamicEClosure_lossECollection`,
  `ProbabilityTheory.dynamicEClosure_runningLossECollection`: the hulls are the dynamic e-closures
  of the canonical collections [dH26, §7.4].
* `ProbabilityTheory.canonicalHull_const_univ`: at a fixed time with all hypotheses present, the
  hull is the e-closure of the normalized largest loss, the e-collection that proves Theorem 6 of
  [XSF+26].

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
* [XSF+26] Z. Xu, A. Solari, L. Fischer, R. de Heide, A. Ramdas and J. Goeman, *Bringing closure
  to false discovery rate control: a general principle for multiple testing*,
  arXiv:2509.02517v3.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {H : ι → Set (Measure Ω)}
  {I : ℕ → Finset ι} {E : Finset ι → ℕ → Ω → ℝ≥0∞} {C C' : ℕ → Ω → Set (Finset ι)}
  {f : Finset ι → Finset ι → ℝ≥0∞} {α : ℝ≥0∞} {t : ℕ} {ω : Ω} {R S : Finset ι}

/-! ### Minimality of the canonical collections -/

section Minimality

variable [DecidableEq ι]

/-- If the dynamic e-closure of a coherent collection contains the candidates at time `t`, their
largest loss for the arrived hypotheses of `S` is at most `α` times the evidence of `S`. -/
lemma IsFutureCoherent.biSup_le_mul (hE : IsFutureCoherent E I)
    (hC : C t ω ⊆ dynamicEClosure f α E I t ω) (hS : (S ∩ I t).Nonempty) :
    ⨆ R ∈ C t ω, f (S ∩ I t) R ≤ α * E S t ω := by
  refine iSup₂_le fun R hR ↦ ((mem_dynamicEClosure.1 (hC hR)).2 _ inter_subset_right hS).trans ?_
  gcongr
  exact hE.le S t hS ω

/-- **Minimality of the canonical collection** [dH26, Theorem 7.3 (a)]: a coherent collection whose
dynamic e-closure at time `t` contains the candidates is at least the canonical collection, at
every set `S` of which a hypothesis has arrived. For a set with no arrived hypothesis, see
`ProbabilityTheory.lossECollection_eq_zero`. -/
lemma IsFutureCoherent.lossECollection_le (hE : IsFutureCoherent E I)
    (hC : C t ω ⊆ dynamicEClosure f α E I t ω) (hS : (S ∩ I t).Nonempty) :
    lossECollection f α C I S t ω ≤ E S t ω := by
  rw [lossECollection_def]
  calc α⁻¹ * ⨆ R ∈ C t ω, f (S ∩ I t) R ≤ α⁻¹ * (α * E S t ω) := by
        gcongr
        exact hE.biSup_le_mul hC hS
    _ = α⁻¹ * α * E S t ω := (mul_assoc _ _ _).symm
    _ ≤ E S t ω := mul_le_of_le_one_left' (ENNReal.inv_mul_le_one α)

/-- For a loss vanishing when there are no true nulls, the canonical collection vanishes at the
sets with no arrived hypothesis. -/
lemma lossECollection_eq_zero (hf₀ : ∀ R, f ∅ R = 0) (hS : S ∩ I t = ∅) :
    lossECollection f α C I S t = 0 := by
  ext ω
  simp [lossECollection_def, hS, hf₀]

/-- **Minimality of the canonical running collection** [dH26, Theorem 7.3 (b)]: a coherent and
time-monotone collection whose dynamic e-closure contains the candidates up to time `t` is at least
the canonical running collection at time `t`, for a loss that vanishes when there are no true
nulls. -/
lemma IsFutureCoherent.runningLossECollection_le (hE : IsFutureCoherent E I)
    (hmono : Monotone (E S)) (hf₀ : ∀ R, f ∅ R = 0)
    (hC : ∀ u ≤ t, C u ω ⊆ dynamicEClosure f α E I u ω) :
    runningLossECollection f α C I S t ω ≤ E S t ω := by
  rw [runningLossECollection_def]
  calc α⁻¹ * ⨆ (u) (_ : u ≤ t), ⨆ R ∈ C u ω, f (S ∩ I u) R ≤ α⁻¹ * (α * E S t ω) := by
        gcongr
        refine iSup₂_le fun u hu ↦ ?_
        rcases (S ∩ I u).eq_empty_or_nonempty with hS | hS
        · simp [hS, hf₀]
        · refine (hE.biSup_le_mul (hC u hu) hS).trans ?_
          gcongr
          exact hmono hu ω
    _ = α⁻¹ * α * E S t ω := (mul_assoc _ _ _).symm
    _ ≤ E S t ω := mul_le_of_le_one_left' (ENNReal.inv_mul_le_one α)

end Minimality

/-! ### The current hull -/

section Current

@[simp]
lemma mem_canonicalHull :
    R ∈ canonicalHull f C I t ω ↔ R ⊆ I t ∧ ∀ S ⊆ I t, f S R ≤ ⨆ R' ∈ C t ω, f S R' :=
  Iff.rfl

/-- The members of the current hull are sets of arrived hypotheses. -/
lemma subset_of_mem_canonicalHull (hR : R ∈ canonicalHull f C I t ω) : R ⊆ I t :=
  hR.1

/-- The largest loss of the current hull is at most that of the candidates, for every set of
arrived hypotheses. -/
lemma biSup_canonicalHull_le (hS : S ⊆ I t) :
    ⨆ R ∈ canonicalHull f C I t ω, f S R ≤ ⨆ R ∈ C t ω, f S R :=
  iSup₂_le fun _ hR ↦ hR.2 S hS

/-- **The current hull as a maximal process**: a process is contained in the current hull of `C`
exactly when its members are sets of arrived hypotheses and its largest losses are at most those of
`C`. -/
lemma le_canonicalHull_iff :
    C' ≤ canonicalHull f C I ↔ (∀ t ω, ∀ R ∈ C' t ω, R ⊆ I t) ∧
      ∀ t ω, ∀ S ⊆ I t, ⨆ R ∈ C' t ω, f S R ≤ ⨆ R ∈ C t ω, f S R :=
  ⟨fun h ↦ ⟨fun t ω _ hR ↦ (h t ω hR).1, fun t ω S hS ↦ iSup₂_le fun _ hR ↦ (h t ω hR).2 S hS⟩,
    fun h t ω R hR ↦ ⟨h.1 t ω R hR, fun S hS ↦
      (le_iSup₂_of_le (f := fun R (_ : R ∈ C' t ω) ↦ f S R) R hR le_rfl).trans (h.2 t ω S hS)⟩⟩

/-- The current hull contains the candidates [dH26, §7.4]. -/
lemma le_canonicalHull (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) : C ≤ canonicalHull f C I :=
  le_canonicalHull_iff.2 ⟨hCI, fun _ _ _ _ ↦ le_rfl⟩

/-- The current hull has the same largest losses as the candidates, for every set of arrived
hypotheses. -/
lemma biSup_canonicalHull (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) (hS : S ⊆ I t) :
    ⨆ R ∈ canonicalHull f C I t ω, f S R = ⨆ R ∈ C t ω, f S R :=
  le_antisymm (biSup_canonicalHull_le hS) (biSup_mono fun _ hR ↦ le_canonicalHull hCI t ω hR)

/-- The current hull is nondecreasing in the candidate family process [dH26, §7.4]. -/
lemma monotone_canonicalHull :
    Monotone fun C : ℕ → Ω → Set (Finset ι) ↦ canonicalHull f C I :=
  fun _ _ h t ω _ hR ↦ ⟨hR.1, fun S hS ↦ (hR.2 S hS).trans (biSup_mono fun _ hR' ↦ h t ω hR')⟩

/-- The current hull is idempotent [dH26, §7.4], with no condition on the candidates. -/
@[simp]
lemma canonicalHull_canonicalHull :
    canonicalHull f (canonicalHull f C I) I = canonicalHull f C I :=
  le_antisymm (le_canonicalHull_iff.2 ⟨fun _ _ _ hR ↦ hR.1, fun _ _ _ hS ↦
      (biSup_canonicalHull_le hS).trans (biSup_canonicalHull_le hS)⟩)
    (le_canonicalHull fun _ _ _ hR ↦ hR.1)

/-- The current hull at time `t` of a measurable family of sets of arrived hypotheses is
measurable. -/
lemma measurable_canonicalHull (hC : Measurable (C t)) (hCI : ∀ ω, ∀ R ∈ C t ω, R ⊆ I t) :
    Measurable (canonicalHull f C I t) := by
  refine measurable_set_iff.2 fun R ↦ ?_
  simp only [mem_canonicalHull, ← mem_powerset (t := I t), ← Finset.mem_coe (s := (I t).powerset)]
  exact measurable_const.and <| measurableSet_setOfPred.1 <| by
    simp only [Set.ofPred_forall]
    exact .biInter (finite_toSet _).countable fun S _ ↦
      measurableSet_le measurable_const (Measurable.biSup_of_forall_subset hC hCI _)

/-- The current hull of an adapted candidate family process of sets of arrived hypotheses is
adapted. -/
lemma adapted_canonicalHull (hC : Adapted ℱ C) (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) :
    Adapted ℱ (canonicalHull f C I) :=
  fun t ↦ measurable_canonicalHull (hC t) (hCI t)

/-- A candidate family process controls the loss at stopping times exactly when its current hull
does. -/
lemma controlsStoppedLoss_canonicalHull_iff (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) :
    ControlsStoppedLoss f α (canonicalHull f C I) H I ℱ ↔ ControlsStoppedLoss f α C H I ℱ := by
  refine ⟨fun h ↦ h.mono (le_canonicalHull hCI), fun h ↦ ⟨fun P _ _ hτ hτ_top ↦ ?_⟩⟩
  simpa only [biSup_canonicalHull hCI activeTrueNulls_subset] using h.lintegral_le P hτ hτ_top

/-- A candidate family process controls the supremum loss exactly when its current hull does. -/
lemma controlsSupLoss_canonicalHull_iff (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) :
    ControlsSupLoss f α (canonicalHull f C I) H I ↔ ControlsSupLoss f α C H I := by
  refine ⟨fun h ↦ h.mono (le_canonicalHull hCI), fun h ↦ ⟨fun P _ ↦ ?_⟩⟩
  simpa only [biSup_canonicalHull hCI activeTrueNulls_subset] using h.lintegral_iSup_le P

/-- **The current hull is a dynamic e-closure** [dH26, §7.4]: at a level `α ∉ {0, ∞}` and for a
loss vanishing when there are no true nulls, it is the dynamic e-closure of the canonical
collection. -/
lemma dynamicEClosure_lossECollection [DecidableEq ι] (hα₀ : α ≠ 0) (hα : α ≠ ∞)
    (hf₀ : ∀ R, f ∅ R = 0) :
    dynamicEClosure f α (lossECollection f α C I) I = canonicalHull f C I := by
  ext t ω R
  rw [mem_dynamicEClosure, mem_canonicalHull]
  refine and_congr_right fun _ ↦ forall₂_congr fun S hS ↦ ?_
  simp only [lossECollection_def, inter_eq_left.2 hS]
  rw [← mul_assoc, ENNReal.mul_inv_cancel hα₀ hα, one_mul]
  rcases S.eq_empty_or_nonempty with rfl | hS₀
  · simp [hf₀]
  · simp [hS₀]

/-- **The fixed-time case**: with finitely many hypotheses, all present from the start, the current
hull is the e-closure of the normalized largest loss of the candidates, at a level `α ∉ {0, ∞}`.
This is the e-collection in the proof of Theorem 6 of [XSF+26]. -/
lemma canonicalHull_const_univ [Fintype ι] (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    canonicalHull f C (fun _ ↦ univ) t ω =
      eClosure f α (fun S ω ↦ α⁻¹ * ⨆ R ∈ C t ω, f S R) ω := by
  ext R
  simp only [mem_canonicalHull, subset_univ, true_and, forall_const, mem_eClosure, ← mul_assoc,
    ENNReal.mul_inv_cancel hα₀ hα, one_mul]

end Current

/-! ### The running hull -/

section Running

variable [DecidableEq ι]

@[simp]
lemma mem_runningCanonicalHull : R ∈ runningCanonicalHull f C I t ω ↔
    R ⊆ I t ∧ ∀ S ⊆ I t, f S R ≤ ⨆ (u) (_ : u ≤ t), ⨆ R' ∈ C u ω, f (S ∩ I u) R' :=
  Iff.rfl

/-- The members of the running hull are sets of arrived hypotheses. -/
lemma subset_of_mem_runningCanonicalHull (hR : R ∈ runningCanonicalHull f C I t ω) : R ⊆ I t :=
  hR.1

/-- The current largest loss is at most the running one. -/
private lemma biSup_le_running (f : Finset ι → Finset ι → ℝ≥0∞) (C : ℕ → Ω → Set (Finset ι))
    (ω : Ω) (hS : S ⊆ I t) :
    ⨆ R ∈ C t ω, f S R ≤ ⨆ (u) (_ : u ≤ t), ⨆ R ∈ C u ω, f (S ∩ I u) R := by
  refine le_iSup₂_of_le (f := fun u (_ : u ≤ t) ↦ ⨆ R ∈ C u ω, f (S ∩ I u) R) t le_rfl ?_
  rw [inter_eq_left.2 hS]

/-- The running hull contains the current one. -/
lemma canonicalHull_le_runningCanonicalHull :
    canonicalHull f C I ≤ runningCanonicalHull f C I :=
  fun _ ω _ hR ↦ ⟨hR.1, fun S hS ↦ (hR.2 S hS).trans (biSup_le_running f C ω hS)⟩

/-- The running hull contains the candidates [dH26, §7.4]. -/
lemma le_runningCanonicalHull (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) :
    C ≤ runningCanonicalHull f C I :=
  (le_canonicalHull hCI).trans canonicalHull_le_runningCanonicalHull

/-- The running hull is nondecreasing in the candidate family process [dH26, §7.4]. -/
lemma monotone_runningCanonicalHull :
    Monotone fun C : ℕ → Ω → Set (Finset ι) ↦ runningCanonicalHull f C I :=
  fun _ _ h _ ω _ hR ↦ ⟨hR.1, fun S hS ↦ (hR.2 S hS).trans
    (iSup₂_mono fun u _ ↦ biSup_mono fun _ hR' ↦ h u ω hR')⟩

/-- The running largest loss of the running hull is at most that of the candidates. -/
lemma biSup_runningCanonicalHull_le (hI : Monotone I) (S : Finset ι) (t : ℕ) (ω : Ω) :
    ⨆ (u) (_ : u ≤ t), ⨆ R ∈ runningCanonicalHull f C I u ω, f (S ∩ I u) R ≤
      ⨆ (u) (_ : u ≤ t), ⨆ R ∈ C u ω, f (S ∩ I u) R := by
  refine iSup₂_le fun u hu ↦ iSup₂_le fun R hR ↦ (hR.2 _ inter_subset_right).trans ?_
  refine iSup₂_le fun v hv ↦ ?_
  rw [inter_assoc, inter_eq_right.2 (hI hv)]
  exact le_iSup₂_of_le (f := fun v (_ : v ≤ t) ↦ ⨆ R ∈ C v ω, f (S ∩ I v) R) v (hv.trans hu) le_rfl

/-- The running hull has the same running largest losses as the candidates. -/
lemma biSup_runningCanonicalHull (hI : Monotone I) (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t)
    (S : Finset ι) (t : ℕ) (ω : Ω) :
    ⨆ (u) (_ : u ≤ t), ⨆ R ∈ runningCanonicalHull f C I u ω, f (S ∩ I u) R =
      ⨆ (u) (_ : u ≤ t), ⨆ R ∈ C u ω, f (S ∩ I u) R :=
  le_antisymm (biSup_runningCanonicalHull_le hI S t ω)
    (iSup₂_mono fun u _ ↦ biSup_mono fun _ hR ↦ le_runningCanonicalHull hCI u ω hR)

/-- The running hull is idempotent [dH26, §7.4], with no condition on the candidates. -/
lemma runningCanonicalHull_runningCanonicalHull (hI : Monotone I) :
    runningCanonicalHull f (runningCanonicalHull f C I) I = runningCanonicalHull f C I :=
  le_antisymm (fun t ω _ hR ↦ ⟨hR.1, fun S hS ↦
      (hR.2 S hS).trans (biSup_runningCanonicalHull_le hI S t ω)⟩)
    (le_runningCanonicalHull fun _ _ _ hR ↦ hR.1)

/-- The running hull at time `t` of measurable families of sets of arrived hypotheses is
measurable. -/
lemma measurable_runningCanonicalHull (hC : ∀ u ≤ t, Measurable (C u))
    (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) : Measurable (runningCanonicalHull f C I t) := by
  refine measurable_set_iff.2 fun R ↦ ?_
  simp only [mem_runningCanonicalHull, ← mem_powerset (t := I t),
    ← Finset.mem_coe (s := (I t).powerset)]
  exact measurable_const.and <| measurableSet_setOfPred.1 <| by
    simp only [Set.ofPred_forall]
    exact .biInter (finite_toSet _).countable fun S _ ↦ measurableSet_le measurable_const <|
      .biSup (Set.Iic t) (Set.to_countable _) fun u hu ↦
        Measurable.biSup_of_forall_subset (hC u hu) (hCI u) _

/-- The running hull of an adapted candidate family process of sets of arrived hypotheses is
adapted. -/
lemma adapted_runningCanonicalHull (hC : Adapted ℱ C) (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) :
    Adapted ℱ (runningCanonicalHull f C I) :=
  fun _ ↦ measurable_runningCanonicalHull (fun u hu ↦ (hC u).mono (ℱ.mono hu) le_rfl) hCI

/-- A candidate family process controls the supremum loss exactly when its running hull does. -/
lemma controlsSupLoss_runningCanonicalHull_iff (hI : Monotone I)
    (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) :
    ControlsSupLoss f α (runningCanonicalHull f C I) H I ↔ ControlsSupLoss f α C H I := by
  refine ⟨fun h ↦ h.mono (le_runningCanonicalHull hCI), fun h ↦ ⟨fun P _ ↦ ?_⟩⟩
  refine (lintegral_mono fun ω ↦ iSup_le fun t ↦ ?_).trans (h.lintegral_iSup_le P)
  refine (iSup₂_le fun R hR ↦ (hR.2 _ activeTrueNulls_subset).trans ?_)
  refine iSup₂_le fun u hu ↦ ?_
  rw [← activeTrueNulls_eq_inter hI hu]
  exact le_iSup (fun u ↦ ⨆ R ∈ C u ω, f (activeTrueNulls H I P u) R) u

/-- **The running hull is a dynamic e-closure** [dH26, §7.4]: at a level `α ∉ {0, ∞}` and for a
loss vanishing when there are no true nulls, it is the dynamic e-closure of the canonical running
collection. -/
lemma dynamicEClosure_runningLossECollection (hα₀ : α ≠ 0) (hα : α ≠ ∞)
    (hf₀ : ∀ R, f ∅ R = 0) :
    dynamicEClosure f α (runningLossECollection f α C I) I = runningCanonicalHull f C I := by
  ext t ω R
  rw [mem_dynamicEClosure, mem_runningCanonicalHull]
  refine and_congr_right fun _ ↦ forall₂_congr fun S hS ↦ ?_
  simp only [runningLossECollection_def]
  rw [← mul_assoc, ENNReal.mul_inv_cancel hα₀ hα, one_mul]
  rcases S.eq_empty_or_nonempty with rfl | hS₀
  · simp [hf₀]
  · simp [hS₀]

end Running

/-! ### The hulls as closure operators -/

section Operator

/-- The **candidate family processes of sets of arrived hypotheses**, ordered by inclusion at every
time and every outcome. -/
abbrev CandidateFamilyProcess (Ω : Type*) (I : ℕ → Finset ι) : Type _ :=
  {C : ℕ → Ω → Set (Finset ι) // ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t}

/-- The **current hull as a closure operator** on the candidate family processes of sets of arrived
hypotheses [dH26, §7.4]. Its closed elements are the loss-saturated processes. -/
def canonicalHullOperator (f : Finset ι → Finset ι → ℝ≥0∞) (I : ℕ → Finset ι) :
    ClosureOperator (CandidateFamilyProcess Ω I) :=
  .mk' (fun C ↦ ⟨canonicalHull f C I, fun _ _ _ ↦ subset_of_mem_canonicalHull⟩)
    (fun _ _ h ↦ monotone_canonicalHull h) (fun C ↦ le_canonicalHull C.property)
    fun _ ↦ canonicalHull_canonicalHull.le

@[simp]
lemma coe_canonicalHullOperator (C : CandidateFamilyProcess Ω I) :
    (canonicalHullOperator f I C : ℕ → Ω → Set (Finset ι)) = canonicalHull f C I := rfl

/-- The **running hull as a closure operator** on the candidate family processes of sets of arrived
hypotheses [dH26, §7.4], for nondecreasing arrivals. -/
def runningCanonicalHullOperator [DecidableEq ι] (f : Finset ι → Finset ι → ℝ≥0∞)
    (hI : Monotone I) : ClosureOperator (CandidateFamilyProcess Ω I) :=
  .mk' (fun C ↦ ⟨runningCanonicalHull f C I, fun _ _ _ ↦ subset_of_mem_runningCanonicalHull⟩)
    (fun _ _ h ↦ monotone_runningCanonicalHull h) (fun C ↦ le_runningCanonicalHull C.property)
    fun _ ↦ (runningCanonicalHull_runningCanonicalHull hI).le

@[simp]
lemma coe_runningCanonicalHullOperator [DecidableEq ι] (hI : Monotone I)
    (C : CandidateFamilyProcess Ω I) :
    (runningCanonicalHullOperator f hI C : ℕ → Ω → Set (Finset ι)) =
      runningCanonicalHull f C I := rfl

/-- A process is closed for the current hull exactly when it contains every set of arrived
hypotheses whose loss is, for every configuration, at most the largest loss of the candidates: the
loss-saturated processes of [dH26]. -/
lemma isClosed_canonicalHullOperator_iff {C : CandidateFamilyProcess Ω I} :
    (canonicalHullOperator f I).IsClosed C ↔ ∀ t ω, ∀ R ⊆ I t,
      (∀ S ⊆ I t, f S R ≤ ⨆ R' ∈ C.val t ω, f S R') → R ∈ C.val t ω := by
  rw [ClosureOperator.isClosed_iff_closure_le]
  exact ⟨fun h t ω R hRI hR ↦ h t ω ⟨hRI, hR⟩, fun h t ω R hR ↦ h t ω R hR.1 hR.2⟩

end Operator

end ProbabilityTheory
