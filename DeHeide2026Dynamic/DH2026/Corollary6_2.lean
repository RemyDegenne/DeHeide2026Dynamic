/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs
import DeHeide2026Dynamic.ForLMLExplore.EValues.MultipleTesting.DynamicEClosure
import LMLExplore.EValues.MultipleTesting.OnlineEBH

/-!
# Corollary 6.2: persistent closed eBH

For a fixed finite family, global coordinate e-processes and an adjuster `A`, the closed-eBH family
of the adjusted coordinates `A (max 1 (sup_{u ≤ t} M i u))` is setwise persistent, controls
simultaneous SupFDR at level `α`, and contains at every time the eBH rejection set of the adjusted
coordinates [dH26, Corollary 6.2].

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

section AdjustedCoordinate

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ → Ω → ℝ≥0∞} {A : ℝ≥0∞ → ℝ≥0∞}

/-- The adjusted running maximum `A (max 1 (sup_{u ≤ t} M u))` is nondecreasing in time. -/
lemma monotone_comp_max_biSup (hA : IsAdjuster A) (M : ℕ → Ω → ℝ≥0∞) :
    Monotone fun t ω ↦ A (max 1 (⨆ (u) (_ : u ≤ t), M u ω)) := fun _ _ hst _ ↦
  hA.monotoneOn (Set.mem_Ici.2 (le_max_left _ _)) (Set.mem_Ici.2 (le_max_left _ _)) <|
    max_le_max_left 1 <| biSup_mono fun _ hu ↦ le_trans hu hst

/-- The adjusted running maximum `A (max 1 (sup_{u ≤ t} M u))` of an e-process is an e-process:
e-lifting, with the running maximum written as a supremum. -/
lemma isEProcess_comp_max_biSup {ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)} (hA : IsAdjuster A)
    (hS : ∀ P ∈ S, P univ ≤ 1) (hM : IsEProcess M ℱ S) :
    IsEProcess (fun t ω ↦ A (max 1 (⨆ (u) (_ : u ≤ t), M u ω))) ℱ S := by
  simpa only [partialSups_eq_biSup, iSup_apply] using
    hM.isEProcess_comp_max_partialSups hA hS le_rfl

end AdjustedCoordinate

/-- **Persistent closed eBH** [dH26, Corollary 6.2]. -/
theorem corollary_6_2 {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℕ mΩ} {H : ι → Set (Measure Ω)} {M : ι → ℕ → Ω → ℝ≥0∞}
    (hM : ∀ i, IsEProcess (M i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i})
    {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsAdjuster A) (α : ℝ≥0∞) :
    let Mt : ι → ℕ → Ω → ℝ≥0∞ := fun i t ω ↦ A (max 1 (⨆ (u) (_ : u ≤ t), M i u ω))
    let cl := dynamicEClosure fdp α (fun S t ω ↦ meanECollection (fun i ↦ Mt i t) S ω)
      fun _ ↦ Finset.univ
    Monotone cl ∧ ControlsSupLoss fdp α cl H (fun _ ↦ Finset.univ) ∧
      ∀ t ω, eBH (fun i ↦ Mt i t ω) α ∈ cl t ω := by
  intro Mt cl
  have hMt (i : ι) : IsEProcess (Mt i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i} :=
    isEProcess_comp_max_biSup hA (fun _ hP ↦ have := hP.1; prob_le_one) (hM i)
  have hE := (isDynamicECollection_meanECollection hMt).of_isProbabilityMeasure
  have hcoh : IsFutureCoherent (fun S t ω ↦ meanECollection (fun i ↦ Mt i t) S ω)
      fun _ ↦ Finset.univ := ⟨fun _ _ _ ↦ by simp⟩
  have hmono (S : Finset ι) (_ : S.Nonempty) :
      Monotone fun t ω ↦ meanECollection (fun i ↦ Mt i t) S ω := fun s t hst ω ↦ by
    simp only [meanECollection_def]
    gcongr with i
    exact monotone_comp_max_biSup hA (M i) hst ω
  refine ⟨monotone_dynamicEClosure monotone_const fdp_empty_left
      (fun S R ↦ (fdp_inter_self S R).symm) hcoh hmono,
    controlsSupLoss_dynamicEClosure monotone_const fdp_empty_left hE hcoh hmono, fun t ω ↦ ?_⟩
  refine mem_dynamicEClosure.2 ⟨Finset.subset_univ _, fun S _ _ ↦ ?_⟩
  rw [meanECollection_def]
  exact isMeanConsistent_iff.1 isMeanConsistent_eBH S

end DeHeide2026Dynamic
