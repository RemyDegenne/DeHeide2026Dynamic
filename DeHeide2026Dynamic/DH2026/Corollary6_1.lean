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
# Corollary 6.1: stopped closed eBH

For a fixed finite family of hypotheses and global coordinate e-processes, the closed-eBH family,
the dynamic e-closure of the arithmetic means of the coordinates, controls simultaneous stopped
FDR at level `α` under arbitrary dependence [dH26, Corollary 6.1]. The consequence for a
measurable selection is not stated separately.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **Stopped closed eBH** [dH26, Corollary 6.1]. -/
theorem corollary_6_1 {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℕ mΩ} {H : ι → Set (Measure Ω)} {M : ι → ℕ → Ω → ℝ≥0∞}
    (hM : ∀ i, IsEProcess (M i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i}) (α : ℝ≥0∞) :
    ControlsStoppedLoss fdp α
      (dynamicEClosure fdp α (fun S t ω ↦ meanECollection (fun i ↦ M i t) S ω)
        fun _ ↦ Finset.univ) H (fun _ ↦ Finset.univ) ℱ :=
  controlsStoppedLoss_dynamicEClosure monotone_const fdp_empty_left
    (isDynamicECollection_meanECollection hM).of_isProbabilityMeasure ⟨fun _ _ _ ↦ by simp⟩

end DeHeide2026Dynamic
