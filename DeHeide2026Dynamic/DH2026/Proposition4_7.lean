/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs
public import DeHeide2026Dynamic.ForLMLExplore.EValues.Merging.ProjectiveFamily

/-!
# Proposition 4.7: projective mergers generate dynamic collections

A neutral-padding projective family of pointwise e-process mergers, applied to coordinate
e-processes equal to `1` before their hypothesis arrives, gives a projectively consistent dynamic
intersection e-process collection [dH26, Proposition 4.7].

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

variable {Ω ι : Type} {mΩ : MeasurableSpace Ω} [DecidableEq ι] {ℱ : Filtration ℕ mΩ}
  {H : ι → Set (Measure Ω)} {I : ℕ → Finset ι}

/-- **Projective mergers generate dynamic intersection collections** [dH26, Proposition 4.7]. -/
theorem proposition_4_7 {F : (S : Finset ι) → (S → ℝ≥0∞) → ℝ≥0∞}
    (hF : IsProjectiveMergerFamily F) {M : ι → ℕ → Ω → ℝ≥0∞}
    (hM : ∀ i, IsEProcess (M i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i})
    (hdormant : ∀ i t, i ∉ I t → ∀ ω, M i t ω = 1) :
    IsDynamicECollection (fun S t ω ↦ F S fun i : S ↦ M i t ω) H ℱ ∧
      IsProjective (fun S t ω ↦ F S fun i : S ↦ M i t ω) I ℱ := by
  exact ⟨isDynamicECollection_of_isEMerging (fun S hS ↦ (hF.isProcessMerger S hS).isEMerging) hM,
    isProjective_of_padOne_eq hF.padOne_eq hdormant⟩

end DeHeide2026Dynamic
