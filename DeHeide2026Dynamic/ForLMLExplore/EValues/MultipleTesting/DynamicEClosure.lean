/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.DynamicEClosure

/-!
# Dynamic intersection e-process collections and probability measures

Addition to `LMLExplore.EValues.MultipleTesting.DynamicEClosure`: in a dynamic intersection
e-process collection [dH26, Definition 2.4] the measures of the nulls that are not probability
measures play no role.

## Main statements

* `ProbabilityTheory.IsDynamicECollection.of_isProbabilityMeasure`: a collection for the nulls
  `H i` restricted to the probability measures is one for `H`.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {H : ι → Set (Measure Ω)}
  {E : Finset ι → ℕ → Ω → ℝ≥0∞}

/-- A dynamic intersection e-process collection for the nulls restricted to the probability
measures is one for the nulls themselves. -/
lemma IsDynamicECollection.of_isProbabilityMeasure
    (hE : IsDynamicECollection E (fun i ↦ {P | IsProbabilityMeasure P ∧ P ∈ H i}) ℱ) :
    IsDynamicECollection E H ℱ where
  isEProcess S hS := (hE.isEProcess S hS).anti_set fun _ hP ↦
    Set.mem_ofPred.2 ⟨hP.1, fun i hi ↦ Set.mem_ofPred.2 ⟨hP.1, hP.2 i hi⟩⟩

end ProbabilityTheory
