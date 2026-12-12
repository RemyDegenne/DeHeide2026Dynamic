/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Example 3.5: stopped FDR without SupFDR

There is a candidate family process, for two hypotheses active from time `0`, the first true and
the second false, that controls simultaneous stopped FDR at level `1/2` and whose expected
supremum FDP is `3/4` [dH26, Example 3.5]: stopped FDR does not imply SupFDR.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **Stopped FDR without SupFDR** [dH26, Example 3.5]. -/
theorem example_3_5 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (H : Fin 2 → Set (Measure Ω))
      (C : ℕ → Ω → Set (Finset (Fin 2))),
      P ∈ H 0 ∧ P ∉ H 1 ∧ ControlsStoppedLoss fdp (1 / 2) C H (fun _ ↦ Finset.univ) ℱ ∧
        ∫⁻ ω, ⨆ t, ⨆ R ∈ C t ω, fdp (activeTrueNulls H (fun _ ↦ Finset.univ) P t) R ∂P =
          3 / 4 := by
  sorry

end DeHeide2026Dynamic
