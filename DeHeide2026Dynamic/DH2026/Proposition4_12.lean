/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Proposition 4.12: persistent projective adjustment

For a projectively consistent dynamic intersection e-process collection and an adjuster `A`, the
adjusted running maxima `A (max 1 (sup_{u ≤ t} E S u))` form a time-monotone, projectively
consistent dynamic intersection e-process collection, whose dynamic e-closure is setwise
persistent and controls simultaneous SupFDR [dH26, Proposition 4.12].

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **Persistent projective adjustment** [dH26, Proposition 4.12]. -/
theorem proposition_4_12 {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [DecidableEq ι]
    {ℱ : Filtration ℕ mΩ} {H : ι → Set (Measure Ω)} {I : ℕ → Finset ι} (hI : Monotone I)
    {E : Finset ι → ℕ → Ω → ℝ≥0∞} (hE : IsDynamicECollection E H ℱ) (hproj : IsProjective E I ℱ)
    {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsAdjuster A) (α : ℝ≥0∞) :
    let Et : Finset ι → ℕ → Ω → ℝ≥0∞ := fun S t ω ↦ A (max 1 (⨆ (u) (_ : u ≤ t), E S u ω))
    IsDynamicECollection Et H ℱ ∧ (∀ S : Finset ι, S.Nonempty → Monotone (Et S)) ∧
      IsProjective Et I ℱ ∧ Monotone (dynamicEClosure fdp α Et I) ∧
      ControlsSupLoss fdp α (dynamicEClosure fdp α Et I) H I := by
  sorry

end DeHeide2026Dynamic
