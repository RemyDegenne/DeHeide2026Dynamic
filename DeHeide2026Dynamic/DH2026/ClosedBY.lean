/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# §6.3: persistent closed BY

For a fixed finite family and nonincreasing coordinate p-processes valid under optional stopping,
the averages over `S` of the closed-BY calibrators `q_{#S, α}` of the coordinates form a
time-monotone dynamic intersection e-process collection, whose dynamic e-closure is setwise
persistent and controls simultaneous SupFDR at level `α` [dH26, §6.3], with the construction of
[dH26, Appendix B.4]. The containment of the BY rejection set is not stated.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **Persistent closed BY** [dH26, §6.3]. -/
theorem closed_by {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℕ mΩ} {H : ι → Set (Measure Ω)} {α : ℝ} (hα : α ∈ Ioc 0 1)
    {p : ι → ℕ → Ω → ℝ≥0∞} (hp : ∀ i, IsPProcess (p i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i})
    (hanti : ∀ i, Antitone (p i)) :
    let E : Finset ι → ℕ → Ω → ℝ≥0∞ := fun S t ω ↦
      (∑ i ∈ S, closedBYCalibrator S.card α (p i t ω)) / S.card
    IsDynamicECollection E H ℱ ∧ (∀ S : Finset ι, S.Nonempty → Monotone (E S)) ∧
      Monotone (dynamicEClosure fdp (ENNReal.ofReal α) E fun _ ↦ Finset.univ) ∧
      ControlsSupLoss fdp (ENNReal.ofReal α) (dynamicEClosure fdp (ENNReal.ofReal α) E
        fun _ ↦ Finset.univ) H (fun _ ↦ Finset.univ) := by
  sorry

end DeHeide2026Dynamic
