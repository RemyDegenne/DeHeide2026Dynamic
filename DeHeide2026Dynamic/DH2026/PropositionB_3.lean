/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Proposition B.3: adjusted running maxima are not exhaustive

On every filtered probability space, the deterministic process `V 0 = 0`, `V t = 1/2` for
`t ≥ 1` is a nonconstant nondecreasing e-process that is not the adjusted running maximum
`A (max 1 (sup_{u ≤ t} E u))` of an e-process `E` with `E 0 = 1`, for any adjuster `A`
[dH26, Proposition B.3]. The paper states the existence of such a process; the statement gives it
on every filtered probability space.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **Adjusted running maxima are not exhaustive** [dH26, Proposition B.3]. -/
theorem proposition_B_3 {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ V : ℕ → Ω → ℝ≥0∞, IsEProcess V ℱ {P} ∧ Monotone V ∧ V 0 ≠ V 1 ∧
      ¬ ∃ (A : ℝ≥0∞ → ℝ≥0∞) (E : ℕ → Ω → ℝ≥0∞), IsAdjuster A ∧ IsEProcess E ℱ {P} ∧
        (∀ ω, E 0 ω = 1) ∧ ∀ t ω, V t ω = A (max 1 (⨆ (u) (_ : u ≤ t), E u ω)) := by
  sorry

end DeHeide2026Dynamic
