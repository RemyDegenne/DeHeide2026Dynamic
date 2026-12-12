/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Fact B.2: a nondecreasing supermartingale is constant

An integrable supermartingale that is almost surely nondecreasing is almost surely constant
[dH26, Fact B.2]: a nonconstant time-monotone e-process is not a test supermartingale.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **A nondecreasing supermartingale is constant** [dH26, Fact B.2]. -/
theorem fact_B_2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    {P : Measure Ω} [IsFiniteMeasure P] (hM : Supermartingale M ℱ P)
    (hinc : ∀ t, M t ≤ᵐ[P] M (t + 1)) (t : ℕ) : M (t + 1) =ᵐ[P] M t := by
  have h := hM.setIntegral_le t.le_succ MeasurableSet.univ
  simp only [setIntegral_univ] at h
  exact ((integral_eq_iff_of_ae_le (hM.integrable t) (hM.integrable (t + 1)) (hinc t)).1
    ((integral_mono_ae (hM.integrable t) (hM.integrable (t + 1)) (hinc t)).antisymm h)).symm

end DeHeide2026Dynamic
