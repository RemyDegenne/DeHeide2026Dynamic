/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs
public import DeHeide2026Dynamic.ForLMLExplore.EValues.EProcess.Monotone

/-!
# After Definition 2.7: a normalized nondecreasing e-process is trivial

A nondecreasing e-process with initial value `1` is almost surely equal to `1` at every time, under
every member of the null [dH26, after Definition 2.7; Appendix B.6]: hence nontrivial time-monotone
certificates must start below `1`.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **A normalized nondecreasing e-process is trivial** [dH26, after Definition 2.7]. -/
theorem remark_2_7 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {V : ℕ → Ω → ℝ≥0∞} (hmono : Monotone V) (hV0 : ∀ ω, V 0 ω = 1) {H : Set (Measure Ω)}
    (hV : IsEProcess V ℱ H) {P : Measure Ω} (hP : P ∈ H) [IsProbabilityMeasure P] (t : ℕ) :
    V t =ᵐ[P] fun _ ↦ 1 := by
  have h0 : V 0 = fun _ ↦ 1 := funext hV0
  exact h0 ▸ (hV.ae_eq_of_ae_le hP (by simp [hV0]) (.of_forall (hmono t.zero_le))).symm

end DeHeide2026Dynamic
