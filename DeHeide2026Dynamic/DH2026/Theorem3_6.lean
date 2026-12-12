/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Theorem 3.6: the dynamic e-closure principle for stopped FDR

For a future-extension coherent dynamic intersection e-process collection, the dynamic e-closure
controls simultaneous stopped FDR at level `α` [dH26, Theorem 3.6]. The consequence for a
measurable selection from the family is not stated separately.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [DecidableEq ι] {ℱ : Filtration ℕ mΩ}
  {H : ι → Set (Measure Ω)} {I : ℕ → Finset ι} {E : Finset ι → ℕ → Ω → ℝ≥0∞}
  {C : ℕ → Ω → Set (Finset ι)} {α : ℝ≥0∞}

/-- **The dynamic e-closure principle for stopped FDR** [dH26, Theorem 3.6]. -/
theorem theorem_3_6 (hI : Monotone I) (hE : IsDynamicECollection E H ℱ)
    (hcoh : IsFutureCoherent E I) (α : ℝ≥0∞) :
    ControlsStoppedLoss fdp α (dynamicEClosure fdp α E I) H I ℱ :=
  controlsStoppedLoss_dynamicEClosure hI fdp_empty_left hE hcoh

end DeHeide2026Dynamic
