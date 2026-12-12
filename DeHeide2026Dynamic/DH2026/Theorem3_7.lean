/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Theorem 3.7: the persistent dynamic e-closure principle

For a future-extension coherent and time-monotone collection, the dynamic e-closure controls
simultaneous SupFDR and is setwise persistent [dH26, Theorem 3.7].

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

/-- **The persistent dynamic e-closure principle** [dH26, Theorem 3.7]. -/
theorem theorem_3_7 (hI : Monotone I) (hE : IsDynamicECollection E H ℱ)
    (hcoh : IsFutureCoherent E I) (hmono : ∀ S : Finset ι, S.Nonempty → Monotone (E S))
    (α : ℝ≥0∞) :
    ControlsSupLoss fdp α (dynamicEClosure fdp α E I) H I ∧
      Monotone (dynamicEClosure fdp α E I) :=
  ⟨controlsSupLoss_dynamicEClosure hI fdp_empty_left hE hcoh hmono,
    monotone_dynamicEClosure hI fdp_empty_left (fun S R ↦ (fdp_inter_self S R).symm) hcoh hmono⟩

end DeHeide2026Dynamic
