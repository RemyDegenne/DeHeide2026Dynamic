/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Theorem 3.10: the characterization for stopped FDR

An adapted candidate family process of sets of arrived hypotheses controls simultaneous stopped FDR
at level `α ∈ (0, ∞)` exactly when it is contained in the dynamic e-closure of a future-extension
coherent dynamic intersection e-process collection [dH26, Theorem 3.10].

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

/-- **The necessary and sufficient dynamic e-closure for stopped FDR** [dH26, Theorem 3.10]. -/
theorem theorem_3_10 (hI : Monotone I) (hα₀ : α ≠ 0) (hα : α ≠ ∞) (hC : Adapted ℱ C)
    (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) :
    ControlsStoppedLoss fdp α C H I ℱ ↔ ∃ E : Finset ι → ℕ → Ω → ℝ≥0∞,
      IsDynamicECollection E H ℱ ∧ IsFutureCoherent E I ∧
        ∀ t ω, C t ω ⊆ dynamicEClosure fdp α E I t ω :=
  controlsStoppedLoss_iff_exists_subset_dynamicEClosure hI hα₀ hα fdp_empty_left
    (fun _ _ _ ↦ fdp_mono_left) hC hCI

end DeHeide2026Dynamic
