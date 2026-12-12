/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs
public import DeHeide2026Dynamic.DH2026.Theorem3_7

/-!
# Theorem 3.11: the characterization for SupFDR

An adapted candidate family process of sets of arrived hypotheses controls simultaneous SupFDR at
level `α ∈ (0, ∞)` exactly when it is contained in the dynamic e-closure of a future-extension
coherent and time-monotone dynamic intersection e-process collection; the closure of every such
collection is setwise persistent [dH26, Theorem 3.11].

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

/-- **The necessary and sufficient dynamic e-closure for SupFDR** [dH26, Theorem 3.11]. -/
theorem theorem_3_11 (hI : Monotone I) (hα₀ : α ≠ 0) (hα : α ≠ ∞) (hC : Adapted ℱ C)
    (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) :
    (ControlsSupLoss fdp α C H I ↔ ∃ E : Finset ι → ℕ → Ω → ℝ≥0∞,
      IsDynamicECollection E H ℱ ∧ IsFutureCoherent E I ∧
        (∀ S : Finset ι, S.Nonempty → Monotone (E S)) ∧
          ∀ t ω, C t ω ⊆ dynamicEClosure fdp α E I t ω) ∧
      ∀ E : Finset ι → ℕ → Ω → ℝ≥0∞, IsDynamicECollection E H ℱ → IsFutureCoherent E I →
        (∀ S : Finset ι, S.Nonempty → Monotone (E S)) → Monotone (dynamicEClosure fdp α E I) :=
  ⟨controlsSupLoss_iff_exists_subset_dynamicEClosure hI hα₀ hα fdp_empty_left
      (fun _ _ _ ↦ fdp_mono_left) hC hCI,
    fun _ hE hcoh hmono ↦ (theorem_3_7 hI hE hcoh hmono α).2⟩

end DeHeide2026Dynamic
