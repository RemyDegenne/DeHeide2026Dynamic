/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Proposition 3.2: coherence is needed for the forward theorem

There are two true null hypotheses, deterministic active sets and a dynamic intersection
collection of nonnegative test martingales whose dynamic e-closure at level `1/2` has stopped FDR
equal to `1` at some finite stopping time [dH26, Proposition 3.2]: fixed-intersection validity
alone does not give the forward theorem. The nulls are the single law of the example, so the
guarantees, which LMLExplore states for every probability measure, see only it.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **Coherence is needed for the forward theorem** [dH26, Proposition 3.2]. -/
theorem proposition_3_2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (H : Fin 2 → Set (Measure Ω)) (I : ℕ → Finset (Fin 2))
      (E : Finset (Fin 2) → ℕ → Ω → ℝ≥0∞),
      Monotone I ∧ (∀ i, P ∈ H i) ∧
        (∀ S : Finset (Fin 2), S.Nonempty →
          IsTestMartingale (E S) ℱ {Q | IsProbabilityMeasure Q ∧ ∀ i ∈ S, Q ∈ H i}) ∧
        ∃ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ ∧ (∀ ω, τ ω ≠ ⊤) ∧
          ∫⁻ ω, stoppedValue (fun t ω ↦ ⨆ R ∈ dynamicEClosure fdp (1 / 2) E I t ω,
            fdp (activeTrueNulls H I P t) R) τ ω ∂P = 1 := by
  sorry

end DeHeide2026Dynamic
