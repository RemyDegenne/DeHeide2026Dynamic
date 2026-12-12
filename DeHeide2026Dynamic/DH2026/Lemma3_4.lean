/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Lemma 3.4: random-intersection localization

For a coherent dynamic intersection collection and a probability measure `P`, the evidence
`Z_t(P)` of the active true nulls (LMLExplore's `trueNullProcess`, `0` when no true null is
active) has expectation at most `1` at every almost surely finite stopping time, and, if the
collection is time-monotone, so has its supremum over time [dH26, Lemma 3.4].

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

/-- **Random-intersection localization** [dH26, Lemma 3.4]. -/
theorem lemma_3_4 (hI : Monotone I) (hE : IsDynamicECollection E H ℱ)
    (hcoh : IsFutureCoherent E I) (P : Measure Ω) [IsProbabilityMeasure P] :
    (∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ → (∀ᵐ ω ∂P, τ ω ≠ ⊤) →
        ∫⁻ ω, stoppedValue (trueNullProcess E H I P) τ ω ∂P ≤ 1) ∧
      ((∀ S : Finset ι, S.Nonempty → Monotone (E S)) →
        ∫⁻ ω, ⨆ t, trueNullProcess E H I P t ω ∂P ≤ 1) :=
  ⟨fun _ hτ hτ_top ↦ (isEProcess_trueNullProcess hI hE hcoh).lintegral_le_one_of_ae hτ hτ_top
      (mem_singleton P),
    lintegral_iSup_trueNullProcess_le_one hI hE hcoh⟩

end DeHeide2026Dynamic
