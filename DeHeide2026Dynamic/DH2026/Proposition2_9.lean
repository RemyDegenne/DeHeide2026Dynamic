/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Proposition 2.9: nondecreasing e-processes

A nonnegative adapted nondecreasing process is valid at every almost surely finite stopping time
exactly when its expectation is at most `1` at every fixed time, exactly when its supremum has
expectation at most `1`, under every member of the null [dH26, Proposition 2.9]. The null need not
consist of probability measures. The last equivalence also identifies LMLExplore's `IsEProcess`,
validity at the bounded stopping times.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **Nondecreasing e-processes** [dH26, Proposition 2.9]: for a nondecreasing adapted process,
validity at the almost surely finite stopping times, validity at the fixed times, validity of the
supremum, and LMLExplore's `IsEProcess` are equivalent. -/
theorem proposition_2_9 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {V : ℕ → Ω → ℝ≥0∞} (hV : Adapted ℱ V) (hmono : Monotone V) (H : Set (Measure Ω)) :
    ((∀ P ∈ H, ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ → (∀ᵐ ω ∂P, τ ω ≠ ⊤) →
        ∫⁻ ω, stoppedValue V τ ω ∂P ≤ 1) ↔ ∀ P ∈ H, ∀ t, ∫⁻ ω, V t ω ∂P ≤ 1) ∧
      ((∀ P ∈ H, ∀ t, ∫⁻ ω, V t ω ∂P ≤ 1) ↔ ∀ P ∈ H, ∫⁻ ω, ⨆ t, V t ω ∂P ≤ 1) ∧
      (IsEProcess V ℱ H ↔ ∀ P ∈ H, ∀ t, ∫⁻ ω, V t ω ∂P ≤ 1) := by
  sorry

end DeHeide2026Dynamic
