/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs
public import DeHeide2026Dynamic.ForLMLExplore.EValues.MultipleTesting.CanonicalHull

/-!
# Theorem 7.3: minimality of the canonical certificates

If the dynamic e-closure of a future-extension coherent collection contains a candidate family
process, the canonical current certificates are at most the collection, and, if the collection is
also time-monotone, so are the canonical running certificates [dH26, Theorem 7.3].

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

set_option linter.unusedVariables false in
/-- **Minimality of the canonical certificates** [dH26, Theorem 7.3]. The paper's levels are
positive, but the proof does not use `α ≠ 0`. -/
@[nolint unusedArguments]
theorem theorem_7_3 (hα₀ : α ≠ 0) (hcoh : IsFutureCoherent E I)
    (hC : ∀ t ω, C t ω ⊆ dynamicEClosure fdp α E I t ω) :
    (∀ S : Finset ι, S.Nonempty → ∀ t ω, lossECollection fdp α C I S t ω ≤ E S t ω) ∧
      ((∀ S : Finset ι, S.Nonempty → Monotone (E S)) →
        ∀ S : Finset ι, S.Nonempty → ∀ t ω, runningLossECollection fdp α C I S t ω ≤ E S t ω) := by
  refine ⟨fun S _ t ω ↦ ?_, fun hmono S hS t ω ↦
    hcoh.runningLossECollection_le (hmono S hS) fdp_empty_left fun u _ ↦ hC u ω⟩
  rcases (S ∩ I t).eq_empty_or_nonempty with h | h
  · simp [lossECollection_eq_zero fdp_empty_left h]
  · exact hcoh.lossECollection_le (hC t ω) h

end DeHeide2026Dynamic
