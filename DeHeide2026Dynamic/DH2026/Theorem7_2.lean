/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Theorem 7.2: the canonical persistent representation

If a candidate family process controls simultaneous SupFDR at level `α ∈ (0, ∞)`, its normalized
running losses (LMLExplore's `runningLossECollection`) form a future-extension coherent,
time-monotone dynamic intersection e-process collection whose dynamic e-closure contains it
[dH26, Theorem 7.2].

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

/-- **The canonical persistent representation** [dH26, Theorem 7.2]. -/
theorem theorem_7_2 (hI : Monotone I) (hα₀ : α ≠ 0) (hα : α ≠ ∞) (hC : Adapted ℱ C)
    (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) (h : ControlsSupLoss fdp α C H I) :
    IsDynamicECollection (runningLossECollection fdp α C I) H ℱ ∧
      IsFutureCoherent (runningLossECollection fdp α C I) I ∧
      (∀ S : Finset ι, S.Nonempty → Monotone (runningLossECollection fdp α C I S)) ∧
      ∀ t ω, C t ω ⊆ dynamicEClosure fdp α (runningLossECollection fdp α C I) I t ω :=
  ⟨h.isDynamicECollection_runningLossECollection hα₀ (fun _ _ _ ↦ fdp_mono_left) hC hCI,
    isFutureCoherent_runningLossECollection hI, fun S _ ↦ monotone_runningLossECollection S,
    subset_dynamicEClosure_runningLossECollection hα₀ hα hCI⟩

end DeHeide2026Dynamic
