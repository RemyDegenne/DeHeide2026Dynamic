/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Theorem 7.1: the canonical stopped-FDR representation

If a candidate family process controls simultaneous stopped FDR at level `α ∈ (0, ∞)`, its
normalized current losses `E^{S,can}_t = α⁻¹ max_{R ∈ C_t} FDP_{S ∩ I_t}(R)` (LMLExplore's
`lossECollection`) form a future-extension coherent dynamic intersection e-process collection
whose dynamic e-closure contains it [dH26, Theorem 7.1].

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

/-- **The canonical stopped-FDR representation** [dH26, Theorem 7.1]. -/
theorem theorem_7_1 (hα₀ : α ≠ 0) (hα : α ≠ ∞) (hC : Adapted ℱ C)
    (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) (h : ControlsStoppedLoss fdp α C H I ℱ) :
    IsDynamicECollection (lossECollection fdp α C I) H ℱ ∧
      IsFutureCoherent (lossECollection fdp α C I) I ∧
      ∀ t ω, C t ω ⊆ dynamicEClosure fdp α (lossECollection fdp α C I) I t ω :=
  ⟨h.isDynamicECollection_lossECollection hα₀ (fun _ _ _ ↦ fdp_mono_left) hC hCI,
    isFutureCoherent_lossECollection, subset_dynamicEClosure_lossECollection hα₀ hα hCI⟩

end DeHeide2026Dynamic
