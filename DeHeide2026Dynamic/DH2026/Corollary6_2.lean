/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Corollary 6.2: persistent closed eBH

For a fixed finite family, global coordinate e-processes and an adjuster `A`, the closed-eBH family
of the adjusted coordinates `A (max 1 (sup_{u ≤ t} M i u))` is setwise persistent, controls
simultaneous SupFDR at level `α`, and contains at every time the eBH rejection set of the adjusted
coordinates [dH26, Corollary 6.2].

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **Persistent closed eBH** [dH26, Corollary 6.2]. -/
theorem corollary_6_2 {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℕ mΩ} {H : ι → Set (Measure Ω)} {M : ι → ℕ → Ω → ℝ≥0∞}
    (hM : ∀ i, IsEProcess (M i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i})
    {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsAdjuster A) (α : ℝ≥0∞) :
    let Mt : ι → ℕ → Ω → ℝ≥0∞ := fun i t ω ↦ A (max 1 (⨆ (u) (_ : u ≤ t), M i u ω))
    let cl := dynamicEClosure fdp α (fun S t ω ↦ meanECollection (fun i ↦ Mt i t) S ω)
      fun _ ↦ Finset.univ
    Monotone cl ∧ ControlsSupLoss fdp α cl H (fun _ ↦ Finset.univ) ∧
      ∀ t ω, eBH (fun i ↦ Mt i t ω) α ∈ cl t ω := by
  sorry

end DeHeide2026Dynamic
