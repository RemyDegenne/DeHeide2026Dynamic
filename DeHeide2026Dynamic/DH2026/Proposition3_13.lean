/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Proposition 3.13: persistence collapses the error criteria

For a setwise persistent measurable candidate family process of sets of arrived hypotheses, FDR
control at every fixed time, simultaneous stopped FDR control and simultaneous SupFDR control are
equivalent [dH26, Proposition 3.13].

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

/-- **Persistence collapses the fixed-time, stopped and supremum criteria**
[dH26, Proposition 3.13]. -/
theorem proposition_3_13 (hI : Monotone I) (hC : ∀ t, Measurable (C t))
    (hCI : ∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) (hCmono : Monotone C) :
    ((∀ (P : Measure Ω) [IsProbabilityMeasure P] (t : ℕ),
        ∫⁻ ω, ⨆ R ∈ C t ω, fdp (activeTrueNulls H I P t) R ∂P ≤ α) ↔
        ControlsStoppedLoss fdp α C H I ℱ) ∧
      (ControlsStoppedLoss fdp α C H I ℱ ↔ ControlsSupLoss fdp α C H I) := by
  have hsup (h : ∀ (P : Measure Ω) [IsProbabilityMeasure P] (t : ℕ),
      ∫⁻ ω, ⨆ R ∈ C t ω, fdp (activeTrueNulls H I P t) R ∂P ≤ α) : ControlsSupLoss fdp α C H I :=
    controlsSupLoss_of_monotone hI (fun S R ↦ (fdp_inter_self S R).symm) hC hCI hCmono h
  have hfix (h : ControlsStoppedLoss fdp α C H I ℱ) (P : Measure Ω) [IsProbabilityMeasure P]
      (t : ℕ) : ∫⁻ ω, ⨆ R ∈ C t ω, fdp (activeTrueNulls H I P t) R ∂P ≤ α := by
    simpa only [stoppedValue_const] using
      h.lintegral_le P (isStoppingTime_const ℱ t) (.of_forall fun _ ↦ WithTop.coe_ne_top)
  exact ⟨⟨fun h ↦ (hsup h).controlsStoppedLoss, hfix⟩,
    fun h ↦ hsup (hfix h), ControlsSupLoss.controlsStoppedLoss⟩

end DeHeide2026Dynamic
