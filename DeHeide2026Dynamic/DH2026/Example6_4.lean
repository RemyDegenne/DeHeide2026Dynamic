/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# §6.4: fixed-time PRDS is not enough for stopping-time BH

For every `α ∈ (0, 1)` there are two p-processes, each valid under optional stopping and
independent of the other at every fixed time, and a stopping time bounded by `3`, such that BH at
level `α` applied at the stopping time has FDR `α + (1 - α) α² / 4 > α` under the global null
[dH26, §6.4, (6.6)]. BH on p-values is written as `eBH` on their inverses.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **Fixed-time PRDS is not enough for stopping-time BH** [dH26, §6.4]. -/
theorem example_6_4 {α : ℝ} (hα : α ∈ Ioo 0 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (p : Fin 2 → ℕ → Ω → ℝ≥0∞) (τ : Ω → WithTop ℕ),
      (∀ i, IsPProcess (p i) ℱ {P}) ∧ (∀ t, IndepFun (p 0 t) (p 1 t) P) ∧
        IsStoppingTime ℱ τ ∧ (∀ ω, τ ω ≤ 3) ∧
        ∫⁻ ω, fdp Finset.univ (eBH (fun i ↦ (stoppedValue (p i) τ ω)⁻¹) (ENNReal.ofReal α)) ∂P =
          ENNReal.ofReal (α + (1 - α) * α ^ 2 / 4) := by
  sorry

end DeHeide2026Dynamic
