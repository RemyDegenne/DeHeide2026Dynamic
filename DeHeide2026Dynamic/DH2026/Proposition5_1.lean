/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Proposition 5.1: global validity with a shared control

For a treatment arm activated at time `a ≥ 1`, whose outcome `X_t` and the shared control outcome
`C_t` are, given the global past `ℱ (t - 1)`, independent with laws `N(μ, 1)` and `N(0, 1)`, with
`μ ≤ 0`, the shared-control process `∏_{a ≤ u ≤ t} exp (λ Z_u - λ² / 2)`,
`Z_u = (X_u - C_u) / √2`, is a test supermartingale for the global filtration
[dH26, Proposition 5.1]. Nothing is assumed on the other arms, whose outcomes may share the
control; the paper's conditioning on `ℱ_{a - 1}` at activation needs `a ≥ 1`.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **Global validity with a shared control** [dH26, Proposition 5.1]. -/
theorem proposition_5_1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X C : ℕ → Ω → ℝ} {a : ℕ} (ha : 0 < a) {μ : ℝ}
    (hμ : μ ≤ 0) {l : ℝ} (hl : 0 < l) (hX : ∀ t, a ≤ t → Measurable[ℱ t] (X t))
    (hC : ∀ t, a ≤ t → Measurable[ℱ t] (C t))
    (hlaw : ∀ t, a ≤ t → ∃ κ : Kernel[ℱ (t - 1)] Ω(ℝ × ℝ),
      HasCondDistrib (m𝓧 := ℱ (t - 1)) (fun ω ↦ (X t ω, C t ω)) id κ P ∧
        ∀ ω, κ ω = (gaussianReal μ 1).prod (gaussianReal 0 1)) :
    IsTestSupermartingale (sharedControlProcess a l X C) ℱ {P} := by
  sorry

end DeHeide2026Dynamic
