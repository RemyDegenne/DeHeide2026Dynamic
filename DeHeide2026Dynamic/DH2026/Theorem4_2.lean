/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Theorem 4.2: static-to-any-time transfer for pointwise mergers

A measurable map of finitely many e-values is an arbitrary-dependence e-merging function
(LMLExplore's `IsEMerging`) exactly when it is a pointwise e-process merger; the admissible ones
are the same, and they are the weighted means `λ₀ + ∑ k, λ_k x_k` with `λ₀ + ∑ k, λ_k = 1`, at the
finite points [dH26, Theorem 4.2]. The paper's mergers are increasing maps on `[0, ∞)^K`; here
they are measurable maps on `[0, ∞]^K`, compared at the finite points.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **Static-to-any-time transfer for pointwise mergers** [dH26, Theorem 4.2]. -/
theorem theorem_4_2 {κ : Type} [Fintype κ] (F : (κ → ℝ≥0∞) → ℝ≥0∞) :
    (IsEMerging F ↔ IsProcessMerger F) ∧
      (IsAdmissibleEMerging F ↔ IsAdmissible (𝓟 {x | ∀ k, x k ≠ ∞}) {G | IsProcessMerger G} F) ∧
      (IsAdmissible (𝓟 {x | ∀ k, x k ≠ ∞}) {G | IsProcessMerger G} F ↔
        IsProcessMerger F ∧ ∃ (l₀ : ℝ≥0∞) (l : κ → ℝ≥0∞), l₀ + ∑ k, l k = 1 ∧
          ∀ x : κ → ℝ≥0∞, (∀ k, x k ≠ ∞) → F x = l₀ + ∑ k, l k * x k) := by
  sorry

end DeHeide2026Dynamic
