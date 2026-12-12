/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Example 4.11: the horizon effect with three hypotheses

With weights `1/2, 1/4, 1/8` and evidence `(9, 1, 1)`, the projective certificate of every
horizon containing hypothesis `1` is `5`, and `{1}` meets its closure constraint at level `0.2`
at every horizon; the arithmetic means are `9`, `5` and `11/3`, and the third fails the
constraint; when the second evidence rises to `5`, the certificate becomes `6`
[dH26, Example 4.11].

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **The horizon effect with three hypotheses** [dH26, Example 4.11]. -/
theorem example_4_11 :
    let w : ℕ → ℝ≥0∞ := fun i ↦ if i = 1 then 1 / 2 else if i = 2 then 1 / 4 else
      if i = 3 then 1 / 8 else 0
    let x : ℕ → ℝ≥0∞ := fun i ↦ if i = 1 then 9 else 1
    (∀ S ∈ ({{1}, {1, 2}, {1, 2, 3}} : Set (Finset ℕ)),
      weightedCertificate w x S = 5 ∧ fdp S {1} ≤ 1 / 5 * weightedCertificate w x S) ∧
    (∑ i ∈ ({1} : Finset ℕ), x i) / 1 = 9 ∧ (∑ i ∈ ({1, 2} : Finset ℕ), x i) / 2 = 5 ∧
    (∑ i ∈ ({1, 2, 3} : Finset ℕ), x i) / 3 = 11 / 3 ∧
    fdp ({1} : Finset ℕ) {1} ≤ 1 / 5 * 9 ∧ fdp ({1, 2} : Finset ℕ) {1} ≤ 1 / 5 * 5 ∧
    ¬ fdp ({1, 2, 3} : Finset ℕ) {1} ≤ 1 / 5 * (11 / 3) ∧
    weightedCertificate w (Function.update x 2 5) {1, 2} = 6 := by
  sorry

end DeHeide2026Dynamic
