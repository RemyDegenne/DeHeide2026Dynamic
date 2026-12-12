/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.Truncation

/-!
# The truncation of e-values to the grid of e-BH: further values

Additions to `LMLExplore.EValues.MultipleTesting.Truncation`, on the truncation
`ProbabilityTheory.eBHTruncation K`, the rounding down to the grid `{K / j | 1 ≤ j ≤ K} ∪ {0}` of
e-BH [WR22, (7)].

## Main statements

* `ProbabilityTheory.div_le_eBHTruncation_iff`: a grid point is at most the truncation of `x`
  exactly when it is at most `x`.
* `ProbabilityTheory.eBHTruncation_le_natCast`, `ProbabilityTheory.eBHTruncation_top`: the
  truncation is at most `K`, its value at `∞`.
* `ProbabilityTheory.eBHTruncation_one_left`: for one hypothesis, the truncation is the indicator
  of `[1, ∞]`.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

public section

open scoped ENNReal

namespace ProbabilityTheory

variable {K j : ℕ} {x : ℝ≥0∞}

/-- A grid point `K / j`, `1 ≤ j ≤ K`, is at most the truncation of `x` exactly when it is at most
`x`. -/
lemma div_le_eBHTruncation_iff (hj : 1 ≤ j) (hjK : j ≤ K) :
    (K : ℝ≥0∞) / j ≤ eBHTruncation K x ↔ (K : ℝ≥0∞) / j ≤ x :=
  ⟨fun h ↦ h.trans (eBHTruncation_le K x), div_le_eBHTruncation hj hjK⟩

/-- The truncation is at most the number `K` of hypotheses. -/
lemma eBHTruncation_le_natCast (K : ℕ) (x : ℝ≥0∞) : eBHTruncation K x ≤ K := by
  rcases (isGreatest_eBHTruncation K x).1.1 with h | ⟨j, hj, h⟩
  · simp [h]
  · exact h.symm.trans_le (ENNReal.div_le_of_le_mul
      (le_mul_of_one_le_right' (Nat.one_le_cast.2 hj.1)))

/-- The truncation is finite. -/
@[simp]
lemma eBHTruncation_ne_top (K : ℕ) (x : ℝ≥0∞) : eBHTruncation K x ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top K) (eBHTruncation_le_natCast K x)

@[simp]
lemma eBHTruncation_zero_right (K : ℕ) : eBHTruncation K 0 = 0 :=
  eBHTruncation_of_lt_one zero_lt_one

/-- The truncation of `∞` is the largest grid point `K`. -/
@[simp]
lemma eBHTruncation_top (K : ℕ) : eBHTruncation K ∞ = K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · exact le_antisymm (eBHTruncation_le_natCast K ∞) <| by
      simpa using div_le_eBHTruncation (K := K) le_rfl hK le_top

/-- For one hypothesis, the grid is `{0, 1}`. -/
lemma eBHTruncation_one_left (x : ℝ≥0∞) : eBHTruncation 1 x = if 1 ≤ x then 1 else 0 := by
  simp [eBHTruncation_eq_add_sum one_ne_zero]

end ProbabilityTheory
