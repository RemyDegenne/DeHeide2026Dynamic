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
  intro w x
  have hw1 : w 1 = 1 / 2 := by simp [w]
  have hw2 : w 2 = 1 / 4 := by simp [w]
  have hw3 : w 3 = 1 / 8 := by simp [w]
  have hx1 : x 1 = 9 := by simp [x]
  have hx (i : ℕ) (hi : i ≠ 1) : x i = 1 := by simp [x, hi]
  have hw : ∑ i ∈ ({1, 2, 3} : Finset ℕ), w i ≤ 1 := by
    rw [← ENNReal.toReal_le_toReal (by simp [hw1, hw2, hw3]) ENNReal.one_ne_top]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, or_self,
      not_false_eq_true, Finset.sum_insert, Nat.reduceEqDiff, Finset.sum_singleton, hw1, hw2, hw3]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  -- the certificate of `{1}`, and the neutral padding of the two other coordinates
  have h1 : weightedCertificate w x {1} = 5 := by
    rw [weightedCertificate_singleton, hw1, hx1,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_sub_of_le (by simp) (by finiteness)]
    norm_num
  have h5 (S : Finset ℕ) (h1S : {1} ⊆ S) (hS : S ⊆ {1, 2, 3}) : weightedCertificate w x S = 5 :=
    (weightedCertificate_eq_of_subset h1S ((Finset.sum_le_sum_of_subset hS).trans hw)
      fun i _ hi ↦ hx i (by simpa using hi)).trans h1
  have h15 : (1 : ℝ≥0∞) = 1 / 5 * 5 := by
    rw [one_div, ENNReal.inv_mul_cancel (by simp) (by simp)]
  refine ⟨fun S hS ↦ ?_, by simp [hx1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hS5 : weightedCertificate w x S = 5 := by
      rcases hS with rfl | rfl | rfl <;> exact h5 _ (by decide) (by decide)
    rw [hS5, ← h15]
    exact ⟨rfl, fdp_le_one _ _⟩
  · rw [Finset.sum_pair (by simp), hx1, hx 2 (by simp),
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
  · rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp), hx1, hx 2 (by simp),
      hx 3 (by simp)]
    norm_num
  · refine (fdp_le_one _ _).trans (h15.trans_le ?_)
    gcongr
    norm_num
  · exact (fdp_le_one _ _).trans h15.le
  · have hfdp : fdp ({1, 2, 3} : Finset ℕ) {1} = 1 := by simp [fdp_def]
    rw [hfdp, not_le, ← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    norm_num
  · rw [weightedCertificate_def, Finset.sum_pair (by simp), Finset.sum_pair (by simp),
      Function.update_self, Function.update_of_ne (by simp), hw1, hw2, hx1,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_sub_of_le ?_ (by simp)]
    · rw [ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
    · rw [← hw1, ← hw2, ← Finset.sum_pair (f := w) (by simp)]
      exact (Finset.sum_le_sum_of_subset (by decide)).trans hw

end DeHeide2026Dynamic
