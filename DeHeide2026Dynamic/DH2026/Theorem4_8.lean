/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs
public import DeHeide2026Dynamic.ForLMLExplore.EValues.Merging.ProjectiveFamily

/-!
# Theorem 4.8: cross-horizon rigidity of admissible process mergers

If every `F S`, `S` finite and nonempty, is an admissible pointwise e-process merger, and the
family is future-extension coherent under neutral padding at the finite points, then there are
unique global weights `w` with `∑' i, w i ≤ 1` such that `F S x = 1 + ∑ i ∈ S, w i (x i - 1)` at
the finite points, the weights being read from the singletons, `w i = F {i} 2 - 1 = 1 - F {i} 0`;
in particular the coherence holds with equality [dH26, Theorem 4.8]. The proof uses the coherence
only for the singletons `B` (`ProbabilityTheory.existsUnique_weight_of_le_padOne`).

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

variable {Ω ι : Type} {mΩ : MeasurableSpace Ω} [DecidableEq ι] {ℱ : Filtration ℕ mΩ}
  {H : ι → Set (Measure Ω)} {I : ℕ → Finset ι}

/-- **Cross-horizon rigidity of admissible process mergers** [dH26, Theorem 4.8]. -/
theorem theorem_4_8 {F : (S : Finset ι) → (S → ℝ≥0∞) → ℝ≥0∞}
    (hadm : ∀ S : Finset ι, S.Nonempty →
      IsAdmissible (𝓟 {x | ∀ k, x k ≠ ∞}) {G | IsProcessMerger G} (F S))
    (hcoh : ∀ B S : Finset ι, B.Nonempty → B ⊆ S → ∀ x : B → ℝ≥0,
      F B (fun i ↦ x i) ≤ F S (padOne fun i ↦ (x i : ℝ≥0∞))) :
    (∃! w : ι → ℝ≥0∞, ∑' i, w i ≤ 1 ∧
      (∀ S : Finset ι, S.Nonempty → ∀ x : S → ℝ≥0,
        F S (fun i ↦ x i) = (1 - ∑ i ∈ S, w i) + ∑ i : S, w i * x i) ∧
      ∀ i, w i = F {i} (fun _ ↦ 2) - 1 ∧ w i = 1 - F {i} (fun _ ↦ 0)) ∧
    ∀ B S : Finset ι, B.Nonempty → B ⊆ S → ∀ x : B → ℝ≥0,
      F S (padOne fun i ↦ (x i : ℝ≥0∞)) = F B (fun i ↦ x i) := by
  replace hadm (S : Finset ι) (hS : S.Nonempty) : IsAdmissibleEMerging (F S) :=
    isAdmissible_isProcessMerger_iff_isAdmissibleEMerging.1 (hadm S hS)
  obtain ⟨w, ⟨hw, hF⟩, hw_unique⟩ := existsUnique_weight_of_le_padOne hadm fun S i hi x ↦
    hcoh {i} S (Finset.singleton_nonempty i) (Finset.singleton_subset_iff.2 hi) fun _ ↦ x
  refine ⟨⟨w, ⟨hw, fun S hS x ↦ ?_, fun i ↦ ?_⟩, fun w' ⟨hw', hF', _⟩ ↦
    hw_unique w' ⟨hw', fun S hS x ↦ ?_⟩⟩, fun B S hB hBS x ↦
      padOne_eq_of_eq_weightedCertificate hw hF hB hBS x⟩
  · rw [hF S hS, weightedCertificate_def, Finset.sum_coe_sort S w]
  · have hwi : w i ≤ 1 := (le_tsum _ i).trans hw
    have hFi := hF {i} (Finset.singleton_nonempty i)
    exact ⟨(apply_two_sub_one_eq_weight hFi hwi).symm, (one_sub_apply_zero_eq_weight hFi hwi).symm⟩
  · rw [hF' S hS, weightedCertificate_def, Finset.sum_coe_sort S w']

end DeHeide2026Dynamic
