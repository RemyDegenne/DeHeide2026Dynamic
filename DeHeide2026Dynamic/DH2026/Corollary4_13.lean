/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs
public import DeHeide2026Dynamic.ForLMLExplore.EValues.Merging.ProjectiveFamily

/-!
# Corollary 4.13: symmetry is impossible on an open-ended horizon

Under the assumptions of Theorem 4.8, if every `F S` is symmetric in its coordinates, then
`F S = 1` at the finite points when the hypotheses are infinitely many, and all the weights are
one constant `c` with `c · M ≤ 1` when there are `M` of them [dH26, Corollary 4.13]. The paper
asks for a countably infinite universe; infinitely many hypotheses suffice.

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

/-- **Symmetry is impossible on an open-ended horizon** [dH26, Corollary 4.13]. -/
theorem corollary_4_13 {F : (S : Finset ι) → (S → ℝ≥0∞) → ℝ≥0∞}
    (hadm : ∀ S : Finset ι, S.Nonempty →
      IsAdmissible (𝓟 {x | ∀ k, x k ≠ ∞}) {G | IsProcessMerger G} (F S))
    (hcoh : ∀ B S : Finset ι, B.Nonempty → B ⊆ S → ∀ x : B → ℝ≥0,
      F B (fun i ↦ x i) ≤ F S (padOne fun i ↦ (x i : ℝ≥0∞)))
    (hsymm : ∀ (S : Finset ι) (σ : Equiv.Perm S) (x : S → ℝ≥0∞), F S (x ∘ σ) = F S x) :
    (Infinite ι → ∀ S : Finset ι, S.Nonempty → ∀ x : S → ℝ≥0, F S (fun i ↦ x i) = 1) ∧
      ∀ [Fintype ι], ∃ c : ℝ≥0∞, c * Fintype.card ι ≤ 1 ∧ ∀ S : Finset ι, S.Nonempty →
        ∀ x : S → ℝ≥0, F S (fun i ↦ x i) = (1 - S.card * c) + c * ∑ i : S, (x i : ℝ≥0∞) := by
  replace hadm (S : Finset ι) (hS : S.Nonempty) : IsAdmissibleEMerging (F S) :=
    isAdmissible_isProcessMerger_iff_isAdmissibleEMerging.1 (hadm S hS)
  replace hcoh (S : Finset ι) (i : ι) (hi : i ∈ S) (x : ℝ≥0) :=
    hcoh {i} S (Finset.singleton_nonempty i) (Finset.singleton_subset_iff.2 hi) fun _ ↦ x
  replace hsymm (S : Finset ι) (σ : Equiv.Perm S) (x : S → ℝ≥0) :
      F S (fun i ↦ x (σ i)) = F S fun i ↦ x i := hsymm S σ fun i ↦ x i
  refine ⟨fun _ S hS x ↦ eq_one_of_symmetric_of_infinite hadm hcoh hsymm hS x, fun {_} ↦ ?_⟩
  obtain ⟨c, hc, hF⟩ := exists_const_weight_of_symmetric hadm hcoh hsymm
  refine ⟨c, by simpa [mul_comm] using hc, fun S hS x ↦ ?_⟩
  simp [hF S hS, weightedCertificate_def, Finset.mul_sum]

end DeHeide2026Dynamic
