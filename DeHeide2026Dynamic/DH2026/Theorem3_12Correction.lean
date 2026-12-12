/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Theorem 3.12: setwise persistence needs a local loss

The setwise persistence claim of `DeHeide2026Dynamic.theorem_3_12` assumes the locality condition
`f S R = f (S ∩ R) R`, (3.12) in [dH26]. Without it the claim is false: for the loss equal to `1`
when there is a true null and `0` otherwise, the empty rejection set is certified as long as no
hypothesis has arrived, and is no longer certified once a hypothesis arrives without evidence
(`exists_not_monotone_dynamicEClosure`). The statement frozen at the end of phase 1 missed the
condition, see `notes/statement-corrections.md`.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DeHeide2026Dynamic

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [DecidableEq ι]

/-- **Setwise persistence fails without locality.** For all nulls and every filtration, there are a
loss bounded by `1`, nondecreasing in the true nulls and zero without true null, and a coherent and
time-monotone dynamic intersection e-process collection, whose dynamic e-closure is not setwise
persistent, at any level. -/
lemma exists_not_monotone_dynamicEClosure [Nonempty Ω] [Nonempty ι] (H : ι → Set (Measure Ω))
    (ℱ : Filtration ℕ mΩ) :
    ∃ (f : Finset ι → Finset ι → ℝ≥0∞) (I : ℕ → Finset ι) (E : Finset ι → ℕ → Ω → ℝ≥0∞),
      (∀ R, f ∅ R = 0) ∧ (∀ S T R, S ⊆ T → f S R ≤ f T R) ∧ (∀ S R, f S R ≤ 1) ∧ Monotone I ∧
        IsDynamicECollection E H ℱ ∧ IsFutureCoherent E I ∧
        (∀ S : Finset ι, S.Nonempty → Monotone (E S)) ∧
          ∀ α, ¬ Monotone (dynamicEClosure f α E I) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  refine ⟨fun S _ ↦ if S = ∅ then 0 else 1, fun t ↦ if t = 0 then ∅ else {i}, 0, by simp,
    fun S T _ hST ↦ ?_, fun S _ ↦ ?_, fun s t hst ↦ ?_, ⟨fun _ _ ↦ ?_⟩, ⟨fun _ _ _ ↦ le_rfl⟩,
    fun _ _ ↦ monotone_const, fun α h ↦ ?_⟩
  · rcases eq_or_ne T ∅ with rfl | hT
    · simp [Finset.subset_empty.1 hST]
    · simp only [hT, ↓reduceIte]
      split_ifs <;> simp
  · dsimp only
    split_ifs <;> simp
  · rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simp [hs, show t ≠ 0 by omega]
  · exact .of_lintegral_le_one (fun _ ↦ measurable_const) fun _ _ _ _ _ _ ↦ by simp [stoppedValue]
  -- The empty rejection set is certified at time `0`, when there is no constraint, and not at
  -- time `1`, when the hypothesis `i` has arrived without evidence.
  · have h0 : ∅ ∈ dynamicEClosure (fun S _ ↦ if S = ∅ then 0 else 1) α
        (0 : Finset ι → ℕ → Ω → ℝ≥0∞) (fun t ↦ if t = 0 then ∅ else {i}) 0 ω := by
      refine mem_dynamicEClosure.2 ⟨by simp, fun S hS hS₀ ↦ absurd ?_ hS₀.ne_empty⟩
      simpa using hS
    have h1 := (mem_dynamicEClosure.1 (h zero_le_one ω h0)).2 {i} (by simp) (by simp)
    simp at h1

end DeHeide2026Dynamic
