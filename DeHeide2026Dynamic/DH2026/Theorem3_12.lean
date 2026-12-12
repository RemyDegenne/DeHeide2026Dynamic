/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Theorem 3.12: bounded monotone local losses

For a loss `f S R` that is nondecreasing in the configuration `S` of true nulls and zero when there
is no true null, the forward principles for stopped and supremum losses and their necessary and
sufficient forms hold with `f` in place of the FDP [dH26, Theorem 3.12]. The paper asks for
bounded (`f ≤ 1`) and local (`f S R = f (S ∩ R) R`) losses, but not that `f ∅ R = 0`; without it the
theorem is false, see `notes/paper-errata.md`, E1. The minimality and canonical-hull parts of the
theorem are `theorem_7_3` and `canonical_hull`, stated for the FDP.

The statement below omits locality, and its claim of setwise persistence is false without it: see
`notes/statement-corrections.md`. The counterexample and the proof of the statement with locality
are in `DeHeide2026Dynamic.DH2026.Theorem3_12Correction`.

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

/-- **Dynamic closure for bounded monotone local losses** [dH26, Theorem 3.12], forward and
characterization parts, for losses that vanish when there is no true null. -/
theorem theorem_3_12 {f : Finset ι → Finset ι → ℝ≥0∞} (hf₀ : ∀ R, f ∅ R = 0)
    (hfm : ∀ S T R, S ⊆ T → f S R ≤ f T R) (hI : Monotone I) :
    (∀ E : Finset ι → ℕ → Ω → ℝ≥0∞, IsDynamicECollection E H ℱ → IsFutureCoherent E I →
      ControlsStoppedLoss f α (dynamicEClosure f α E I) H I ℱ) ∧
    (∀ E : Finset ι → ℕ → Ω → ℝ≥0∞, IsDynamicECollection E H ℱ → IsFutureCoherent E I →
      (∀ S : Finset ι, S.Nonempty → Monotone (E S)) →
        ControlsSupLoss f α (dynamicEClosure f α E I) H I ∧
          Monotone (dynamicEClosure f α E I)) ∧
    (α ≠ 0 → α ≠ ∞ → ∀ C : ℕ → Ω → Set (Finset ι), Adapted ℱ C →
      (∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) →
      (ControlsStoppedLoss f α C H I ℱ ↔ ∃ E : Finset ι → ℕ → Ω → ℝ≥0∞,
        IsDynamicECollection E H ℱ ∧ IsFutureCoherent E I ∧
          ∀ t ω, C t ω ⊆ dynamicEClosure f α E I t ω) ∧
      (ControlsSupLoss f α C H I ↔ ∃ E : Finset ι → ℕ → Ω → ℝ≥0∞,
        IsDynamicECollection E H ℱ ∧ IsFutureCoherent E I ∧
          (∀ S : Finset ι, S.Nonempty → Monotone (E S)) ∧
            ∀ t ω, C t ω ⊆ dynamicEClosure f α E I t ω)) := by
  sorry

end DeHeide2026Dynamic
