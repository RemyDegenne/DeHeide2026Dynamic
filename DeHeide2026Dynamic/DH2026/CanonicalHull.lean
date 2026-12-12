/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs
public import DeHeide2026Dynamic.ForLMLExplore.EValues.MultipleTesting.CanonicalHull

/-!
# §7.4: the canonical hulls are closure operators

On candidate family processes of sets of arrived hypotheses, ordered pointwise by inclusion, the
current and running canonical hulls are extensive, monotone and idempotent [dH26, §7.4], with the
proof of [dH26, Appendix B.3].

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

/-- **The canonical hulls are closure operators** [dH26, §7.4]. -/
theorem canonical_hull (hI : Monotone I) :
    (∀ C : ℕ → Ω → Set (Finset ι), (∀ t ω, ∀ R ∈ C t ω, R ⊆ I t) →
      C ≤ canonicalHull fdp C I ∧ C ≤ runningCanonicalHull fdp C I) ∧
    Monotone (fun C : ℕ → Ω → Set (Finset ι) ↦ canonicalHull fdp C I) ∧
    Monotone (fun C : ℕ → Ω → Set (Finset ι) ↦ runningCanonicalHull fdp C I) ∧
    (∀ C : ℕ → Ω → Set (Finset ι),
      canonicalHull fdp (canonicalHull fdp C I) I = canonicalHull fdp C I) ∧
    ∀ C : ℕ → Ω → Set (Finset ι),
      runningCanonicalHull fdp (runningCanonicalHull fdp C I) I = runningCanonicalHull fdp C I :=
  ⟨fun _ hCI ↦ ⟨le_canonicalHull hCI, le_runningCanonicalHull hCI⟩, monotone_canonicalHull,
    monotone_runningCanonicalHull, fun _ ↦ canonicalHull_canonicalHull,
    fun _ ↦ runningCanonicalHull_runningCanonicalHull hI⟩

end DeHeide2026Dynamic
