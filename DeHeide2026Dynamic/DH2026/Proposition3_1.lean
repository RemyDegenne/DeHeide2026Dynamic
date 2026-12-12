/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Proposition 3.1: horizon invariance

For a future-extension coherent collection, the closure computed at any finite horizon `J`
containing the arrived hypotheses is the dynamic e-closure [dH26, Proposition 3.1]. The second
sentence of the proposition, that under projective consistency the constraints coincide, is the
defining equality of `ProbabilityTheory.IsProjective`.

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

/-- **Horizon invariance** [dH26, Proposition 3.1]. -/
theorem proposition_3_1 (hcoh : IsFutureCoherent E I) (α : ℝ≥0∞) {t : ℕ} {J : Finset ι}
    (hJ : I t ⊆ J) (ω : Ω) :
    horizonClosure fdp α E I J t ω = dynamicEClosure fdp α E I t ω :=
  hcoh.horizonClosure_eq_dynamicEClosure hJ ω

end DeHeide2026Dynamic
