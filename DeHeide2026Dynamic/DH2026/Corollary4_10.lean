/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs
public import DeHeide2026Dynamic.ForLMLExplore.EValues.Merging.ProjectiveFamily

/-!
# Corollary 4.10: the globally weighted projective collection

For coordinate e-processes equal to `1` before their hypothesis arrives and global weights with
`∑' i, w i ≤ 1`, the weighted certificates `1 + ∑ i ∈ S, w i (M i t - 1)` form a projectively
consistent dynamic intersection e-process collection, under arbitrary dependence between the
coordinates [dH26, Corollary 4.10].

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

/-- **The globally weighted projective collection** [dH26, Corollary 4.10]. -/
theorem corollary_4_10 {M : ι → ℕ → Ω → ℝ≥0∞}
    (hM : ∀ i, IsEProcess (M i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i})
    (hdormant : ∀ i t, i ∉ I t → ∀ ω, M i t ω = 1) {w : ι → ℝ≥0∞} (hw : ∑' i, w i ≤ 1) :
    IsDynamicECollection (fun S t ω ↦ weightedCertificate w (fun i ↦ M i t ω) S) H ℱ ∧
      IsProjective (fun S t ω ↦ weightedCertificate w (fun i ↦ M i t ω) S) I ℱ := by
  exact ⟨isDynamicECollection_weightedCertificate hM hw,
    isProjective_weightedCertificate hdormant hw⟩

end DeHeide2026Dynamic
