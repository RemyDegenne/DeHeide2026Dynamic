/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.ForLMLExplore.EValues.MultipleTesting.ProjectiveCollection
public import DeHeide2026Dynamic.ForLMLExplore.EValues.Merging.ProcessMerger
public import LMLExplore.EValues.EProcess.Adjuster
public import LMLExplore.EValues.EProcess.SequentialTest
public import LMLExplore.EValues.MultipleTesting.ClosedEBH
public import LMLExplore.EValues.MultipleTesting.EBH
public import LMLExplore.Probability.Martingale.TestSupermartingale
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasCondDistrib

/-!
# The paper-specific objects

* `sharedControlProcess a λ X C` is the coordinate e-process of a treatment arm activated at time
  `a` and compared with a shared control [dH26, (5.2)]: the product over `a ≤ u ≤ t` of
  `exp (λ Z_u - λ² / 2)` with `Z_u = (X_u - C_u) / √2`, and `1` before activation.
* `closedBYCalibrator k α p` is the p-to-e calibrator
  `q_{k,α}(p) = k 𝟙{h_k p ≤ α} / (α max(⌈k h_k p / α⌉, 1))` of closed BY, with `h_k` the `k`-th
  harmonic number [dH26, Appendix B.4].

Numerals larger than `1` in definitions are written as casts of natural numbers, so that the
comparator challenges reproduce the definitions exactly.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- The shared-control coordinate process [dH26, (5.2)]: the product over the times `u` with
`a ≤ u ≤ t` of `exp (λ Z_u - λ² / 2)`, with `Z_u = (X_u - C_u) / √2`; it is `1` before `a`. -/
noncomputable def sharedControlProcess {Ω : Type*} (a : ℕ) (l : ℝ) (X C : ℕ → Ω → ℝ) (t : ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  ∏ u ∈ Finset.Icc a t, ENNReal.ofReal (Real.exp
    (l * ((X u ω - C u ω) / Real.sqrt ((2 : ℕ) : ℝ)) - l ^ 2 / ((2 : ℕ) : ℝ)))

open Classical in
/-- The closed-BY p-to-e calibrator `q_{k,α}(p) = k 𝟙{h_k p ≤ α} / (α max(⌈k h_k p / α⌉, 1))`
[dH26, Appendix B.4], with `h_k` the `k`-th harmonic number. -/
noncomputable def closedBYCalibrator (k : ℕ) (α : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  if (harmonic k : ℝ) * p.toReal ≤ α ∧ p ≠ ∞ then
    ENNReal.ofReal (k / (α * max (⌈k * (harmonic k : ℝ) * p.toReal / α⌉₊ : ℝ) 1))
  else 0

end DeHeide2026Dynamic
