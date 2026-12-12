/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.EValues.Merging
public import LMLExplore.Order.Filter.CompleteClass

/-!
# Pointwise e-process mergers and neutral-padding projective families

A **pointwise e-process merger** is a measurable map `F : (κ → ℝ≥0∞) → ℝ≥0∞` that turns every
family of e-processes for a common null, in a common filtration, into the e-process
`t ↦ F (M · t)` [dH26, Definition 4.1]. It is quantified over all filtered spaces in `Type`.
Admissibility compares mergers at the finite points, as LMLExplore's `IsAdmissibleEMerging` does
for e-merging functions.

For hypotheses indexed by `ι`, a family of mergers `F S`, one for each finite set `S` of
hypotheses and acting on the coordinates of `S`, is **neutral-padding projective** when adjoining
coordinates equal to the neutral e-value `1` does not change it [dH26, Definition 4.4]:
`F S (padOne x) = F B x` for `B ⊆ S`, where `padOne x` extends `x : B → ℝ≥0∞` by `1`
[dH26, (4.3)]. The weighted certificate `1 + ∑ i ∈ S, w i (x i - 1)`, written
`(1 - ∑ i ∈ S, w i) + ∑ i ∈ S, w i * x i` (`ProbabilityTheory.weightedCertificate`), is the
projective family of global weights `w` [dH26, (4.6)].

## Main definitions

* `ProbabilityTheory.IsProcessMerger F`: `F` is a pointwise e-process merger.
* `ProbabilityTheory.padOne x`: the neutral padding of `x`.
* `ProbabilityTheory.IsProjectiveMergerFamily F`: a neutral-padding projective family of
  pointwise e-process mergers.
* `ProbabilityTheory.weightedCertificate w x S`: the weighted certificate.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- A **pointwise e-process merger** [dH26, Definition 4.1]: a measurable `F` such that, for every
filtered space, every null of probability measures and every family `M` of e-processes for it in
the same filtration, `t ↦ F (M · t)` is an e-process. -/
def IsProcessMerger {κ : Type} (F : (κ → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  Measurable F ∧ ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℕ mΩ) (H : Set (Measure Ω)),
    (∀ P ∈ H, IsProbabilityMeasure P) → ∀ M : κ → ℕ → Ω → ℝ≥0∞,
      (∀ k, IsEProcess (M k) ℱ H) → IsEProcess (fun t ω ↦ F fun k ↦ M k t ω) ℱ H

/-- The neutral padding [dH26, (4.3)]: `x : B → ℝ≥0∞` extended by the neutral e-value `1` to the
coordinates of `S` outside `B`. -/
def padOne {ι : Type*} [DecidableEq ι] {B S : Finset ι} (x : B → ℝ≥0∞) : S → ℝ≥0∞ :=
  fun j ↦ if h : (j : ι) ∈ B then x ⟨j, h⟩ else 1

/-- A **neutral-padding projective family of pointwise e-process mergers** [dH26, Definition 4.4]:
`F ∅ = 1`, every `F S` with `S` nonempty is a pointwise e-process merger, and padding by `1` does
not change the value, `F S (padOne x) = F B x` for `B ⊆ S`. -/
structure IsProjectiveMergerFamily {ι : Type} [DecidableEq ι]
    (F : (S : Finset ι) → (S → ℝ≥0∞) → ℝ≥0∞) : Prop where
  /-- The merger of no coordinate is `1`. -/
  empty (x : (∅ : Finset ι) → ℝ≥0∞) : F ∅ x = 1
  /-- Every merger of a nonempty set of coordinates is a pointwise e-process merger. -/
  isProcessMerger (S : Finset ι) (hS : S.Nonempty) : IsProcessMerger (F S)
  /-- Padding by `1` does not change the value. -/
  padOne_eq (B S : Finset ι) (hBS : B ⊆ S) (x : B → ℝ≥0∞) : F S (padOne x) = F B x

/-- The weighted certificate `1 + ∑ i ∈ S, w i (x i - 1)` of global weights `w`, written
`(1 - ∑ i ∈ S, w i) + ∑ i ∈ S, w i * x i` [dH26, (4.6)]. -/
noncomputable def weightedCertificate {ι : Type*} (w : ι → ℝ≥0∞) (x : ι → ℝ≥0∞) (S : Finset ι) :
    ℝ≥0∞ :=
  (1 - ∑ i ∈ S, w i) + ∑ i ∈ S, w i * x i

end ProbabilityTheory
