/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.DynamicEClosure

/-!
# Projective collections, horizon closures and canonical hulls

Complements to the dynamic e-closure of `LMLExplore.EValues.MultipleTesting.DynamicEClosure`
[dH26]. Hypotheses are indexed by `ι`, `I t` is the finite set of hypotheses arrived at time `t`,
`E S` is the intersection process of the set `S`, with `E ∅` a bookkeeping process, and
`C t ω` is the candidate family of rejection sets at time `t`.

* A collection is **projectively consistent** (`ProbabilityTheory.IsProjective`) when its
  bookkeeping process is adapted and the evidence of a set only depends on its arrived hypotheses,
  `E S t = E (S ∩ I t) t` [dH26, Definition 2.6]: the equality version of future-extension
  coherence.
* The **horizon closure** (`ProbabilityTheory.horizonClosure`) at a finite horizon `J ⊇ I t` takes
  the closure constraints of all the sets `S ⊆ J` that meet `I t` [dH26, (3.2)]; for a coherent
  collection it is the dynamic e-closure [dH26, Proposition 3.1].
* The **canonical hulls** (`ProbabilityTheory.canonicalHull`,
  `ProbabilityTheory.runningCanonicalHull`) of a candidate family process add the rejection sets
  whose loss, under every configuration of true nulls, is at most the current, respectively
  running, largest loss of the candidates [dH26, (7.4)–(7.5)].

## Main definitions

* `ProbabilityTheory.IsProjective E I ℱ`: projective consistency.
* `ProbabilityTheory.horizonClosure f α E I J`: the closure at the horizon `J`.
* `ProbabilityTheory.canonicalHull f C I`, `ProbabilityTheory.runningCanonicalHull f C I`: the
  current and running hulls.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [DecidableEq ι]

/-- A dynamic intersection collection is **projectively consistent** when its bookkeeping process
`E ∅` is adapted and the evidence of every set only depends on its arrived hypotheses:
`E S t = E (S ∩ I t) t` [dH26, Definition 2.6]. -/
structure IsProjective (E : Finset ι → ℕ → Ω → ℝ≥0∞) (I : ℕ → Finset ι) (ℱ : Filtration ℕ mΩ) :
    Prop where
  /-- The bookkeeping process of the empty set is adapted. -/
  adapted_empty : Adapted ℱ (E ∅)
  /-- The evidence of a set is that of its arrived hypotheses. -/
  eq_inter (S : Finset ι) (t : ℕ) : E S t = E (S ∩ I t) t

/-- The closure at a finite horizon `J`: the sets `R` of arrived hypotheses with
`f (S ∩ I t) R ≤ α * E S t ω` for every `S ⊆ J` meeting the arrived hypotheses [dH26, (3.2)]. -/
def horizonClosure (f : Finset ι → Finset ι → ℝ≥0∞) (α : ℝ≥0∞) (E : Finset ι → ℕ → Ω → ℝ≥0∞)
    (I : ℕ → Finset ι) (J : Finset ι) (t : ℕ) (ω : Ω) : Set (Finset ι) :=
  {R | R ⊆ I t ∧ ∀ S ⊆ J, (S ∩ I t).Nonempty → f (S ∩ I t) R ≤ α * E S t ω}

/-- The **current canonical hull** of a candidate family process: the sets `R` of arrived
hypotheses whose loss `f S R` is at most the current largest loss of the candidates, for every set
`S` of arrived hypotheses [dH26, (7.4)]. -/
def canonicalHull (f : Finset ι → Finset ι → ℝ≥0∞) (C : ℕ → Ω → Set (Finset ι))
    (I : ℕ → Finset ι) (t : ℕ) (ω : Ω) : Set (Finset ι) :=
  {R | R ⊆ I t ∧ ∀ S ⊆ I t, f S R ≤ ⨆ R' ∈ C t ω, f S R'}

/-- The **running canonical hull** of a candidate family process: the sets `R` of arrived
hypotheses whose loss `f S R` is at most the largest loss of the candidates up to time `t`, for
every set `S` of arrived hypotheses [dH26, (7.5)]. -/
def runningCanonicalHull (f : Finset ι → Finset ι → ℝ≥0∞) (C : ℕ → Ω → Set (Finset ι))
    (I : ℕ → Finset ι) (t : ℕ) (ω : Ω) : Set (Finset ι) :=
  {R | R ⊆ I t ∧ ∀ S ⊆ I t, f S R ≤ ⨆ (u) (_ : u ≤ t), ⨆ R' ∈ C u ω, f (S ∩ I u) R'}

end ProbabilityTheory
