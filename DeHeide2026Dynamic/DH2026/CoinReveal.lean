/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.MultipleTesting.DynamicEClosure

/-!
# A fair coin revealed at time one

The two counterexamples of Section 3 of the paper, Proposition 3.2 and Example 3.5 of [dH26], live
on a space with two outcomes of probability `1 / 2`, with a trivial `σ`-algebra at time `0` and
every event observable from time `1`. This file defines this space: the law
`DeHeide2026Dynamic.fairCoin` on `Bool` and the filtration `DeHeide2026Dynamic.coinReveal`.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DeHeide2026Dynamic

/-- The law of a fair coin. -/
noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- The expectation of a function of a fair coin. -/
lemma lintegral_fairCoin (f : Bool → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂fairCoin = 2⁻¹ * f true + 2⁻¹ * f false := by
  simp [fairCoin]

instance : IsProbabilityMeasure fairCoin :=
  ⟨by simpa [ENNReal.inv_two_add_inv_two] using lintegral_fairCoin 1⟩

/-- Every outcome of a fair coin has positive probability. -/
lemma ae_fairCoin_iff {p : Bool → Prop} : (∀ᵐ ω ∂fairCoin, p ω) ↔ ∀ ω, p ω := by
  simp [fairCoin, ae_iff, Measure.dirac_apply', and_comm]

/-- The filtration in which the coin is unknown at time `0` and revealed at time `1`. -/
def coinReveal : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq t := if t = 0 then ⊥ else ⊤
  mono' s t hst := by
    dsimp only
    split_ifs with hs ht
    exacts [le_rfl, bot_le, absurd (Nat.le_zero.1 (‹t = 0› ▸ hst)) hs, le_rfl]
  le' _ := le_top

@[simp]
lemma coinReveal_zero : coinReveal 0 = ⊥ := rfl

lemma coinReveal_of_ne_zero {t : ℕ} (ht : t ≠ 0) : coinReveal t = ⊤ := ite_eq_right ht

/-- Every function of the coin is measurable from time `1`. -/
lemma measurable_coinReveal {β : Type*} {mβ : MeasurableSpace β} {t : ℕ} (ht : t ≠ 0)
    (f : Bool → β) : Measurable[coinReveal t] f := by
  rw [coinReveal_of_ne_zero ht]
  exact measurable_from_top

/-- A random time that is never `0` is a stopping time. -/
lemma isStoppingTime_coinReveal {τ : Bool → WithTop ℕ} (hτ : ∀ ω, τ ω ≠ 0) :
    IsStoppingTime coinReveal τ := by
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · simp [hτ]
  · rw [coinReveal_of_ne_zero ht]
    trivial

/-- A stopping time is `0` at both outcomes or at none. -/
lemma eq_zero_or_forall_ne_zero {τ : Bool → WithTop ℕ} (hτ : IsStoppingTime coinReveal τ) :
    (∀ ω, τ ω = 0) ∨ ∀ ω, τ ω ≠ 0 := by
  have h := hτ 0
  rw [coinReveal_zero, MeasurableSpace.measurableSet_bot_iff] at h
  refine h.symm.imp (fun h ω ↦ ?_) fun h ω h0 ↦ ?_
  · simpa using h.ge (Set.mem_univ ω)
  · simpa using h.le (show ω ∈ {ω | τ ω ≤ (0 : ℕ)} by simp [h0])

/-- The false discovery proportion of a nonempty set of true nulls is `1`. -/
lemma fdp_eq_one {ι : Type*} [DecidableEq ι] {N R : Finset ι} (hR : R.Nonempty) (hRN : R ⊆ N) :
    fdp N R = 1 := by
  have h : (1 : ℝ≥0∞) ≤ R.card := by exact_mod_cast hR.card_pos
  rw [fdp_def, Finset.inter_eq_left.2 hRN, max_eq_left h,
    ENNReal.div_self (by positivity) (ENNReal.natCast_ne_top _)]

end DeHeide2026Dynamic
