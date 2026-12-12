/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.CoinReveal
public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Example 3.5: stopped FDR without SupFDR

There is a candidate family process, for two hypotheses active from time `0`, the first true and
the second false, that controls simultaneous stopped FDR at level `1/2` and whose expected
supremum FDP is `3/4` [dH26, Example 3.5]: stopped FDR does not imply SupFDR.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- The candidate families of the example: the two hypotheses together at time `0`, and from time
`1` the true one alone or the false one alone, according to the coin. -/
private def coinFamily (t : ℕ) (ω : Bool) : Set (Finset (Fin 2)) :=
  {if t = 0 then Finset.univ else if ω then {0} else {1}}

/-- The largest false discovery proportion of `coinFamily` when the first hypothesis only is
true. -/
private lemma biSup_coinFamily (t : ℕ) (ω : Bool) : ⨆ R ∈ coinFamily t ω, fdp {0} R =
    if t = 0 then 2⁻¹ else if ω then 1 else 0 := by
  rw [coinFamily, iSup_singleton, fdp_def]
  split_ifs <;> simp

/-- **Stopped FDR without SupFDR** [dH26, Example 3.5]. -/
theorem example_3_5 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (H : Fin 2 → Set (Measure Ω))
      (C : ℕ → Ω → Set (Finset (Fin 2))),
      P ∈ H 0 ∧ P ∉ H 1 ∧ ControlsStoppedLoss fdp (1 / 2) C H (fun _ ↦ Finset.univ) ℱ ∧
        ∫⁻ ω, ⨆ t, ⨆ R ∈ C t ω, fdp (activeTrueNulls H (fun _ ↦ Finset.univ) P t) R ∂P =
          3 / 4 := by
  set H : Fin 2 → Set (Measure Bool) := fun i ↦ if i = 0 then {fairCoin} else ∅
  -- Under the fair coin the first hypothesis is the only true one, and there is none otherwise.
  have hN (t : ℕ) : activeTrueNulls H (fun _ ↦ Finset.univ) fairCoin t = {0} := by
    ext i
    fin_cases i <;> simp [H]
  have hN' {Q : Measure Bool} (hQ : Q ≠ fairCoin) (t : ℕ) :
      activeTrueNulls H (fun _ ↦ Finset.univ) Q t = ∅ := by
    ext i
    fin_cases i <;> simp [H, hQ]
  refine ⟨Bool, ⊤, coinReveal, fairCoin, inferInstance, H, coinFamily, by simp [H], by simp [H],
    ⟨fun Q _ τ hτ hτ_top ↦ ?_⟩, ?_⟩
  · rcases eq_or_ne Q fairCoin with rfl | hQ
    swap
    · simp [stoppedValue, hN' hQ, fdp_empty_left]
    simp only [stoppedValue, hN, biSup_coinFamily, lintegral_fairCoin]
    -- The rule stops at time `0` at both outcomes, or reads the family after the coin at both.
    rcases eq_zero_or_forall_ne_zero hτ with h | h
    · have h0 : (0 : WithTop ℕ).untopA = 0 := by simp
      simp [h, h0, ← add_mul, ENNReal.inv_two_add_inv_two]
    · have h1 (ω : Bool) : (τ ω).untopA ≠ 0 := fun h0 ↦ h ω <| by
        rw [← WithTop.natCast_untopA (ae_fairCoin_iff.1 hτ_top ω), h0]
        simp
      simp [h1]
  · have hsup (ω : Bool) : ⨆ t, ⨆ R ∈ coinFamily t ω, fdp {0} R = if ω then 1 else 2⁻¹ := by
      simp only [biSup_coinFamily]
      cases ω
      · refine le_antisymm (iSup_le fun t ↦ ?_) (le_iSup_of_le 0 (by simp))
        rcases eq_or_ne t 0 with rfl | ht <;> simp [*]
      · refine le_antisymm (iSup_le fun t ↦ ?_) (le_iSup_of_le 1 (by simp))
        rcases eq_or_ne t 0 with rfl | ht <;> simp [*]
    simp only [hN, hsup, lintegral_fairCoin, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num

end DeHeide2026Dynamic
