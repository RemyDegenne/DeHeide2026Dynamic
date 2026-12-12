/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.CoinReveal
public import DeHeide2026Dynamic.DH2026.Defs

/-!
# Proposition 3.2: coherence is needed for the forward theorem

There are two true null hypotheses, deterministic active sets and a dynamic intersection
collection of nonnegative test martingales whose dynamic e-closure at level `1/2` has stopped FDR
equal to `1` at some finite stopping time [dH26, Proposition 3.2]: fixed-intersection validity
alone does not give the forward theorem. The nulls are the single law of the example, so the
guarantees, which LMLExplore states for every probability measure, see only it.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- The arrived hypotheses of the counterexample: none at time `0`, the first one at time
`1`, both from time `2`. -/
private def switchArrivals (t : ℕ) : Finset (Fin 2) :=
  if t = 0 then ∅ else if t = 1 then {0} else Finset.univ

/-- The intersection evidence of the counterexample: from time `1`, the evidence of the first
hypothesis alone doubles on `true` and vanishes on `false`, and that of every other set does the
opposite. At time `1` on `true`, the first hypothesis has evidence `2` alone and `0` with the
second one, which violates coherence. -/
private def switchEvidence (S : Finset (Fin 2)) (t : ℕ) (ω : Bool) : ℝ≥0∞ :=
  if t = 0 then 1 else if S = {0} then (if ω then 2 else 0) else if ω then 0 else 2

/-- Each intersection process of the counterexample is a test martingale under the fair coin. -/
private lemma isTestMartingale_switchEvidence (S : Finset (Fin 2)) :
    IsTestMartingale (switchEvidence S) coinReveal {fairCoin} := by
  have h0 : switchEvidence S 0 = fun _ ↦ 1 := by ext; simp [switchEvidence]
  have h1 (t : ℕ) : switchEvidence S (t + 1) = switchEvidence S 1 := by ext; simp [switchEvidence]
  have hint : ∫⁻ ω, switchEvidence S 1 ω ∂fairCoin = 1 := by
    rw [lintegral_fairCoin]
    by_cases hS : S = {0} <;> simp [switchEvidence, hS, ENNReal.inv_mul_cancel]
  refine ⟨fun t ↦ ?_, fun P hP ↦ ?_, fun P hP t s hs ↦ ?_⟩
  · rcases eq_or_ne t 0 with rfl | ht
    · rw [h0]
      exact measurable_const
    · exact measurable_coinReveal ht _
  · simp only [h0, mem_singleton_iff.1 hP, lintegral_const, measure_univ, mul_one, le_refl]
  · rw [mem_singleton_iff.1 hP]
    rcases t with _ | t
    · -- The events of time `0` are trivial.
      rw [coinReveal_zero, MeasurableSpace.measurableSet_bot_iff] at hs
      rcases hs with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, hint, h0, lintegral_const, measure_univ, mul_one]
    · rw [h1 (t + 1), h1 t]

/-- **Coherence is needed for the forward theorem** [dH26, Proposition 3.2]. -/
theorem proposition_3_2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (H : Fin 2 → Set (Measure Ω)) (I : ℕ → Finset (Fin 2))
      (E : Finset (Fin 2) → ℕ → Ω → ℝ≥0∞),
      Monotone I ∧ (∀ i, P ∈ H i) ∧
        (∀ S : Finset (Fin 2), S.Nonempty →
          IsTestMartingale (E S) ℱ {Q | IsProbabilityMeasure Q ∧ ∀ i ∈ S, Q ∈ H i}) ∧
        ∃ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ ∧ (∀ ω, τ ω ≠ ⊤) ∧
          ∫⁻ ω, stoppedValue (fun t ω ↦ ⨆ R ∈ dynamicEClosure fdp (1 / 2) E I t ω,
            fdp (activeTrueNulls H I P t) R) τ ω ∂P = 1 := by
  set H : Fin 2 → Set (Measure Bool) := fun _ ↦ {fairCoin}
  have hN (t : ℕ) : activeTrueNulls H switchArrivals fairCoin t = switchArrivals t := by
    ext i
    simp [H]
  refine ⟨Bool, ⊤, coinReveal, fairCoin, inferInstance, H, switchArrivals, switchEvidence, ?_,
    fun _ ↦ rfl, fun S hS ↦ ?_, fun ω ↦ if ω then 1 else 2, ?_, ?_, ?_⟩
  · refine monotone_nat_of_le_succ fun t ↦ ?_
    rcases t with _ | _ | t <;> simp [switchArrivals]
  · have h := isTestMartingale_switchEvidence S
    obtain ⟨i, hi⟩ := hS
    exact ⟨h.adapted, fun Q hQ ↦ h.lintegral_zero_le Q (hQ.2 i hi),
      fun Q hQ ↦ h.setLIntegral_succ_eq Q (hQ.2 i hi)⟩
  · exact isStoppingTime_coinReveal fun ω ↦ by cases ω <;> simp
  · intro ω
    cases ω <;> simp
  -- At both outcomes the closure at the stopping time contains a nonempty set of true nulls.
  suffices h : ∀ ω : Bool, ∃ R ∈ dynamicEClosure fdp (1 / 2) switchEvidence switchArrivals
      (if ω then 1 else 2) ω, R.Nonempty by
    refine (lintegral_congr fun ω ↦ ?_).trans (lintegral_one.trans measure_univ)
    have hτ : (if ω then 1 else 2 : WithTop ℕ).untopA = if ω then 1 else 2 := by
      cases ω <;> exact WithTop.untopD_coe _ _
    obtain ⟨R, hR, hR₀⟩ := h ω
    simp only [stoppedValue, hτ, hN]
    exact le_antisymm (iSup₂_le fun _ _ ↦ fdp_le_one _ _)
      (le_iSup₂_of_le R hR (fdp_eq_one hR₀ (mem_dynamicEClosure.1 hR).1).ge)
  have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  intro ω
  cases ω
  · -- At time `2` on `false`, the second hypothesis is rejected.
    refine ⟨{1}, mem_dynamicEClosure.2 ⟨by simp [switchArrivals], fun S _ _ ↦ ?_⟩, by simp⟩
    by_cases hS : S = {0}
    · simp [hS, fdp_def]
    · simpa [switchEvidence, hS, h2] using fdp_le_one S {1}
  · -- At time `1` on `true`, the first hypothesis is rejected.
    refine ⟨{0}, mem_dynamicEClosure.2 ⟨by simp [switchArrivals], fun S hS hS₀ ↦ ?_⟩, by simp⟩
    have hS : S = {0} := (Finset.subset_singleton_iff.1 hS).resolve_left hS₀.ne_empty
    simpa [switchEvidence, hS, h2] using fdp_le_one S {0}

end DeHeide2026Dynamic
