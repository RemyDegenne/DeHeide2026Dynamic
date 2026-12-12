/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs
public import DeHeide2026Dynamic.ForLMLExplore.EValues.EProcess.Monotone

/-!
# Proposition B.3: adjusted running maxima are not exhaustive

On every filtered probability space, the deterministic process `V 0 = 0`, `V t = 1/2` for
`t ≥ 1` is a nonconstant nondecreasing e-process that is not the adjusted running maximum
`A (max 1 (sup_{u ≤ t} E u))` of an e-process `E` with `E 0 = 1`, for any adjuster `A`
[dH26, Proposition B.3]. The paper states the existence of such a process; the statement gives it
on every filtered probability space. The proof uses no property of `A`, neither its monotonicity
nor its integral condition: the process is `A (max 1 (sup_{u ≤ t} E u))` for no function `A`.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-- **Adjusted running maxima are not exhaustive** [dH26, Proposition B.3]. -/
theorem proposition_B_3 {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ V : ℕ → Ω → ℝ≥0∞, IsEProcess V ℱ {P} ∧ Monotone V ∧ V 0 ≠ V 1 ∧
      ¬ ∃ (A : ℝ≥0∞ → ℝ≥0∞) (E : ℕ → Ω → ℝ≥0∞), IsAdjuster A ∧ IsEProcess E ℱ {P} ∧
        (∀ ω, E 0 ω = 1) ∧ ∀ t ω, V t ω = A (max 1 (⨆ (u) (_ : u ≤ t), E u ω)) := by
  have hmono : Monotone fun (t : ℕ) (_ : Ω) ↦ if t = 0 then (0 : ℝ≥0∞) else 2⁻¹ := by
    intro s t hst ω
    by_cases hs : s = 0
    · simp [hs]
    · simp [hs, (Nat.pos_of_ne_zero hs |>.trans_le hst).ne']
  obtain ⟨ω₀⟩ := P.nonempty_of_neZero
  refine ⟨fun t _ ↦ if t = 0 then 0 else 2⁻¹, ?_, hmono, fun h ↦ ?_, ?_⟩
  · refine (isEProcess_iff_forall_isEVar (fun _ ↦ measurable_const)
      fun t ↦ .of_forall (hmono t.le_succ)).2 fun t ↦ ⟨measurable_const, fun Q hQ ↦ ?_⟩
    rw [mem_singleton_iff.1 hQ, lintegral_const, measure_univ, mul_one]
    split_ifs <;> simp
  · exact ENNReal.inv_ne_zero.2 (ENNReal.ofNat_ne_top (n := 2))
      (by simpa using (congrFun h ω₀).symm)
  · rintro ⟨A, E, -, hE, hE0, hV⟩
    -- `A 1 = V 0 = 0` and `V 1 ≠ 0` force `E 1 > 1` everywhere
    have hA : A 1 = 0 := by simpa [hE0] using (hV 0 ω₀).symm
    have hE1 (ω : Ω) : 1 < E 1 ω := by
      by_contra! h
      have hsup : ⨆ (u) (_ : u ≤ 1), E u ω ≤ 1 := iSup₂_le fun u hu ↦ by
        interval_cases u
        exacts [(hE0 ω).le, h]
      simpa [max_eq_left hsup, hA] using hV 1 ω
    -- but an e-process that starts at `1` and does not decrease stays at `1`
    obtain ⟨ω, hω⟩ := (hE.ae_eq_of_ae_le (mem_singleton P) (m := 0) (n := 1) (by simp [hE0])
      (.of_forall fun ω ↦ (hE0 ω).le.trans (hE1 ω).le)).exists
    exact (hE1 ω).ne' (hω.symm.trans (hE0 ω))

end DeHeide2026Dynamic
