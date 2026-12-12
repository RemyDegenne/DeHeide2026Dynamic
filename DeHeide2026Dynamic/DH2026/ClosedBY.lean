/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs
public import DeHeide2026Dynamic.ForLMLExplore.EValues.MultipleTesting.ClosedBY
import DeHeide2026Dynamic.ForLMLExplore.NumberTheory.Harmonic.Basic
import Mathlib.NumberTheory.Harmonic.Int

/-!
# §6.3: persistent closed BY

For a fixed finite family and nonincreasing coordinate p-processes valid under optional stopping,
the averages over `S` of the closed-BY calibrators `q_{#S, α}` of the coordinates form a
time-monotone dynamic intersection e-process collection, whose dynamic e-closure is setwise
persistent and controls simultaneous SupFDR at level `α` [dH26, §6.3], with the construction of
[dH26, Appendix B.4]. The calibrators are the Benjamini–Yekutieli calibrators of `ForLMLExplore/`
(`closedBYCalibrator_eq_byCalibrator`), and the containment of the BY rejection set at every fixed
time, which the statement leaves out, is
`ProbabilityTheory.eBH_inv_div_harmonic_mem_eClosure_closedBYECollection`.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-! ### The calibrator is the Benjamini–Yekutieli calibrator -/

/-- The threshold of `j` rejections among `k` hypotheses, read on the index: for a finite p-value
`p` and `k ≠ 0`, `p ≤ α j / (k h_k)` exactly when `max ⌈k h_k p / α⌉ 1 ≤ j`, for `j ≥ 1`. -/
lemma le_threshold_iff_max_ceil_le {k j : ℕ} (hk : k ≠ 0) (hj : 1 ≤ j) {α : ℝ} (hα : 0 < α)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    p ≤ ENNReal.ofReal α * j / (k * ENNReal.ofReal (harmonic k)) ↔
      max ⌈k * (harmonic k : ℝ) * p.toReal / α⌉₊ 1 ≤ j := by
  have hk₀ : (0 : ℝ) < k := by positivity
  have hh : (0 : ℝ) < harmonic k := by exact_mod_cast harmonic_pos hk
  rw [← ENNReal.ofReal_natCast j, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul hα.le,
    ← ENNReal.ofReal_mul hk₀.le, ← ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.le_ofReal_iff_toReal_le hp (by positivity), max_le_iff, Nat.ceil_le,
    le_div_iff₀ (by positivity), div_le_iff₀ hα, and_iff_left hj]
  ring_nf

/-- **The closed-BY calibrator of [dH26, Appendix B.4] is the Benjamini–Yekutieli calibrator**:
the closed form `k 𝟙{h_k p ≤ α} / (α max(⌈k h_k p / α⌉, 1))` is the truncation
`T (α / (h_k p)) / α` to the grid of e-BH. -/
lemma closedBYCalibrator_eq_byCalibrator {α : ℝ} (hα : 0 < α) (k : ℕ) (p : ℝ≥0∞) :
    closedBYCalibrator k α p = byCalibrator k (ENNReal.ofReal α) p := by
  have hα₀ : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
  rcases eq_or_ne k 0 with rfl | hk
  · simp [closedBYCalibrator]
  have hh : (0 : ℝ) < harmonic k := by exact_mod_cast harmonic_pos hk
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [byCalibrator_of_lt]
    · simp [closedBYCalibrator]
    · rw [ENNReal.mul_top (ENNReal.ofReal_harmonic_ne_zero hk)]
      exact ENNReal.ofReal_lt_top
  rw [closedBYCalibrator]
  split_ifs with h
  · -- The calibrated value is the grid point `k / c`, `c` the least index whose threshold is at
    -- least `p`.
    set c : ℕ := max ⌈k * (harmonic k : ℝ) * p.toReal / α⌉₊ 1 with hc
    have hc1 : 1 ≤ c := le_max_right _ _
    have hck : c ≤ k := by
      refine max_le (Nat.ceil_le.2 ?_) (Nat.one_le_iff_ne_zero.2 hk)
      rw [div_le_iff₀ hα, mul_assoc]
      gcongr
      exact h.1
    have hval : eBHTruncation k (ENNReal.ofReal α / (ENNReal.ofReal (harmonic k) * p)) = k / c := by
      have hiff {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) := (div_le_mul_byCalibrator_iff (x := p) hj hjk
        hα₀ ENNReal.ofReal_ne_top).trans (le_threshold_iff_max_ceil_le hk hj hα hp)
      rw [← mul_byCalibrator k hα₀ ENNReal.ofReal_ne_top]
      refine le_antisymm ?_ ((hiff hc1 hck).2 le_rfl)
      rw [mul_byCalibrator k hα₀ ENNReal.ofReal_ne_top] at hiff ⊢
      rcases (isGreatest_eBHTruncation k
        (ENNReal.ofReal α / (ENNReal.ofReal (harmonic k) * p))).1.1 with h0 | ⟨j, hj, hjT⟩
      · simp [h0]
      · rw [← hjT]
        exact ENNReal.div_le_div_left (Nat.cast_le.2 ((hiff hj.1 hj.2).1 hjT.le)) _
    rw [byCalibrator_def, hval, ← Nat.cast_one, ← Nat.cast_max, ← hc, ENNReal.ofReal_div_of_pos
      (by positivity), ENNReal.ofReal_mul hα.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    simp only [div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inl hα₀) (Or.inl (by finiteness)), mul_comm _ (c : ℝ≥0∞)⁻¹, mul_assoc]
  · rw [byCalibrator_of_lt]
    rw [← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_mul hh.le]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hα.le).2 (not_le.1 fun h' ↦ h ⟨h', hp⟩)

/-! ### Persistent closed BY -/

/-- **Persistent closed BY** [dH26, §6.3]. -/
theorem closed_by {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℕ mΩ} {H : ι → Set (Measure Ω)} {α : ℝ} (hα : α ∈ Ioc 0 1)
    {p : ι → ℕ → Ω → ℝ≥0∞} (hp : ∀ i, IsPProcess (p i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i})
    (hanti : ∀ i, Antitone (p i)) :
    let E : Finset ι → ℕ → Ω → ℝ≥0∞ := fun S t ω ↦
      (∑ i ∈ S, closedBYCalibrator S.card α (p i t ω)) / S.card
    IsDynamicECollection E H ℱ ∧ (∀ S : Finset ι, S.Nonempty → Monotone (E S)) ∧
      Monotone (dynamicEClosure fdp (ENNReal.ofReal α) E fun _ ↦ Finset.univ) ∧
      ControlsSupLoss fdp (ENNReal.ofReal α) (dynamicEClosure fdp (ENNReal.ofReal α) E
        fun _ ↦ Finset.univ) H (fun _ ↦ Finset.univ) := by
  intro E
  have hE : E = fun S t ↦ closedBYECollection (ENNReal.ofReal α) (p · t) S := by
    ext S t ω
    simp only [E, closedBYECollection_apply, closedBYCalibrator_eq_byCalibrator hα.1]
  rw [hE]
  exact ⟨isDynamicECollection_closedBYECollection hp _,
    fun S _ ↦ monotone_closedBYECollection hanti _ S,
    monotone_dynamicEClosure_closedBYECollection hanti _,
    controlsSupLoss_closedBYECollection hanti hp _⟩

end DeHeide2026Dynamic
