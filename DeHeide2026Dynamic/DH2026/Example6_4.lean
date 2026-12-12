/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs
import LMLExplore.EValues.MultipleTesting.Simes

/-!
# §6.4: fixed-time PRDS is not enough for stopping-time BH

For every `α ∈ (0, 1)` there are two p-processes, each valid under optional stopping and
independent of the other at every fixed time, and a stopping time bounded by `3`, such that BH at
level `α` applied at the stopping time has FDR `α + (1 - α) α² / 4 > α` under the global null
[dH26, §6.4, (6.5)]. BH on p-values is written as `eBH` on their inverses.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-! ### BH for two hypotheses -/

/-- For two hypotheses, BH at level `α ∉ {0, ∞}` makes a rejection exactly when one of the p-values
is at most `α / 2` or both are at most `α`. -/
lemma eBH_inv_nonempty_iff {x : Fin 2 → ℝ≥0∞} {α : ℝ≥0∞} (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    (eBH (fun i ↦ (x i)⁻¹) α).Nonempty ↔ (∃ i, 2 * x i ≤ α) ∨ ∀ i, x i ≤ α := by
  have htwo (i : Fin 2) : 2 * x i ≤ α * 2 ↔ x i ≤ α := by
    rw [mul_comm α, ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top]
  simp only [eBH_nonempty_iff, isSelfConsistent_inv_iff hα₀ hα, Fintype.card_fin, Nat.cast_ofNat]
  constructor
  · rintro ⟨R, ⟨i, hi⟩, hR⟩
    by_cases hcard : R.card ≤ 1
    · refine Or.inl ⟨i, (hR i hi).trans (mul_le_of_le_one_right' ?_)⟩
      exact_mod_cast hcard
    · have huniv : R = Finset.univ := Finset.eq_univ_of_card R
        (le_antisymm (Finset.card_le_univ R) (by rw [Fintype.card_fin]; omega))
      refine Or.inr fun j ↦ (htwo j).1 ?_
      simpa [huniv] using hR j (by simp [huniv])
  · rintro (⟨i, hi⟩ | h)
    · exact ⟨{i}, Finset.singleton_nonempty i, by simpa using hi⟩
    · exact ⟨Finset.univ, Finset.univ_nonempty, fun i _ ↦ by simpa using (htwo i).2 (h i)⟩

/-- When every hypothesis is a true null, the false discovery proportion is `1` as soon as there is
a rejection. -/
lemma fdp_univ_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Finset ι) :
    fdp Finset.univ R = if R.Nonempty then 1 else 0 := by
  split_ifs with h
  · have hcard : (R.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 h.card_ne_zero
    rw [fdp_def, Finset.inter_univ, max_eq_left (Nat.one_le_cast.2 h.card_pos),
      ENNReal.div_self hcard (ENNReal.natCast_ne_top _)]
  · simp [Finset.not_nonempty_iff_eq_empty.1 h]

/-! ### The example of §6.4 -/

namespace BHStopping

/-- The sample space of [dH26, §6.4]: an outcome is `((W, B₁), B₂)`, with `W = A, B, N` written
`0, 1, 2`. -/
abbrev Sample : Type := (Fin 3 × Bool) × Bool

/-- The Bernoulli variable `B_i` of the hypothesis `i`. -/
def coin (i : Fin 2) (ω : Sample) : Bool := ![ω.1.2, ω.2] i

/-- The law of `W`: `α / 2` for `A` and `B`, and `1 - α` for `N`. -/
noncomputable def lawW (α : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal (α / 2) • Measure.dirac 0 + ENNReal.ofReal (α / 2) • Measure.dirac 1 +
    ENNReal.ofReal (1 - α) • Measure.dirac 2

/-- The Bernoulli law of `B₁` and `B₂`, of parameter `α / 2`. -/
noncomputable def lawB (α : ℝ) : Measure Bool :=
  ENNReal.ofReal (α / 2) • Measure.dirac true + ENNReal.ofReal (1 - α / 2) • Measure.dirac false

/-- The law of `((W, B₁), B₂)`, with independent coordinates. -/
noncomputable def law (α : ℝ) : Measure Sample := ((lawW α).prod (lawB α)).prod (lawB α)

/-- The global filtration: at each time `s ≤ 2` one learns whether `W + 1 = s`, so whether `W = A`
at time `1` and `W = B` at time `2`, and everything is known from time `3` on. -/
def filtration : Filtration ℕ (inferInstance : MeasurableSpace Sample) where
  seq t := ⨆ (s) (_ : s ≤ t),
    if 3 ≤ s then ⊤ else MeasurableSpace.comap (fun ω : Sample ↦ decide ((ω.1.1 : ℕ) + 1 = s)) ⊤
  mono' _ _ hst := biSup_mono fun _ hs ↦ le_trans hs hst
  le' _ := fun _ _ ↦ MeasurableSet.of_discrete

/-- The p-value of the hypothesis `i` at time `t`: it is `α / 2` at time `i + 1` when `W = i`, it is
`α` from time `3` on when `B_i = 1`, and `1` otherwise. -/
noncomputable def pValue (α : ℝ) (i : Fin 2) (t : ℕ) (ω : Sample) : ℝ≥0∞ :=
  if t = i + 1 ∧ (ω.1.1 : ℕ) + 1 = t then ENNReal.ofReal (α / 2)
  else if 3 ≤ t ∧ coin i ω then ENNReal.ofReal α else 1

/-- The first of the times `1, 2, 3` at which BH makes a rejection, or `3`: it is `W + 1`. -/
def time (ω : Sample) : WithTop ℕ := ((ω.1.1 : ℕ) + 1 : ℕ)

/-- What is learnt at time `s` is known at every later time. -/
lemma le_filtration {s t : ℕ} (hst : s ≤ t) : (if 3 ≤ s then ⊤ else MeasurableSpace.comap
    (fun ω : Sample ↦ decide ((ω.1.1 : ℕ) + 1 = s)) ⊤) ≤ filtration t :=
  le_iSup₂_of_le (f := fun s (_ : s ≤ t) ↦ if 3 ≤ s then ⊤ else
    MeasurableSpace.comap (fun ω : Sample ↦ decide ((ω.1.1 : ℕ) + 1 = s)) ⊤) s hst le_rfl

lemma filtration_eq_top {t : ℕ} (ht : 3 ≤ t) : filtration t = ⊤ :=
  top_unique <| by simpa [ht] using le_filtration (le_refl t)

lemma measurableSet_add_one_eq (t : ℕ) :
    MeasurableSet[filtration t] {ω : Sample | (ω.1.1 : ℕ) + 1 = t} := by
  by_cases ht : 3 ≤ t
  · rw [filtration_eq_top ht]
    exact MeasurableSpace.measurableSet_top
  · have hle := le_filtration (le_refl t)
    rw [ite_eq_right ht] at hle
    exact hle _ ⟨{true}, MeasurableSpace.measurableSet_top, by ext; simp⟩

lemma adapted_pValue (α : ℝ) (i : Fin 2) : Adapted filtration (pValue α i) := by
  intro t
  by_cases ht : 3 ≤ t
  · rw [filtration_eq_top ht]
    exact measurable_from_top
  · have h : pValue α i t = fun ω ↦
        if t = i + 1 ∧ (ω.1.1 : ℕ) + 1 = t then ENNReal.ofReal (α / 2) else 1 := by
      ext ω
      simp [pValue, ht]
    rw [h]
    refine Measurable.ite ?_ measurable_const measurable_const
    by_cases hi : t = i + 1
    · simpa only [hi, true_and] using hi ▸ measurableSet_add_one_eq t
    · simp [hi]

lemma isStoppingTime_time : IsStoppingTime filtration time :=
  isStoppingTime_of_measurableSet_eq fun t ↦ by
    convert measurableSet_add_one_eq t using 3 with ω
    exact WithTop.coe_inj

/-! #### Validity under optional stopping -/

section Law

variable {α : ℝ}

lemma isProbabilityMeasure_lawW (hα : α ∈ Ioo 0 1) : IsProbabilityMeasure (lawW α) := ⟨by
  have h0 : 0 ≤ α / 2 := by linarith [hα.1]
  have h1 : 0 ≤ 1 - α := by linarith [hα.2]
  simp only [lawW, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by linarith) h1, ENNReal.ofReal_eq_one]
  ring⟩

lemma isProbabilityMeasure_lawB (hα : α ∈ Ioo 0 1) : IsProbabilityMeasure (lawB α) := ⟨by
  simp only [lawB, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [hα.1]) (by linarith [hα.2]), ENNReal.ofReal_eq_one]
  ring⟩

lemma isProbabilityMeasure_law (hα : α ∈ Ioo 0 1) : IsProbabilityMeasure (law α) := by
  have := isProbabilityMeasure_lawW hα
  have := isProbabilityMeasure_lawB hα
  unfold law
  infer_instance

lemma lawW_singleton (i : Fin 2) : lawW α {i.castSucc} = ENNReal.ofReal (α / 2) := by
  fin_cases i <;> simp [lawW]

lemma lawW_two : lawW α {2} = ENNReal.ofReal (1 - α) := by simp [lawW]

lemma lawB_true : lawB α {true} = ENNReal.ofReal (α / 2) := by simp [lawB]

/-- The probability of `W = i`. -/
lemma law_eq (hα : α ∈ Ioo 0 1) (i : Fin 2) :
    law α {ω | (ω.1.1 : ℕ) = i} = ENNReal.ofReal (α / 2) := by
  have := isProbabilityMeasure_lawW hα
  have := isProbabilityMeasure_lawB hα
  have h : {ω : Sample | (ω.1.1 : ℕ) = i} = ({i.castSucc} ×ˢ univ) ×ˢ univ := by
    ext ω
    simp [Fin.ext_iff]
  rw [h, law, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_one,
    lawW_singleton]

/-- The probability of `B_i = 1`. -/
lemma law_coin (hα : α ∈ Ioo 0 1) (i : Fin 2) :
    law α {ω | coin i ω = true} = ENNReal.ofReal (α / 2) := by
  have := isProbabilityMeasure_lawW hα
  have := isProbabilityMeasure_lawB hα
  fin_cases i
  · have h : {ω : Sample | coin 0 ω = true} = (univ ×ˢ {true}) ×ˢ univ := by
      ext ω
      simp [coin]
    simp only [Fin.zero_eta, h, law, Measure.prod_prod, lawB_true, measure_univ, one_mul, mul_one]
  · have h : {ω : Sample | coin 1 ω = true} = univ ×ˢ {true} := by
      ext ω
      simp [coin]
    simp only [Fin.mk_one, h, law, Measure.prod_prod, lawB_true, measure_univ, one_mul]

/-- Each coordinate is a p-process: below the level `α` it can only be reached at time `i + 1`, with
probability `α / 2`, and the union of the two events has probability at most `α`. -/
lemma isPProcess_pValue (hα : α ∈ Ioo 0 1) (i : Fin 2) :
    IsPProcess (pValue α i) filtration {law α} := by
  have := isProbabilityMeasure_law hα
  refine isPProcess_iff_measure_exists_le_le.2 ⟨adapted_pValue α i, fun P hP u ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 hP]
  rcases le_or_gt 1 u with hu | hu
  · exact prob_le_one.trans hu
  -- A p-value below `1` comes from `W = i` or from `B_i = 1`.
  have hsub (ω : Sample) (h : ∃ t, pValue α i t ω ≤ u) :
      ((ω.1.1 : ℕ) = i ∧ ENNReal.ofReal (α / 2) ≤ u) ∨
        (coin i ω = true ∧ ENNReal.ofReal α ≤ u) := by
    obtain ⟨t, ht⟩ := h
    rw [pValue] at ht
    split_ifs at ht with h1 h2
    · exact Or.inl ⟨by omega, ht⟩
    · exact Or.inr ⟨h2.2, ht⟩
    · exact absurd ht (not_le.2 hu)
  rcases le_or_gt (ENNReal.ofReal α) u with hαu | hαu
  · calc law α {ω | ∃ t, pValue α i t ω ≤ u}
        ≤ law α ({ω | (ω.1.1 : ℕ) = i} ∪ {ω | coin i ω = true}) :=
          measure_mono fun ω hω ↦ (hsub ω hω).imp And.left And.left
      _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := by
          refine (measure_union_le _ _).trans_eq ?_
          rw [law_eq hα, law_coin hα]
      _ = ENNReal.ofReal α := by
          rw [← ENNReal.ofReal_add (by linarith [hα.1]) (by linarith [hα.1]), add_halves]
      _ ≤ u := hαu
  · have hsub' : {ω | ∃ t, pValue α i t ω ≤ u} ⊆
        {ω : Sample | (ω.1.1 : ℕ) = i ∧ ENNReal.ofReal (α / 2) ≤ u} := fun ω hω ↦
      (hsub ω hω).resolve_right fun h ↦ absurd h.2 (not_le.2 hαu)
    by_cases h2 : ENNReal.ofReal (α / 2) ≤ u
    · exact ((measure_mono hsub').trans_eq (by simpa [h2] using law_eq hα i)).trans h2
    · rw [measure_mono_null hsub' (by simp [h2])]
      exact zero_le

/-! #### Independence at every fixed time -/

/-- At every fixed time, the two p-values are independent: at time `2` the first is constant, and at
every other time the second is a function of `B₂`. -/
lemma indepFun_pValue (hα : α ∈ Ioo 0 1) (t : ℕ) :
    IndepFun (pValue α 0 t) (pValue α 1 t) (law α) := by
  have := isProbabilityMeasure_lawW hα
  have := isProbabilityMeasure_lawB hα
  have := isProbabilityMeasure_law hα
  by_cases ht : t = 2
  · have h : pValue α 0 t = fun _ ↦ 1 := by
      ext ω
      simp [pValue, ht]
    rw [h]
    exact indepFun_const_left 1 _
  · have h₀ : pValue α 0 t = fun ω ↦ pValue α 0 t (ω.1, true) := rfl
    have h₁ : pValue α 1 t = fun ω ↦ pValue α 1 t ((0, true), ω.2) := by
      ext ω
      simp [pValue, coin, ht]
    rw [law, h₀, h₁]
    exact indepFun_prod (X := fun y ↦ pValue α 0 t (y, true))
      (Y := fun b ↦ pValue α 1 t ((0, true), b)) .of_discrete .of_discrete

/-! #### BH at the stopping time -/

/-- The p-values at the stopping time: that of `i` is `α / 2` when `W = i`, it is `α` when `W = N`
and `B_i = 1`, and `1` otherwise. -/
lemma stoppedValue_pValue (α : ℝ) (i : Fin 2) (ω : Sample) :
    stoppedValue (pValue α i) time ω = if (ω.1.1 : ℕ) = i then ENNReal.ofReal (α / 2)
      else if (ω.1.1 : ℕ) = 2 ∧ coin i ω then ENNReal.ofReal α else 1 := by
  have h3 : 3 ≤ (ω.1.1 : ℕ) + 1 ↔ (ω.1.1 : ℕ) = 2 := by omega
  have htime : (time ω).untopA = (ω.1.1 : ℕ) + 1 := rfl
  simp [stoppedValue, htime, pValue, h3]

/-- BH at the stopping time makes a rejection exactly when `W ≠ N` or `B₁ = B₂ = 1`. -/
lemma eBH_stoppedValue_nonempty_iff (hα : α ∈ Ioo 0 1) (ω : Sample) :
    (eBH (fun i ↦ (stoppedValue (pValue α i) time ω)⁻¹) (ENNReal.ofReal α)).Nonempty ↔
      (ω.1.1 : ℕ) ≠ 2 ∨ ∀ i, coin i ω = true := by
  have hα₀ : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα.1).ne'
  have hα1 : ENNReal.ofReal α < 1 := by simpa using hα.2
  have hhalf : 2 * ENNReal.ofReal (α / 2) = ENNReal.ofReal α := by
    rw [two_mul, ← ENNReal.ofReal_add (by linarith [hα.1]) (by linarith [hα.1]), add_halves]
  rw [eBH_inv_nonempty_iff hα₀ ENNReal.ofReal_ne_top]
  simp only [stoppedValue_pValue]
  by_cases hW : (ω.1.1 : ℕ) = 2
  · -- Nothing is stopped before time `3`: the p-values are `α` or `1`.
    have hne (i : Fin 2) : (2 : ℕ) ≠ i := by omega
    have hno (i : Fin 2) :
        ¬ 2 * (if coin i ω then ENNReal.ofReal α else 1) ≤ ENNReal.ofReal α := by
      refine not_le.2 ?_
      split_ifs
      · rw [two_mul]
        exact ENNReal.lt_add_right ENNReal.ofReal_ne_top hα₀
      · exact hα1.trans (by norm_num)
    simp only [hW, hne, ite_false, true_and, hno, exists_false, false_or, ne_eq, not_true_eq_false]
    refine forall_congr' fun i ↦ ?_
    split_ifs with h <;> simp [h, hα.2]
  · refine iff_of_true (Or.inl ⟨⟨ω.1.1, by omega⟩, ?_⟩) (Or.inl hW)
    simp [hhalf]

/-- The probability that BH makes a rejection at the stopping time. -/
lemma law_rejection (hα : α ∈ Ioo 0 1) :
    law α {ω | (ω.1.1 : ℕ) ≠ 2 ∨ ∀ i, coin i ω = true} =
      ENNReal.ofReal (α + (1 - α) * α ^ 2 / 4) := by
  have h : {ω : Sample | (ω.1.1 : ℕ) ≠ 2 ∨ ∀ i, coin i ω = true} =
      ({ω : Sample | (ω.1.1 : ℕ) = (0 : Fin 2)} ∪ {ω : Sample | (ω.1.1 : ℕ) = (1 : Fin 2)}) ∪
        ({2} ×ˢ {true}) ×ˢ {true} := by
    ext ⟨⟨w, b₁⟩, b₂⟩
    fin_cases w <;> simp [coin, Fin.forall_fin_two]
  have hN : law α (({2} ×ˢ {true}) ×ˢ {true}) =
      ENNReal.ofReal (1 - α) * ENNReal.ofReal (α / 2) * ENNReal.ofReal (α / 2) := by
    rw [law, Measure.prod_prod, Measure.prod_prod, lawW_two, lawB_true]
  have h0 : 0 ≤ α / 2 := by linarith [hα.1]
  have h1 : 0 ≤ 1 - α := by linarith [hα.2]
  rw [h, measure_union _ .of_discrete, measure_union _ .of_discrete, law_eq hα, law_eq hα, hN,
    ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add h0 h0,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  · congr 1
    ring
  · exact Set.disjoint_left.2 fun ω h0 h1 ↦ by simp_all
  · exact Set.disjoint_left.2 fun ω h0 h1 ↦ by simp_all

end Law

end BHStopping

/-- **Fixed-time PRDS is not enough for stopping-time BH** [dH26, §6.4]. -/
theorem example_6_4 {α : ℝ} (hα : α ∈ Ioo 0 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (p : Fin 2 → ℕ → Ω → ℝ≥0∞) (τ : Ω → WithTop ℕ),
      (∀ i, IsPProcess (p i) ℱ {P}) ∧ (∀ t, IndepFun (p 0 t) (p 1 t) P) ∧
        IsStoppingTime ℱ τ ∧ (∀ ω, τ ω ≤ 3) ∧
        ∫⁻ ω, fdp Finset.univ (eBH (fun i ↦ (stoppedValue (p i) τ ω)⁻¹) (ENNReal.ofReal α)) ∂P =
          ENNReal.ofReal (α + (1 - α) * α ^ 2 / 4) := by
  have hP := BHStopping.isProbabilityMeasure_law hα
  refine ⟨BHStopping.Sample, inferInstance, BHStopping.filtration, BHStopping.law α, hP,
    BHStopping.pValue α, BHStopping.time, BHStopping.isPProcess_pValue hα,
    BHStopping.indepFun_pValue hα, BHStopping.isStoppingTime_time, fun ω ↦ ?_, ?_⟩
  · exact WithTop.coe_le_coe.2 (Nat.succ_le_succ (Nat.lt_succ_iff.1 ω.1.1.isLt))
  · simp_rw [fdp_univ_eq_ite, BHStopping.eBH_stoppedValue_nonempty_iff hα]
    rw [← BHStopping.law_rejection hα, ← lintegral_indicator_one .of_discrete]
    exact lintegral_congr fun ω ↦ by simp [Set.indicator_apply]

end DeHeide2026Dynamic
