/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import DeHeide2026Dynamic.ForLMLExplore.EValues.MultipleTesting.Truncation
public import LMLExplore.EValues.EProcess.SequentialTest
public import Mathlib.NumberTheory.Harmonic.Defs
import DeHeide2026Dynamic.ForLMLExplore.NumberTheory.Harmonic.Basic
import LMLExplore.Basic.ENNReal.Inv
import LMLExplore.EValues.MultipleTesting.Simes

/-!
# The Benjamini–Yekutieli procedure

For `K` hypotheses with p-values `x i`, the procedure of Benjamini and Yekutieli at level `α`
[BY01] is the procedure of Benjamini and Hochberg at the level `α / ℓ_K`, with
`ℓ_K = 1 + 1 / 2 + ⋯ + 1 / K` the harmonic number: it rejects the largest set `R` with
`x i ≤ α * #R / (K * ℓ_K)` for every `i ∈ R`. It controls the false discovery rate under arbitrary
dependence of the p-values.

It is e-BH applied to calibrated p-values [RW, Proposition 9.16]. The **Benjamini–Yekutieli
calibrator** (`ProbabilityTheory.byCalibrator K α`) is `x ↦ T (α / (ℓ_K * x)) / α`, with `T` the
truncation `ProbabilityTheory.eBHTruncation K` to the grid `{K / j | 1 ≤ j ≤ K} ∪ {0}` of e-BH
[WR22, (7)]: its value is `K / (α * j)` when `α * (j - 1) / (K * ℓ_K) < x ≤ α * j / (K * ℓ_K)`, and
`0` when `α / ℓ_K < x`. It turns every p-variable into an e-variable, at every level, and with
equality in expectation for exact p-variables when `α ≤ ℓ_K`; so it is then a p-to-e calibrator in
the sense of `ProbabilityTheory.IsPToECalibrator`. The harmonic number is written
`ENNReal.ofReal (harmonic K)`, with Mathlib's rational `harmonic`.

## Main definitions

* `ProbabilityTheory.byCalibrator K α`: the Benjamini–Yekutieli calibrator for `K` hypotheses at
  level `α`.

## Main statements

* `ProbabilityTheory.div_le_mul_byCalibrator_iff`: `K / j ≤ α * byCalibrator K α x` exactly when
  `x ≤ α * j / (K * ℓ_K)`, for `1 ≤ j ≤ K` and `α ∉ {0, ∞}`.
* `ProbabilityTheory.IsPVar.isEVar_byCalibrator_comp`,
  `ProbabilityTheory.IsPProcess.isEProcess_byCalibrator_comp`: the calibrated p-variables are
  e-variables, and the calibrated p-processes are e-processes.
* `ProbabilityTheory.isPToECalibrator_byCalibrator`,
  `ProbabilityTheory.lintegral_byCalibrator_eq_one`: for `α ≤ ℓ_K` it is a p-to-e calibrator, and
  `∫₀¹ byCalibrator K α = 1` when moreover `K ≠ 0` and `α ≠ 0`.
* `ProbabilityTheory.eBH_byCalibrator_eq`: e-BH of the calibrated p-values at level `α` is the
  Benjamini–Yekutieli procedure, e-BH of the inverse p-values at level `α / ℓ_K`.
* `ProbabilityTheory.lintegral_fdp_eBH_inv_div_harmonic_le`: the Benjamini–Yekutieli procedure has
  false discovery rate at most `α * #N / K`, with `N` the true nulls, under arbitrary dependence
  [BY01, Theorem 1.3].

## References

* [BY01] Y. Benjamini and D. Yekutieli, *The control of the false discovery rate in multiple
  testing under dependency*, Ann. Statist. 29 (2001), 1165–1188.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6.
* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {K j : ℕ} {α x y : ℝ≥0∞}

/-! ### The calibrator -/

/-- The **Benjamini–Yekutieli calibrator** for `K` hypotheses at level `α`
[RW, Proposition 9.16 (i)]: `x ↦ T (α / (ℓ_K * x)) / α`, with `ℓ_K` the harmonic number and `T` the
truncation to the grid `{K / j | 1 ≤ j ≤ K} ∪ {0}` of e-BH. -/
noncomputable def byCalibrator (K : ℕ) (α x : ℝ≥0∞) : ℝ≥0∞ :=
  eBHTruncation K (α / (ENNReal.ofReal (harmonic K) * x)) / α

lemma byCalibrator_def (K : ℕ) (α x : ℝ≥0∞) :
    byCalibrator K α x = eBHTruncation K (α / (ENNReal.ofReal (harmonic K) * x)) / α := (rfl)

@[simp]
lemma byCalibrator_zero_left (α x : ℝ≥0∞) : byCalibrator 0 α x = 0 := by
  simp [byCalibrator_def]

@[simp]
lemma byCalibrator_zero_level (K : ℕ) (x : ℝ≥0∞) : byCalibrator K 0 x = 0 := by
  simp [byCalibrator_def]

@[simp]
lemma byCalibrator_top_level (K : ℕ) (x : ℝ≥0∞) : byCalibrator K ∞ x = 0 := by
  simp [byCalibrator_def]

/-- The calibrator decreases with the p-value. -/
lemma antitone_byCalibrator (K : ℕ) (α : ℝ≥0∞) : Antitone (byCalibrator K α) := fun x y hxy ↦ by
  rw [byCalibrator_def, byCalibrator_def]
  gcongr
  exact monotone_eBHTruncation K (by gcongr)

@[fun_prop]
lemma measurable_byCalibrator (K : ℕ) (α : ℝ≥0∞) : Measurable (byCalibrator K α) :=
  (antitone_byCalibrator K α).measurable

/-- The calibrated value at the p-value `0` is the largest value `K / α`. -/
lemma byCalibrator_apply_zero (K : ℕ) (hα₀ : α ≠ 0) : byCalibrator K α 0 = K / α := by
  simp [byCalibrator_def, ENNReal.div_zero hα₀]

/-- At a level `α ∉ {0, ∞}`, the calibrated value times the level is the truncated value. -/
lemma mul_byCalibrator (K : ℕ) (hα₀ : α ≠ 0) (hα : α ≠ ∞) (x : ℝ≥0∞) :
    α * byCalibrator K α x = eBHTruncation K (α / (ENNReal.ofReal (harmonic K) * x)) := by
  rw [byCalibrator_def, ENNReal.mul_div_cancel hα₀ hα]

/-- A grid point `K / j` is at most `α / (ℓ_K * x)` exactly when `x ≤ α * j / (K * ℓ_K)`. -/
private lemma div_le_div_harmonic_mul_iff (hj : 1 ≤ j) (hjK : j ≤ K) (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    (K : ℝ≥0∞) / j ≤ α / (ENNReal.ofReal (harmonic K) * x) ↔
      x ≤ α * j / (K * ENNReal.ofReal (harmonic K)) := by
  have hj₀ : (j : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hK : K ≠ 0 := by omega
  have hK₀ : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hK
  have hℓ := ENNReal.ofReal_harmonic_ne_zero hK
  rw [ENNReal.le_div_iff_mul_le (Or.inr hα₀) (Or.inr hα),
    ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero hK₀ hℓ)) (Or.inl (by finiteness)),
    ← ENNReal.div_le_iff hj₀ (by finiteness)]
  simp only [div_eq_mul_inv]
  ring_nf

/-- **The values of the calibrator**: for `1 ≤ j ≤ K` and a level `α ∉ {0, ∞}`, the calibrated
value of `x` is at least `K / (α * j)` exactly when `x ≤ α * j / (K * ℓ_K)`. -/
lemma div_le_mul_byCalibrator_iff (hj : 1 ≤ j) (hjK : j ≤ K) (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    (K : ℝ≥0∞) / j ≤ α * byCalibrator K α x ↔
      x ≤ α * j / (K * ENNReal.ofReal (harmonic K)) := by
  rw [mul_byCalibrator K hα₀ hα, div_le_eBHTruncation_iff hj hjK,
    div_le_div_harmonic_mul_iff hj hjK hα₀ hα]

/-- Above `α / ℓ_K`, the calibrated value is `0`. -/
lemma byCalibrator_of_lt (h : α < ENNReal.ofReal (harmonic K) * x) : byCalibrator K α x = 0 := by
  rw [byCalibrator_def, eBHTruncation_of_lt_one, ENNReal.zero_div]
  exact ENNReal.div_lt_of_lt_mul' (by rwa [mul_one])

/-- The calibrator for one hypothesis is the all-or-nothing bet `α⁻¹ 𝟙[0, α]`. -/
lemma byCalibrator_one_left (hα₀ : α ≠ 0) (hα : α ≠ ∞) (x : ℝ≥0∞) :
    byCalibrator 1 α x = if x ≤ α then α⁻¹ else 0 := by
  have h : 1 ≤ α / x ↔ x ≤ α := by
    rw [ENNReal.le_div_iff_mul_le (Or.inr hα₀) (Or.inr hα), one_mul]
  have hℓ : ENNReal.ofReal (harmonic 1) = 1 := by simp
  simp only [byCalibrator_def, eBHTruncation_one_left, hℓ, one_mul, h]
  split_ifs <;> simp

/-! ### The calibrated p-variables are e-variables -/

/-- The weights of the layer-cake formula of the calibrator sum to the level: with
`c j = α * j / (K * ℓ_K)`, `c K + ∑_{j=1}^{K-1} K / (j * (j + 1)) * c j = α`. -/
private lemma add_sum_Ico_div_mul_threshold (hK : K ≠ 0) (α : ℝ≥0∞) :
    α * K / (K * ENNReal.ofReal (harmonic K)) + ∑ j ∈ Ico 1 K, (K : ℝ≥0∞) / (j * (j + 1)) *
      (α * j / (K * ENNReal.ofReal (harmonic K))) = α := by
  have hK₀ : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hK
  have hℓ := ENNReal.ofReal_harmonic_ne_zero hK
  have hterm (j : ℕ) (hj : j ≠ 0) :
      (K : ℝ≥0∞) / (j * (j + 1)) * (α * j / (K * ENNReal.ofReal (harmonic K))) =
        α / ENNReal.ofReal (harmonic K) * ((j : ℝ≥0∞) + 1)⁻¹ := by
    have hj₀ : (j : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hj
    simp only [div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inl hj₀) (Or.inl (by finiteness)),
      ENNReal.mul_inv (Or.inl hK₀) (Or.inl (by finiteness))]
    calc _ = ((K : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹) * ((j : ℝ≥0∞) * (j : ℝ≥0∞)⁻¹) *
          (α * (ENNReal.ofReal (harmonic K))⁻¹ * ((j : ℝ≥0∞) + 1)⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hK₀ (by finiteness),
        ENNReal.mul_inv_cancel hj₀ (by finiteness), one_mul, one_mul]
  have hsum : 1 + ∑ j ∈ Ico 1 K, ((j : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (harmonic K) := by
    rw [ENNReal.ofReal_harmonic, range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hK)]
    simp
  rw [sum_congr rfl fun j hj ↦ hterm j (by have := mem_Ico.1 hj; omega), ← mul_sum,
    mul_comm (K : ℝ≥0∞), ENNReal.mul_div_mul_right _ _ hK₀ (by finiteness),
    ← mul_one_add, hsum, ENNReal.div_mul_cancel hℓ (by finiteness)]

/-- The layer-cake formula for the expectation of the truncation at `α / (ℓ_K * p)`. -/
private lemma lintegral_eBHTruncation_div_harmonic_mul {P : Measure Ω} {p : Ω → ℝ≥0∞} (hK : K ≠ 0)
    (hα₀ : α ≠ 0) (hα : α ≠ ∞) (hp : AEMeasurable p P) :
    ∫⁻ ω, eBHTruncation K (α / (ENNReal.ofReal (harmonic K) * p ω)) ∂P =
      P {ω | p ω ≤ α * K / (K * ENNReal.ofReal (harmonic K))} +
        ∑ j ∈ Ico 1 K, (K : ℝ≥0∞) / (j * (j + 1)) *
          P {ω | p ω ≤ α * j / (K * ENNReal.ofReal (harmonic K))} := by
  have hKK : (1 : ℝ≥0∞) = K / K :=
    (ENNReal.div_self (Nat.cast_ne_zero.2 hK) (by finiteness)).symm
  rw [lintegral_eBHTruncation hK ((hp.const_mul _).const_div _)]
  congr 1
  · rw [hKK]
    simp_rw [div_le_div_harmonic_mul_iff (Nat.one_le_iff_ne_zero.2 hK) le_rfl hα₀ hα]
  · refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjK⟩ := mem_Ico.1 hj
    simp_rw [div_le_div_harmonic_mul_iff hj1 hjK.le hα₀ hα]

/-- **The Benjamini–Yekutieli calibrator turns p-variables into e-variables**, for every number
`K` of hypotheses, every level and every null [RW, Proposition 9.16 (i)]. -/
lemma IsPVar.isEVar_byCalibrator_comp {S : Set (Measure Ω)} {p : Ω → ℝ≥0∞} (hp : IsPVar p S)
    (K : ℕ) (α : ℝ≥0∞) : IsEVar (fun ω ↦ byCalibrator K α (p ω)) S := by
  refine ⟨(measurable_byCalibrator K α).comp hp.measurable, fun P hP ↦ ?_⟩
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  rcases eq_or_ne α 0 with rfl | hα₀
  · simp
  rcases eq_or_ne α ∞ with rfl | hα
  · simp
  have hint : ∫⁻ ω, eBHTruncation K (α / (ENNReal.ofReal (harmonic K) * p ω)) ∂P ≤ α := by
    rw [lintegral_eBHTruncation_div_harmonic_mul hK hα₀ hα hp.measurable.aemeasurable]
    refine le_of_le_of_eq ?_ (add_sum_Ico_div_mul_threshold hK α)
    gcongr <;> exact hp.measure_le_le P hP _
  simp_rw [byCalibrator_def, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hα₀), ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by rwa [one_mul])

/-- The Benjamini–Yekutieli calibrator turns p-processes into e-processes, at every level. -/
lemma IsPProcess.isEProcess_byCalibrator_comp {ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)}
    {p : ℕ → Ω → ℝ≥0∞} (hp : IsPProcess p ℱ S) (K : ℕ) (α : ℝ≥0∞) :
    IsEProcess (fun t ω ↦ byCalibrator K α (p t ω)) ℱ S :=
  ⟨fun t ↦ (measurable_byCalibrator K α).comp (hp.adapted t), fun _ hτ _ hτN ↦
    (hp.isPVar_stoppedValue_of_le hτ hτN).isEVar_byCalibrator_comp K α⟩

/-- For a level `α ≤ ℓ_K`, the Benjamini–Yekutieli calibrator is a p-to-e calibrator
[RW, Proposition 9.16 (i)]. -/
lemma isPToECalibrator_byCalibrator (hα : α ≤ ENNReal.ofReal (harmonic K)) :
    IsPToECalibrator (byCalibrator K α) := by
  refine isPToECalibrator_iff_isEVar.2 ⟨antitone_byCalibrator K α, fun x hx ↦ ?_,
    isExactPVar_ofReal_volume.toIsPVar.isEVar_byCalibrator_comp K α⟩
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  refine byCalibrator_of_lt (hα.trans_lt ?_)
  simpa using ENNReal.mul_lt_mul_right (ENNReal.ofReal_harmonic_ne_zero hK) (by finiteness) hx

/-- For a level `α ≤ 1`, the Benjamini–Yekutieli calibrator for any number of hypotheses is a
p-to-e calibrator. -/
lemma isPToECalibrator_byCalibrator_of_le_one (K : ℕ) (hα : α ≤ 1) :
    IsPToECalibrator (byCalibrator K α) := by
  rcases eq_or_ne K 0 with rfl | hK
  · refine ⟨antitone_byCalibrator 0 α, fun x _ ↦ byCalibrator_zero_left α x, ?_⟩
    simp
  · exact isPToECalibrator_byCalibrator (hα.trans (ENNReal.one_le_ofReal_harmonic hK))

/-- **The Benjamini–Yekutieli calibrator is exact**: for `K ≠ 0` and a level `0 < α ≤ ℓ_K`, its
integral on `[0, 1]` is `1` [RW, proof of Proposition 9.16]. -/
lemma lintegral_byCalibrator_eq_one (hK : K ≠ 0) (hα₀ : α ≠ 0)
    (hα : α ≤ ENNReal.ofReal (harmonic K)) :
    ∫⁻ x in Set.Icc (0 : ℝ) 1, byCalibrator K α (ENNReal.ofReal x) = 1 := by
  have hα' : α ≠ ∞ := ne_top_of_le_ne_top (by finiteness) hα
  have hK₀ : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hK
  -- The thresholds `α * j / (K * ℓ_K)`, `j ≤ K`, are at most `1`.
  have hle (j : ℕ) (hj : j ≤ K) : α * j / (K * ENNReal.ofReal (harmonic K)) ≤ 1 := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul, mul_comm (K : ℝ≥0∞)]
    gcongr
  have hvol (j : ℕ) (hj : j ≤ K) := isExactPVar_ofReal_volume.measure_le_eq _
    (Set.mem_singleton _) _ (hle j hj)
  simp_rw [byCalibrator_def, div_eq_mul_inv _ α]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hα₀),
    lintegral_eBHTruncation_div_harmonic_mul hK hα₀ hα' (by fun_prop), hvol K le_rfl,
    sum_congr rfl fun j hj ↦ by rw [hvol j (mem_Ico.1 hj).2.le],
    add_sum_Ico_div_mul_threshold hK, ENNReal.mul_inv_cancel hα₀ hα']

/-! ### The Benjamini–Yekutieli procedure -/

section Procedure

variable [Fintype ι] {p : ι → ℝ≥0∞} {R : Finset ι}

/-- **The compliant sets of the Benjamini–Yekutieli procedure**: a set `R` is self-consistent at
level `α ∉ {0, ∞}` for the calibrated p-values `p i` exactly when `p i ≤ α * #R / (K * ℓ_K)` for
every `i ∈ R`, with `K` the number of hypotheses. -/
lemma isSelfConsistent_byCalibrator_iff (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    IsSelfConsistent (fun i ↦ byCalibrator (Fintype.card ι) α (p i)) α R ↔
      ∀ i ∈ R, p i ≤ α * #R / (Fintype.card ι * ENNReal.ofReal (harmonic (Fintype.card ι))) := by
  rw [isSelfConsistent_iff]
  refine forall₂_congr fun i hi ↦ ?_
  rw [← div_le_mul_byCalibrator_iff (card_pos.2 ⟨i, hi⟩) (card_le_univ R) hα₀ hα,
    ENNReal.div_le_iff (Nat.cast_ne_zero.2 (card_ne_zero_of_mem hi)) (by finiteness),
    mul_right_comm]

/-- The compliant sets of the Benjamini–Yekutieli procedure at level `α ∉ {0, ∞}` are those of the
Benjamini–Hochberg procedure at level `α / ℓ_K`, the self-consistent sets of the inverse
p-values. -/
lemma isSelfConsistent_byCalibrator_iff_inv (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    IsSelfConsistent (fun i ↦ byCalibrator (Fintype.card ι) α (p i)) α R ↔
      IsSelfConsistent (fun i ↦ (p i)⁻¹) (α / ENNReal.ofReal (harmonic (Fintype.card ι))) R := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have hK : Fintype.card ι ≠ 0 := have := Nonempty.intro i₀; Fintype.card_ne_zero
  have hK₀ : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hK
  have hℓ := ENNReal.ofReal_harmonic_ne_zero hK
  rw [isSelfConsistent_byCalibrator_iff hα₀ hα, isSelfConsistent_inv_iff
    (ENNReal.div_ne_zero.2 ⟨hα₀, by finiteness⟩) (ENNReal.div_ne_top hα hℓ)]
  refine forall₂_congr fun i _ ↦ ?_
  rw [mul_comm (Fintype.card ι : ℝ≥0∞) (p i), ← ENNReal.le_div_iff_mul_le (Or.inl hK₀)
    (Or.inl (by finiteness))]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl hK₀) (Or.inl (by finiteness))]
  ring_nf

/-- **The Benjamini–Yekutieli procedure is e-BH of the calibrated p-values** [RW,
Proposition 9.16 (ii)]: at a level `α ∉ {0, ∞}`, it is also e-BH of the inverse p-values, the
Benjamini–Hochberg procedure, at level `α / ℓ_K`. -/
lemma eBH_byCalibrator_eq (p : ι → ℝ≥0∞) (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    eBH (fun i ↦ byCalibrator (Fintype.card ι) α (p i)) α =
      eBH (fun i ↦ (p i)⁻¹) (α / ENNReal.ofReal (harmonic (Fintype.card ι))) := by
  ext i
  simp only [mem_eBH_iff_exists, isSelfConsistent_byCalibrator_iff_inv hα₀ hα]

/-- **The false discovery rate of the Benjamini–Yekutieli procedure** [BY01, Theorem 1.3]: for
p-variables `p i` for the hypotheses, with no assumption on their dependence, the
Benjamini–Hochberg procedure at level `α / ℓ_K`, written as e-BH of the inverse p-values, has false
discovery rate at most `α * #N / K` under every measure `P`, with `N` the true nulls of `P` and `K`
the number of hypotheses. -/
theorem lintegral_fdp_eBH_inv_div_harmonic_le [DecidableEq ι] {H : ι → Set (Measure Ω)}
    {p : ι → Ω → ℝ≥0∞} (hp : ∀ i, IsPVar (p i) (H i)) (α : ℝ≥0∞) (P : Measure Ω) :
    ∫⁻ ω, fdp (trueNulls H P)
        (eBH (fun i ↦ (p i ω)⁻¹) (α / ENNReal.ofReal (harmonic (Fintype.card ι)))) ∂P ≤
      α * #(trueNulls H P) / Fintype.card ι := by
  rcases eq_or_ne α 0 with rfl | hα₀
  · simp
  rcases (trueNulls H P).eq_empty_or_nonempty with hN | hN
  · simp [hN]
  rcases eq_or_ne α ∞ with rfl | hα
  · refine le_top.trans_eq ?_
    rw [ENNReal.top_mul (Nat.cast_ne_zero.2 hN.card_ne_zero),
      ENNReal.top_div_of_ne_top (by finiteness)]
  simp_rw [← eBH_byCalibrator_eq _ hα₀ hα]
  exact lintegral_fdp_eBH_le_of_isEVar (fun i ↦ (hp i).isEVar_byCalibrator_comp _ α) α P

end Procedure

end ProbabilityTheory
