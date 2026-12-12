/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import DeHeide2026Dynamic.ForLMLExplore.EValues.MultipleTesting.BenjaminiYekutieli
public import LMLExplore.EValues.EProcess.SequentialTest
public import LMLExplore.EValues.MultipleTesting.ClosedEBH
public import LMLExplore.EValues.MultipleTesting.DynamicEClosure
import DeHeide2026Dynamic.ForLMLExplore.EValues.MultipleTesting.DynamicEClosure
import DeHeide2026Dynamic.ForLMLExplore.NumberTheory.Harmonic.Basic
import LMLExplore.Basic.ENNReal.Inv
import LMLExplore.EValues.MultipleTesting.OnlineEBH
import LMLExplore.EValues.MultipleTesting.Simes
import LMLExplore.NumberTheory.Harmonic.Basic

/-!
# Closed BY

Hypotheses are indexed by a type `ι`, with p-variables `p i` for the nulls
`H i : Set (Measure Ω)`, under arbitrary dependence. A calibrator `q k` for each number `k` of
hypotheses gives the **calibrated mean collection** (`ProbabilityTheory.calibratedECollection q p`)
`S ↦ ∑ i ∈ S, q #S (p i) / #S`, whose calibrator depends on the size of `S`. The statistic of a set
`S` is an e-variable for the intersection of the nulls of `S`, so that for finitely many hypotheses
the collection is an e-collection.

The closed Benjamini–Yekutieli procedure, or **closed BY**, at level `α` is the e-closure, for the
false discovery proportion, of this collection for the Benjamini–Yekutieli calibrators
`ProbabilityTheory.byCalibrator k α` (`ProbabilityTheory.closedBYECollection α p`). It controls the
false discovery rate at level `α` simultaneously over its members, under arbitrary dependence; it
contains every set `R` with `p i ≤ α * #R / (K * ℓ_K)` for `i ∈ R`, hence the rejection set of the
Benjamini–Yekutieli procedure; and for two hypotheses or more it contains a strictly larger set for
some p-values [XSF+26, Theorem 28].

For p-processes in a common filtration, the same means at every time form a dynamic intersection
e-process collection [dH26, §6.3 and Appendix B.4]. When the p-processes are nonincreasing, such as
the running infima of any p-processes, the collection is nondecreasing in time: closed BY at every
time is then setwise persistent, and controls the supremum over time of the false discovery
proportion.

## Main definitions

* `ProbabilityTheory.calibratedECollection q p`: the means of the p-variables calibrated by the
  calibrator of the size of the set.
* `ProbabilityTheory.closedBYECollection α p`: the e-collection of closed BY.

## Main statements

* `ProbabilityTheory.isECollection_calibratedECollection`: the calibrated means form an
  e-collection.
* `ProbabilityTheory.isEVar_closedBYECollection`: the statistics of closed BY are e-variables for
  the intersection nulls [XSF+26, Lemma 27].
* `ProbabilityTheory.lintegral_biSup_eClosure_closedBYECollection_le`: closed BY controls the false
  discovery rate simultaneously over its members.
* `ProbabilityTheory.mem_eClosure_closedBYECollection`,
  `ProbabilityTheory.eBH_inv_div_harmonic_mem_eClosure_closedBYECollection`: closed BY contains the
  compliant sets and the rejection set of the Benjamini–Yekutieli procedure, and
  `ProbabilityTheory.exists_univ_mem_eClosure_closedBYECollection`: it can reject more
  [XSF+26, Theorem 28].
* `ProbabilityTheory.isDynamicECollection_calibratedECollection`,
  `ProbabilityTheory.monotone_calibratedECollection`: the calibrated means of p-processes form a
  dynamic intersection e-process collection, nondecreasing in time for nonincreasing p-processes.
* `ProbabilityTheory.controlsSupLoss_closedBYECollection`,
  `ProbabilityTheory.monotone_dynamicEClosure_closedBYECollection`: closed BY of nonincreasing
  p-processes controls the supremum over time of the false discovery proportion and is setwise
  persistent [dH26, §6.3]; `ProbabilityTheory.controlsSupLoss_closedBYECollection_iInf` is the case
  of the running infima of any p-processes.

## References

* [XSF+26] Z. Xu, A. Solari, L. Fischer, R. de Heide, A. Ramdas and J. Goeman, *Bringing closure
  to false discovery rate control: a general principle for multiple testing*,
  arXiv:2509.02517v3.
* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {q : ℕ → ℝ≥0∞ → ℝ≥0∞} {H : ι → Set (Measure Ω)}
  {α : ℝ≥0∞}

/-! ### Calibrators that depend on the size of the set -/

section Calibrated

variable {p : ι → Ω → ℝ≥0∞}

/-- The **calibrated mean collection** of statistics `p i` for calibrators `q k` indexed by the
number `k` of hypotheses: the statistic of a set `S` is the mean `∑ i ∈ S, q #S (p i) / #S`, with
the calibrator of the size of `S`. The statistic of the empty set is `0`. -/
noncomputable def calibratedECollection (q : ℕ → ℝ≥0∞ → ℝ≥0∞) (p : ι → Ω → ℝ≥0∞) (S : Finset ι) :
    Ω → ℝ≥0∞ :=
  meanECollection (fun i ω ↦ q #S (p i ω)) S

lemma calibratedECollection_def (q : ℕ → ℝ≥0∞ → ℝ≥0∞) (p : ι → Ω → ℝ≥0∞) (S : Finset ι) :
    calibratedECollection q p S = meanECollection (fun i ω ↦ q #S (p i ω)) S := (rfl)

lemma calibratedECollection_apply (q : ℕ → ℝ≥0∞ → ℝ≥0∞) (p : ι → Ω → ℝ≥0∞) (S : Finset ι)
    (ω : Ω) : calibratedECollection q p S ω = (∑ i ∈ S, q #S (p i ω)) / #S := by
  rw [calibratedECollection_def, meanECollection_def]

@[simp]
lemma calibratedECollection_empty (q : ℕ → ℝ≥0∞ → ℝ≥0∞) (p : ι → Ω → ℝ≥0∞) :
    calibratedECollection q p ∅ = 0 := by
  simp [calibratedECollection_def]

/-- The calibrated mean of p-variables is an e-variable for the intersection of the nulls of the
set, under arbitrary dependence. -/
lemma isEVar_calibratedECollection {S : Finset ι} (hq : IsPToECalibrator (q #S))
    (hH : ∀ i ∈ S, ∀ P ∈ H i, P Set.univ ≤ 1) (hp : ∀ i ∈ S, IsPVar (p i) (H i)) :
    IsEVar (calibratedECollection q p S) (⋂ i ∈ S, H i) :=
  isEVar_meanECollection fun i hi ↦ hq.isEVar_comp (hH i hi) (hp i hi)

/-- **The calibrated means of p-variables form an e-collection** under arbitrary dependence, for
any family of calibrators indexed by the size of the set. For the Benjamini–Yekutieli calibrators,
this is [XSF+26, Lemma 27]. -/
lemma isECollection_calibratedECollection [Fintype ι] (hq : ∀ k, IsPToECalibrator (q k))
    (hp : ∀ i, IsPVar (p i) (H i)) : IsECollection (calibratedECollection q p) H where
  measurable S := measurable_meanECollection
    (fun i ↦ (hq #S).measurable.comp (hp i).measurable) S
  apply_empty := calibratedECollection_empty q p
  lintegral_le_one P _ :=
    -- The p-variables of the true nulls of `P` are p-variables for `{P}`.
    (isEVar_calibratedECollection (H := fun _ ↦ {P}) (hq _) (by simp) fun i hi ↦
      (hp i).anti_set (Set.singleton_subset_iff.2 (mem_trueNulls.1 hi))).lintegral_le_one (by simp)

end Calibrated

/-! ### P-processes -/

section PProcess

variable {ℱ : Filtration ℕ mΩ} {p : ι → ℕ → Ω → ℝ≥0∞}

/-- **The calibrated means of p-processes form a dynamic intersection e-process collection**, for
p-processes in a common filtration under arbitrary dependence, and any family of calibrators
indexed by the size of the set [dH26, Appendix B.4]. -/
lemma isDynamicECollection_calibratedECollection (hq : ∀ k, IsPToECalibrator (q k))
    (hp : ∀ i, IsPProcess (p i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i}) :
    IsDynamicECollection (fun S t ↦ calibratedECollection q (p · t) S) H ℱ := by
  refine .of_isProbabilityMeasure ⟨fun S _ ↦ ?_⟩
  refine (isEProcess_meanECollection (S := S) fun i _ ↦ (hp i).isEProcess_comp (hq #S)
    fun P hP ↦ ?_).anti_set fun _ hP ↦ Set.mem_iInter₂.2 hP.2
  have := hP.1
  exact prob_le_one

/-- For nonincreasing processes and calibrators, the calibrated means are nondecreasing in time. -/
lemma monotone_calibratedECollection (hq : ∀ k, Antitone (q k)) (hp : ∀ i, Antitone (p i))
    (S : Finset ι) : Monotone fun t ↦ calibratedECollection q (p · t) S := fun s t hst ω ↦ by
  simp only [calibratedECollection_apply]
  gcongr with i
  exact hq _ (hp i hst ω)

end PProcess

/-! ### Closed BY -/

section ClosedBY

variable {p : ι → Ω → ℝ≥0∞} {ω : Ω} {R : Finset ι}

/-- The **e-collection of closed BY** at level `α` [XSF+26, (13)]: the means of the statistics
`p i` calibrated by the Benjamini–Yekutieli calibrator of the size of the set. Closed BY is its
e-closure for the false discovery proportion at level `α`. -/
noncomputable def closedBYECollection (α : ℝ≥0∞) (p : ι → Ω → ℝ≥0∞) : Finset ι → Ω → ℝ≥0∞ :=
  calibratedECollection (fun k ↦ byCalibrator k α) p

lemma closedBYECollection_def (α : ℝ≥0∞) (p : ι → Ω → ℝ≥0∞) :
    closedBYECollection α p = calibratedECollection (fun k ↦ byCalibrator k α) p := (rfl)

lemma closedBYECollection_apply (α : ℝ≥0∞) (p : ι → Ω → ℝ≥0∞) (S : Finset ι) (ω : Ω) :
    closedBYECollection α p S ω = (∑ i ∈ S, byCalibrator #S α (p i ω)) / #S := by
  rw [closedBYECollection_def, calibratedECollection_apply]

/-- **The statistics of closed BY are e-variables** for the intersection nulls, at every level and
for all nulls of measures [XSF+26, Lemma 27]. -/
lemma isEVar_closedBYECollection {S : Finset ι} (hp : ∀ i ∈ S, IsPVar (p i) (H i)) (α : ℝ≥0∞) :
    IsEVar (closedBYECollection α p S) (⋂ i ∈ S, H i) := by
  rw [closedBYECollection_def, calibratedECollection_def]
  exact isEVar_meanECollection fun i hi ↦ (hp i hi).isEVar_byCalibrator_comp #S α

/-- The statistics of closed BY form an e-collection, under arbitrary dependence. -/
lemma isECollection_closedBYECollection [Fintype ι] (hp : ∀ i, IsPVar (p i) (H i)) (α : ℝ≥0∞) :
    IsECollection (closedBYECollection α p) H :=
  .of_isEVar (fun _ _ ↦ isEVar_closedBYECollection (fun i _ ↦ hp i) α)
    (by rw [closedBYECollection_def, calibratedECollection_empty])

/-- **Closed BY controls the false discovery rate** at level `α`, simultaneously over its members
and under arbitrary dependence of the p-variables [XSF+26, Theorem 28]. -/
theorem lintegral_biSup_eClosure_closedBYECollection_le [Fintype ι] [DecidableEq ι]
    (hp : ∀ i, IsPVar (p i) (H i)) (α : ℝ≥0∞) (P : Measure Ω) [IsProbabilityMeasure P] :
    ∫⁻ ω, ⨆ R ∈ eClosure fdp α (closedBYECollection α p) ω, fdp (trueNulls H P) R ∂P ≤ α :=
  (isECollection_closedBYECollection hp α).lintegral_biSup_eClosure_le fdp α P

/-- **The thresholds of the Benjamini–Yekutieli procedure among fewer hypotheses**: the threshold
of `r` rejections among `K ≥ r` hypotheses is at most that of `min r s` rejections among `s ≤ K`
hypotheses. -/
private lemma mul_div_mul_harmonic_le {r s K : ℕ} (hs : s ≠ 0) (hsK : s ≤ K) (hrK : r ≤ K)
    (α : ℝ≥0∞) : α * r / (K * ENNReal.ofReal (harmonic K)) ≤
      α * (min r s : ℕ) / (s * ENNReal.ofReal (harmonic s)) := by
  have hℓ : ENNReal.ofReal (harmonic s) ≤ ENNReal.ofReal (harmonic K) :=
    ENNReal.ofReal_le_ofReal (Rat.cast_le.2 (harmonic_mono hsK))
  rcases le_total r s with hrs | hrs
  · rw [min_eq_left hrs]
    gcongr
  · -- `α * r / (K * ℓ_K) ≤ α / ℓ_K ≤ α / ℓ_s = α * s / (s * ℓ_s)`
    have hcancel {k : ℕ} (hk : k ≠ 0) :
        α * k / (k * ENNReal.ofReal (harmonic k)) = α / ENNReal.ofReal (harmonic k) := by
      rw [mul_comm (k : ℝ≥0∞),
        ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hk) (by finiteness)]
    rw [min_eq_right hrs, hcancel hs]
    calc α * r / (K * ENNReal.ofReal (harmonic K))
        ≤ α * K / (K * ENNReal.ofReal (harmonic K)) := by gcongr
      _ = α / ENNReal.ofReal (harmonic K) := hcancel (by omega)
      _ ≤ α / ENNReal.ofReal (harmonic s) := by gcongr

/-- **The compliant sets of the Benjamini–Yekutieli procedure belong to closed BY**, at a level
`α ∉ {0, ∞}`: every set `R` with `p i ≤ α * #R / (K * ℓ_K)` for every `i ∈ R`, with `K` the number
of hypotheses [XSF+26, proof of Theorem 28]. -/
lemma mem_eClosure_closedBYECollection [Fintype ι] [DecidableEq ι] (hα₀ : α ≠ 0) (hα : α ≠ ∞)
    (hR : ∀ i ∈ R, p i ω ≤
      α * #R / (Fintype.card ι * ENNReal.ofReal (harmonic (Fintype.card ι)))) :
    R ∈ eClosure fdp α (closedBYECollection α p) ω := by
  refine mem_eClosure.2 fun S ↦ ?_
  rw [closedBYECollection_apply, ← mul_div_assoc, mul_sum, ENNReal.sum_div]
  refine fdp_le_sum_of_forall_inv_card_le fun i hi ↦ ?_
  obtain ⟨hiR, hiS⟩ := mem_inter.1 hi
  have hR₀ : 0 < #R := card_pos.2 ⟨i, hiR⟩
  have hS₀ : 0 < #S := card_pos.2 ⟨i, hiS⟩
  -- The p-value is below the threshold of `min #R #S` rejections among the `#S` hypotheses of `S`,
  -- so that its calibrated value is at least `#S / (α * min #R #S)`.
  have hmin : 1 ≤ min #R #S := le_min hR₀ hS₀
  have hcal : (#S : ℝ≥0∞) / (min #R #S : ℕ) ≤ α * byCalibrator #S α (p i ω) :=
    (div_le_mul_byCalibrator_iff hmin (min_le_right _ _) hα₀ hα).2 <| (hR i hiR).trans <|
      mul_div_mul_harmonic_le hS₀.ne' (card_le_univ S) (card_le_univ R) α
  rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.2 hS₀.ne')) (Or.inl (by finiteness)),
    ← ENNReal.div_eq_inv_mul]
  exact (ENNReal.div_le_div_left (Nat.cast_le.2 (min_le_left _ _)) _).trans hcal

/-- **The rejection set of the Benjamini–Yekutieli procedure belongs to closed BY**, at a level
`α ∉ {0, ∞}` [XSF+26, Theorem 28]. The procedure is written as e-BH of the inverse p-values at
level `α / ℓ_K`. -/
lemma eBH_inv_div_harmonic_mem_eClosure_closedBYECollection [Fintype ι] [DecidableEq ι]
    (hα₀ : α ≠ 0) (hα : α ≠ ∞) (p : ι → Ω → ℝ≥0∞) (ω : Ω) :
    eBH (fun i ↦ (p i ω)⁻¹) (α / ENNReal.ofReal (harmonic (Fintype.card ι))) ∈
      eClosure fdp α (closedBYECollection α p) ω := by
  rw [← eBH_byCalibrator_eq _ hα₀ hα]
  exact mem_eClosure_closedBYECollection hα₀ hα <|
    (isSelfConsistent_byCalibrator_iff hα₀ hα).1 isSelfConsistent_eBH

/-- When every p-value but that of `i₁` vanishes, and that of `i₁` is at most `α`, closed BY can
reject all the hypotheses. -/
private lemma univ_mem_eClosure_closedBYECollection [Fintype ι] [DecidableEq ι] (hα₀ : α ≠ 0)
    (hα : α ≠ ∞) {i₁ : ι} (h : ∀ i ≠ i₁, p i ω = 0) (h₁ : p i₁ ω ≤ α) :
    univ ∈ eClosure fdp α (closedBYECollection α p) ω := by
  refine mem_eClosure.2 fun S ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hS₀ : (#S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hS.card_ne_zero
  -- It is enough that some member of `S` has a calibrated value at least `#S / α`.
  suffices hi : ∃ i ∈ S, (#S : ℝ≥0∞) ≤ α * byCalibrator #S α (p i ω) by
    obtain ⟨i, hi, hle⟩ := hi
    refine (fdp_le_one S univ).trans ?_
    rw [closedBYECollection_apply, ← mul_div_assoc, ENNReal.one_le_div hS₀ (by finiteness)]
    refine hle.trans ?_
    gcongr
    exact single_le_sum (f := fun i ↦ byCalibrator #S α (p i ω)) (fun _ _ ↦ zero_le) hi
  by_cases hne : ∃ i ∈ S, i ≠ i₁
  · obtain ⟨i, hi, hne⟩ := hne
    refine ⟨i, hi, ?_⟩
    rw [h i hne, byCalibrator_apply_zero _ hα₀, ENNReal.mul_div_cancel hα₀ hα]
  · push Not at hne
    obtain ⟨i, hi⟩ := hS
    obtain rfl := hne i hi
    have hcard : #S = 1 := card_eq_one.2 ⟨i, eq_singleton_iff_unique_mem.2 ⟨hi, hne⟩⟩
    refine ⟨i, hi, ?_⟩
    simp [hcard, byCalibrator_one_left hα₀ hα, h₁, ENNReal.mul_inv_cancel hα₀ hα]

/-- **Closed BY improves the Benjamini–Yekutieli procedure strictly** [XSF+26, Theorem 28]: for at
least two hypotheses and a level `α ∉ {0, ∞}`, some p-values make the Benjamini–Yekutieli
procedure reject every hypothesis but `i₁`, while the set of all hypotheses belongs to closed
BY. -/
theorem exists_univ_mem_eClosure_closedBYECollection [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (hα₀ : α ≠ 0) (hα : α ≠ ∞) (i₁ : ι) :
    ∃ x : ι → ℝ≥0∞, eBH (fun i ↦ (x i)⁻¹) (α / ENNReal.ofReal (harmonic (Fintype.card ι))) =
        univ.erase i₁ ∧
      ∀ ω : Ω, univ ∈ eClosure fdp α (closedBYECollection α fun i _ ↦ x i) ω := by
  -- The p-values are `α` at `i₁` and `0` elsewhere.
  refine ⟨Pi.single i₁ α, ?_, fun ω ↦
    univ_mem_eClosure_closedBYECollection hα₀ hα (i₁ := i₁) (fun i hi ↦ by simp [hi]) (by simp)⟩
  have hK : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have hK₀ : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hK
  have hℓ : 1 < ENNReal.ofReal (harmonic (Fintype.card ι)) := by
    rw [ENNReal.one_lt_ofReal]
    exact_mod_cast one_lt_harmonic Fintype.one_lt_card
  rw [← eBH_byCalibrator_eq _ hα₀ hα]
  refine Subset.antisymm (fun i hi ↦ ?_) (IsSelfConsistent.subset_eBH ?_)
  · -- `i₁` is not rejected: its p-value `α` is above the largest threshold `α / ℓ_K`.
    refine mem_erase.2 ⟨?_, mem_univ i⟩
    rintro rfl
    have hle := (isSelfConsistent_byCalibrator_iff hα₀ hα).1 isSelfConsistent_eBH i hi
    rw [Pi.single_eq_same] at hle
    refine absurd hle (not_le.2 (ENNReal.div_lt_of_lt_mul ?_))
    refine ENNReal.mul_lt_mul_right hα₀ hα ?_
    refine (Nat.cast_le.2 (card_le_univ _)).trans_lt ?_
    simpa using ENNReal.mul_lt_mul_right hK₀ (by finiteness) hℓ
  · refine (isSelfConsistent_byCalibrator_iff hα₀ hα).2 fun i hi ↦ ?_
    simp [(mem_erase.1 hi).1]

end ClosedBY

/-! ### Persistent closed BY -/

section Persistent

variable {ℱ : Filtration ℕ mΩ} {p : ι → ℕ → Ω → ℝ≥0∞}

/-- The statistics of closed BY for p-processes in a common filtration form a dynamic intersection
e-process collection, at every level and under arbitrary dependence
[dH26, §6.3 and Appendix B.4]. -/
lemma isDynamicECollection_closedBYECollection
    (hp : ∀ i, IsPProcess (p i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i}) (α : ℝ≥0∞) :
    IsDynamicECollection (fun S t ↦ closedBYECollection α (p · t) S) H ℱ :=
  .of_isProbabilityMeasure ⟨fun S _ ↦ (isEProcess_meanECollection (S := S) fun i _ ↦
    (hp i).isEProcess_byCalibrator_comp #S α).anti_set fun _ hP ↦ Set.mem_iInter₂.2 hP.2⟩

/-- For nonincreasing p-values, the statistics of closed BY are nondecreasing in time. -/
lemma monotone_closedBYECollection (hp : ∀ i, Antitone (p i)) (α : ℝ≥0∞) (S : Finset ι) :
    Monotone fun t ↦ closedBYECollection α (p · t) S :=
  monotone_calibratedECollection (fun k ↦ antitone_byCalibrator k α) hp S

variable [Fintype ι] [DecidableEq ι]

/-- **Closed BY is setwise persistent** for nonincreasing p-values: every member of closed BY at a
time stays a member at every later time [dH26, §6.3]. -/
lemma monotone_dynamicEClosure_closedBYECollection (hp : ∀ i, Antitone (p i)) (α : ℝ≥0∞) :
    Monotone (dynamicEClosure fdp α (fun S t ↦ closedBYECollection α (p · t) S) fun _ ↦ univ) :=
  monotone_dynamicEClosure monotone_const fdp_empty_left (fun S R ↦ (fdp_inter_self S R).symm)
    ⟨fun _ _ _ ↦ by simp⟩ fun S _ ↦ monotone_closedBYECollection hp α S

/-- **Persistent closed BY** [dH26, §6.3]: for nonincreasing p-processes in a common filtration,
with no assumption on their dependence, closed BY at every time controls at level `α` the supremum
over time of the false discovery proportion, simultaneously over its members. -/
theorem controlsSupLoss_closedBYECollection (hanti : ∀ i, Antitone (p i))
    (hp : ∀ i, IsPProcess (p i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i}) (α : ℝ≥0∞) :
    ControlsSupLoss fdp α
      (dynamicEClosure fdp α (fun S t ↦ closedBYECollection α (p · t) S) fun _ ↦ univ) H
        fun _ ↦ univ :=
  controlsSupLoss_dynamicEClosure monotone_const fdp_empty_left
    (isDynamicECollection_closedBYECollection hp α) ⟨fun _ _ _ ↦ by simp⟩
    fun S _ ↦ monotone_closedBYECollection hanti α S

/-- **Closed BY of running infima** [dH26, §6.3]: for p-processes in a common filtration, with no
assumption on their dependence nor on their monotonicity, closed BY of their running infima
`⨅ s ≤ t, p i s` controls at level `α` the supremum over time of the false discovery proportion,
simultaneously over its members. -/
lemma controlsSupLoss_closedBYECollection_iInf
    (hp : ∀ i, IsPProcess (p i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i}) (α : ℝ≥0∞) :
    ControlsSupLoss fdp α
      (dynamicEClosure fdp α
        (fun S t ↦ closedBYECollection α (fun i ω ↦ ⨅ s ≤ t, p i s ω) S) fun _ ↦ univ) H
        fun _ ↦ univ :=
  controlsSupLoss_closedBYECollection (p := fun i t ω ↦ ⨅ s ≤ t, p i s ω)
    (fun _ _ _ htu _ ↦ biInf_mono fun _ hs ↦ le_trans hs htu) (fun i ↦ (hp i).iInf) α

end Persistent

end ProbabilityTheory
