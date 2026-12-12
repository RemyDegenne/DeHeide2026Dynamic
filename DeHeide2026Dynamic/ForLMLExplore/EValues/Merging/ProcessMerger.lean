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

**Merging e-processes.** An e-merging function (LMLExplore's `IsEMerging`) of the current values of
e-processes for one null of probability measures, in one filtration, is an e-process, whatever the
dependence of the processes (`ProbabilityTheory.IsEMerging.isEProcess_comp`). Conversely, a
function that merges e-processes on every filtered space is e-merging
(`ProbabilityTheory.isEMerging_iff_forall_isEProcess`): optional stopping does not change the class
of merging functions [dH26, Theorem 4.2]. A **pointwise e-process merger** is a measurable map
`F : (κ → ℝ≥0∞) → ℝ≥0∞` that turns every family of e-processes for a common null, in a common
filtration, into the e-process `t ↦ F (M · t)` [dH26, Definition 4.1]. It is quantified over all
filtered spaces in `Type`. The pointwise mergers are the e-merging functions
(`ProbabilityTheory.isProcessMerger_iff_isEMerging`). Admissibility compares mergers at the finite
points, as LMLExplore's `IsAdmissibleEMerging` does for e-merging functions.

**Neutral padding.** For hypotheses indexed by `ι`, a family of mergers `F S`, one for each finite
set `S` of hypotheses and acting on the coordinates of `S`, is **neutral-padding projective** when
adjoining coordinates equal to the neutral e-value `1` does not change it [dH26, Definition 4.4]:
`F S (padOne x) = F B x` for `B ⊆ S`, where `padOne x` extends `x : B → ℝ≥0∞` by `1`
[dH26, (4.4)]. The weighted certificate `1 + ∑ i ∈ S, w i (x i - 1)`, written
`(1 - ∑ i ∈ S, w i) + ∑ i ∈ S, w i * x i` (`ProbabilityTheory.weightedCertificate`), is the
projective family of global weights `w` [dH26, (4.11)]. By the characterization of the admissible
e-merging functions, these are the weighted certificates, up to their values at infinite arguments
(`ProbabilityTheory.isAdmissibleEMerging_iff_exists_weightedCertificate`).

## Main definitions

* `ProbabilityTheory.IsProcessMerger F`: `F` is a pointwise e-process merger.
* `ProbabilityTheory.padOne x`: the neutral padding of `x`.
* `ProbabilityTheory.IsProjectiveMergerFamily F`: a neutral-padding projective family of
  pointwise e-process mergers.
* `ProbabilityTheory.weightedCertificate w x S`: the weighted certificate.

## Main statements

* `ProbabilityTheory.IsEMerging.isEProcess_comp`,
  `ProbabilityTheory.isEMerging_iff_forall_isEProcess`: the e-merging functions are the functions
  that merge e-processes [dH26, Theorem 4.2].
* `ProbabilityTheory.isProcessMerger_iff_isEMerging`,
  `ProbabilityTheory.isAdmissible_isProcessMerger_iff_isAdmissibleEMerging`: the pointwise mergers
  and the admissible ones [dH26, Theorem 4.2].
* `ProbabilityTheory.weightedCertificate_eq_of_subset`,
  `ProbabilityTheory.weightedCertificate_padOne`: neutral coordinates do not change the weighted
  certificate, for weights of sum at most `1`.
* `ProbabilityTheory.isAdmissibleEMerging_iff_exists_weightedCertificate`: the admissible e-merging
  functions are the weighted certificates [Wan25, Theorem 1].

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
* [Wan25] R. Wang, *The only admissible way of merging arbitrary e-values*, Biometrika (2025),
  arXiv:2409.19888v2: Theorem 1.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Merging e-processes -/

section EProcess

universe u

/-- An e-variable that is measurable at time `0` gives a constant e-process. -/
lemma isEProcess_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {H : Set (Measure Ω)} {Y : Ω → ℝ≥0∞} (hY : IsEVar Y H) (hY₀ : Measurable[ℱ 0] Y) :
    IsEProcess (fun _ ↦ Y) ℱ H :=
  -- the stopped value of a process that is constant in time is, by definition, its value
  ⟨fun _ ↦ hY₀.mono (ℱ.mono zero_le) le_rfl, fun _ _ _ _ ↦ hY⟩

/-- **Merging e-processes under arbitrary dependence** [dH26, proof of Theorem 4.2]: an e-merging
function of the current values of e-processes for the same null of probability measures and the
same filtration is an e-process, with no assumption on the dependence of the processes. -/
lemma IsEMerging.isEProcess_comp {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {H : Set (Measure Ω)} {F : (ι → ℝ≥0∞) → ℝ≥0∞} (hF : IsEMerging F)
    (hH : ∀ P ∈ H, IsProbabilityMeasure P) {M : ι → ℕ → Ω → ℝ≥0∞}
    (hM : ∀ i, IsEProcess (M i) ℱ H) : IsEProcess (fun t ω ↦ F fun i ↦ M i t ω) ℱ H where
  adapted t :=
    -- `measurable_pi_iff` takes the σ-algebra as an instance, so `ℱ t` is installed as one
    letI := ℱ t
    hF.measurable.comp (measurable_pi_iff.2 fun i ↦ (hM i).adapted t)
  isEVar_stoppedValue_of_le _ hτ _ hτN :=
    hF.isEVar_comp hH fun i ↦ (hM i).isEVar_stoppedValue_of_le hτ hτN

/-- **Optional stopping does not change the merging functions** [dH26, Theorem 4.2]: a function is
e-merging exactly when it turns e-processes into an e-process, for every null of probability
measures and every filtration on every measurable space in the universe of `ι`. The forward
direction holds on measurable spaces in any universe
(`ProbabilityTheory.IsEMerging.isEProcess_comp`). -/
lemma isEMerging_iff_forall_isEProcess {ι : Type u} {F : (ι → ℝ≥0∞) → ℝ≥0∞} :
    IsEMerging F ↔ ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℕ mΩ)
      (H : Set (Measure Ω)), (∀ P ∈ H, IsProbabilityMeasure P) → ∀ M : ι → ℕ → Ω → ℝ≥0∞,
        (∀ i, IsEProcess (M i) ℱ H) → IsEProcess (fun t ω ↦ F fun i ↦ M i t ω) ℱ H := by
  refine ⟨fun hF Ω _ ℱ H hH M hM ↦ hF.isEProcess_comp hH hM, fun h ↦ ?_⟩
  -- e-variables are constant e-processes for the constant filtration
  exact isEMerging_iff_forall_isEVar.2 fun Ω _ H hH E hE ↦
    (h Ω (.const ℕ _ le_rfl) H hH (fun i _ ↦ E i) fun i ↦
      isEProcess_const (hE i) (hE i).measurable).isEVar 0

end EProcess

/-- A **pointwise e-process merger** [dH26, Definition 4.1]: a measurable `F` such that, for every
filtered space, every null of probability measures and every family `M` of e-processes for it in
the same filtration, `t ↦ F (M · t)` is an e-process. -/
def IsProcessMerger {κ : Type} (F : (κ → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  Measurable F ∧ ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℕ mΩ) (H : Set (Measure Ω)),
    (∀ P ∈ H, IsProbabilityMeasure P) → ∀ M : κ → ℕ → Ω → ℝ≥0∞,
      (∀ k, IsEProcess (M k) ℱ H) → IsEProcess (fun t ω ↦ F fun k ↦ M k t ω) ℱ H

section ProcessMerger

variable {κ : Type} {F : (κ → ℝ≥0∞) → ℝ≥0∞}

/-- The pointwise e-process mergers are the e-merging functions [dH26, Theorem 4.2]. -/
lemma isProcessMerger_iff_isEMerging : IsProcessMerger F ↔ IsEMerging F :=
  ⟨fun hF ↦ isEMerging_iff_forall_isEProcess.2 hF.2,
    fun hF ↦ ⟨hF.measurable, isEMerging_iff_forall_isEProcess.1 hF⟩⟩

alias ⟨IsProcessMerger.isEMerging, IsEMerging.isProcessMerger⟩ := isProcessMerger_iff_isEMerging

/-- The admissible pointwise e-process mergers, compared at the points with finite coordinates, are
the admissible e-merging functions [dH26, Theorem 4.2]. -/
lemma isAdmissible_isProcessMerger_iff_isAdmissibleEMerging [Finite κ] :
    IsAdmissible (𝓟 {x | ∀ k, x k ≠ ∞}) {G | IsProcessMerger G} F ↔ IsAdmissibleEMerging F := by
  have hrange : {x : κ → ℝ≥0∞ | ∀ k, x k ≠ ∞} =
      Set.range fun (e : κ → ℝ≥0) k ↦ (e k : ℝ≥0∞) := by
    ext x
    refine ⟨fun hx ↦ ⟨fun k ↦ (x k).toNNReal, funext fun k ↦ ENNReal.coe_toNNReal (hx k)⟩, ?_⟩
    rintro ⟨e, rfl⟩ k
    exact ENNReal.coe_ne_top
  simp only [isAdmissibleEMerging_iff_isAdmissible, hrange, isProcessMerger_iff_isEMerging]

end ProcessMerger

/-! ### Neutral padding -/

/-- The neutral padding [dH26, (4.4)]: `x : B → ℝ≥0∞` extended by the neutral e-value `1` to the
coordinates of `S` outside `B`. -/
def padOne {ι : Type*} [DecidableEq ι] {B S : Finset ι} (x : B → ℝ≥0∞) : S → ℝ≥0∞ :=
  fun j ↦ if h : (j : ι) ∈ B then x ⟨j, h⟩ else 1

section PadOne

variable {ι : Type*} [DecidableEq ι] {B S T : Finset ι}

lemma padOne_apply (x : B → ℝ≥0∞) (j : S) :
    padOne x j = if h : (j : ι) ∈ B then x ⟨j, h⟩ else 1 := rfl

lemma padOne_of_mem (x : B → ℝ≥0∞) {j : S} (hj : (j : ι) ∈ B) : padOne x j = x ⟨j, hj⟩ := by
  simp [padOne_apply, hj]

lemma padOne_of_notMem (x : B → ℝ≥0∞) {j : S} (hj : (j : ι) ∉ B) : padOne x j = 1 := by
  simp [padOne_apply, hj]

/-- Padding the values on `B` of a function that is `1` on `S` outside `B` gives its values on
`S`. -/
lemma padOne_restrict {x : ι → ℝ≥0∞} (hx : ∀ i ∈ S, i ∉ B → x i = 1) :
    (padOne fun i : B ↦ x i) = fun i : S ↦ x i := by
  ext j
  by_cases hj : (j : ι) ∈ B
  · rw [padOne_of_mem _ hj]
  · rw [padOne_of_notMem _ hj, hx j j.property hj]

/-- Padding in two steps is padding in one step. -/
lemma padOne_padOne (hBS : B ⊆ S) (x : B → ℝ≥0∞) :
    padOne (padOne x : S → ℝ≥0∞) = (padOne x : T → ℝ≥0∞) := by
  ext j
  by_cases hj : (j : ι) ∈ S
  · simp only [padOne_of_mem _ hj, padOne_apply]
  · rw [padOne_of_notMem _ hj, padOne_of_notMem _ fun h ↦ hj (hBS h)]

/-- The neutral padding of finite values is finite. -/
lemma padOne_ne_top {x : B → ℝ≥0∞} (hx : ∀ i, x i ≠ ∞) (j : S) : padOne x j ≠ ∞ := by
  by_cases hj : (j : ι) ∈ B
  · rw [padOne_of_mem _ hj]
    exact hx _
  · simp [padOne_of_notMem _ hj]

@[fun_prop]
lemma measurable_padOne : Measurable (padOne : (B → ℝ≥0∞) → S → ℝ≥0∞) := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  by_cases hj : (j : ι) ∈ B
  · simpa only [padOne_of_mem _ hj] using measurable_pi_apply _
  · simp only [padOne_of_notMem _ hj, measurable_const]

end PadOne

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

/-! ### Weighted certificates -/

/-- The weighted certificate `1 + ∑ i ∈ S, w i (x i - 1)` of global weights `w`, written
`(1 - ∑ i ∈ S, w i) + ∑ i ∈ S, w i * x i` [dH26, (4.11)]. -/
noncomputable def weightedCertificate {ι : Type*} (w : ι → ℝ≥0∞) (x : ι → ℝ≥0∞) (S : Finset ι) :
    ℝ≥0∞ :=
  (1 - ∑ i ∈ S, w i) + ∑ i ∈ S, w i * x i

section WeightedCertificate

variable {ι : Type*} {w x y : ι → ℝ≥0∞} {B S : Finset ι}

lemma weightedCertificate_def (w x : ι → ℝ≥0∞) (S : Finset ι) :
    weightedCertificate w x S = (1 - ∑ i ∈ S, w i) + ∑ i ∈ S, w i * x i := rfl

@[simp]
lemma weightedCertificate_empty (w x : ι → ℝ≥0∞) : weightedCertificate w x ∅ = 1 := by
  simp [weightedCertificate_def]

@[simp]
lemma weightedCertificate_singleton (w x : ι → ℝ≥0∞) (i : ι) :
    weightedCertificate w x {i} = (1 - w i) + w i * x i := by
  simp [weightedCertificate_def]

/-- The weighted certificate of a finite set is that of its coordinates. -/
lemma weightedCertificate_coe_univ (w x : ι → ℝ≥0∞) (S : Finset ι) :
    weightedCertificate (fun i : S ↦ w i) (fun i : S ↦ x i) Finset.univ =
      weightedCertificate w x S := by
  simp only [weightedCertificate_def, Finset.univ_eq_attach, Finset.sum_attach S w,
    Finset.sum_attach S fun i ↦ w i * x i]

/-- The weighted certificate is nondecreasing in the evidence. -/
lemma weightedCertificate_mono_right (hxy : ∀ i ∈ S, x i ≤ y i) :
    weightedCertificate w x S ≤ weightedCertificate w y S := by
  simp only [weightedCertificate_def]
  gcongr with i hi
  exact hxy i hi

/-- The weighted certificate is at least the weighted sum of the evidence. -/
lemma sum_mul_le_weightedCertificate (w x : ι → ℝ≥0∞) (S : Finset ι) :
    ∑ i ∈ S, w i * x i ≤ weightedCertificate w x S :=
  le_add_self

/-- **Neutral coordinates do not change the weighted certificate** [dH26, proof of Corollary 4.10]:
for weights of sum at most `1` on `S`, the certificates of `S` and of a subset `B` of `S` are equal
when the evidence is `1` on `S` outside `B`. -/
lemma weightedCertificate_eq_of_subset (hBS : B ⊆ S) (hw : ∑ i ∈ S, w i ≤ 1)
    (hx : ∀ i ∈ S, i ∉ B → x i = 1) : weightedCertificate w x S = weightedCertificate w x B := by
  classical
  have hsum : ∑ i ∈ S \ B, w i * x i = ∑ i ∈ S \ B, w i := Finset.sum_congr rfl fun i hi ↦ by
    rw [hx i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2, mul_one]
  rw [← Finset.sum_sdiff hBS] at hw
  rw [weightedCertificate_def, ← Finset.sum_sdiff hBS, ← Finset.sum_sdiff hBS, hsum, ← add_assoc,
    weightedCertificate_def, tsub_add_eq_tsub_tsub_swap, tsub_add_cancel_of_le]
  exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_add_self.trans hw)) hw

/-- The weighted certificate of evidence equal to `1` is `1`, for weights of sum at most `1`. -/
lemma weightedCertificate_eq_one (hw : ∑ i ∈ S, w i ≤ 1) (hx : ∀ i ∈ S, x i = 1) :
    weightedCertificate w x S = 1 := by
  rw [weightedCertificate_eq_of_subset (Finset.empty_subset S) hw fun i hi _ ↦ hx i hi,
    weightedCertificate_empty]

/-- Neutral padding does not change the weighted certificate of the coordinates of a finite set. -/
lemma weightedCertificate_padOne [DecidableEq ι] (hBS : B ⊆ S) (hw : ∑ i ∈ S, w i ≤ 1)
    (x : B → ℝ≥0∞) : weightedCertificate (fun i : S ↦ w i) (padOne x) Finset.univ =
      weightedCertificate (fun i : B ↦ w i) x Finset.univ := by
  -- extend `x` by `1` to all the indices
  set y : ι → ℝ≥0∞ := fun i ↦ if h : i ∈ B then x ⟨i, h⟩ else 1
  have hx : x = fun i : B ↦ y i := by ext i; simp [y]
  have hy (i : ι) (hi : i ∉ B) : y i = 1 := by simp [y, hi]
  rw [hx, padOne_restrict fun i _ hi ↦ hy i hi, weightedCertificate_coe_univ,
    weightedCertificate_coe_univ, weightedCertificate_eq_of_subset hBS hw fun i _ hi ↦ hy i hi]

/-- The weight of a coordinate is the excess over `1` of its weighted certificate at `2`
[dH26, (4.10)]. -/
lemma weightedCertificate_singleton_sub_one {i : ι} (hw : w i ≤ 1) (hx : x i = 2) :
    weightedCertificate w x {i} - 1 = w i := by
  rw [weightedCertificate_singleton, hx, mul_two, ← add_assoc, tsub_add_cancel_of_le hw,
    ENNReal.add_sub_cancel_left ENNReal.one_ne_top]

/-- The weight of a coordinate is the loss from `1` of its weighted certificate at `0`
[dH26, (4.10)]. -/
lemma one_sub_weightedCertificate_singleton {i : ι} (hw : w i ≤ 1) (hx : x i = 0) :
    1 - weightedCertificate w x {i} = w i := by
  rw [weightedCertificate_singleton, hx, mul_zero, add_zero,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top hw]

/-- **The admissible e-merging functions are the weighted certificates** [Wan25, Theorem 1]: a
function is an admissible e-merging function exactly when it is measurable and equal, at the
finite arguments, to the weighted certificate of weights with sum at most `1`. The weight
`1 - ∑ i, w i` is that of the constant `1`. -/
lemma isAdmissibleEMerging_iff_exists_weightedCertificate [Fintype ι] {F : (ι → ℝ≥0∞) → ℝ≥0∞} :
    IsAdmissibleEMerging F ↔ Measurable F ∧ ∃ w : ι → ℝ≥0∞, ∑ i, w i ≤ 1 ∧
      ∀ e : ι → ℝ≥0, F (fun i ↦ e i) = weightedCertificate w (fun i ↦ e i) Finset.univ := by
  rw [isAdmissibleEMerging_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w₀, w, hw, hF⟩
    have hw' : (w₀ : ℝ≥0∞) + ∑ i, (w i : ℝ≥0∞) = 1 := mod_cast hw
    refine ⟨fun i ↦ w i, hw' ▸ le_add_self, fun e ↦ ?_⟩
    rw [hF, weightedCertificate_def, ← hw', ENNReal.add_sub_cancel_right
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hw' ▸ le_add_self))]
  · rintro ⟨w, hw, hF⟩
    have hw_top (i : ι) : w i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ i)).trans hw)
    lift w to ι → ℝ≥0 using hw_top
    beta_reduce at hw
    have hw' : ∑ i, w i ≤ 1 := mod_cast hw
    refine ⟨1 - ∑ i, w i, w, tsub_add_cancel_of_le hw', fun e ↦ ?_⟩
    rw [hF, weightedCertificate_def, ENNReal.coe_sub, ENNReal.coe_one, ENNReal.ofNNReal_finsetSum]

/-- The weighted certificate of weights with sum at most `1` is an admissible e-merging function
of the evidence. -/
lemma isAdmissibleEMerging_weightedCertificate [Fintype ι] (hw : ∑ i, w i ≤ 1) :
    IsAdmissibleEMerging fun x ↦ weightedCertificate w x Finset.univ :=
  isAdmissibleEMerging_iff_exists_weightedCertificate.2
    ⟨by simp only [weightedCertificate_def]; fun_prop, w, hw, fun _ ↦ rfl⟩

/-- For weights of sum at most `1` on a finite set `S`, the weighted certificate of `S` is an
admissible e-merging function of the evidence for the members of `S`. -/
lemma isAdmissibleEMerging_weightedCertificate_coe (hw : ∑ i ∈ S, w i ≤ 1) :
    IsAdmissibleEMerging fun x ↦ weightedCertificate (fun i : S ↦ w i) x Finset.univ :=
  isAdmissibleEMerging_weightedCertificate ((Finset.sum_coe_sort S w).trans_le hw)

end WeightedCertificate

end ProbabilityTheory
