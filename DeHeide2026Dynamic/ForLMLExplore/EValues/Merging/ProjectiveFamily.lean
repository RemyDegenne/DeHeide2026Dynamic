/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import DeHeide2026Dynamic.ForLMLExplore.EValues.Merging.ProcessMerger
public import DeHeide2026Dynamic.ForLMLExplore.EValues.MultipleTesting.ProjectiveCollection
public import LMLExplore.EValues.MultipleTesting.WeightedEBH

/-!
# Families of e-merging functions consistent under neutral padding

Hypotheses are indexed by a type `ι`, finite or not, and `F S : (S → ℝ≥0∞) → ℝ≥0∞` merges the
evidence for the hypotheses of the finite set `S`. The neutral padding `padOne x` extends
`x : B → ℝ≥0∞` by the neutral e-value `1` to the coordinates of `S` outside `B`.

**Rigidity** [dH26, Theorem 4.8]. If every `F S`, `S` nonempty, is an admissible e-merging
function, and padding never decreases the value of one coordinate, `F {i} x ≤ F S (padOne x)` for
`i ∈ S` and finite `x`, then `F` is the family of the weighted certificates
`(1 - ∑ i ∈ S, w i) + ∑ i ∈ S, w i * x i` of one family `w` of weights with `∑' i, w i ≤ 1`, at
the finite arguments. The weights are unique, and padding changes nothing. If every `F S` is
moreover symmetric, all the weights are equal [dH26, Corollary 4.13], so `F` is the constant `1`
for infinitely many hypotheses. [dH26] assumes that padding never decreases the value for any two
nonempty finite sets `B ⊆ S`; singletons `B` suffice.

**Collections** [dH26, Proposition 4.7, Corollary 4.10]. For e-processes `M i` for the
hypotheses, in one filtration and with no assumption on their dependence, the merged processes
`F S (M · t)` form a dynamic intersection e-process collection, which is projectively consistent
when the `M i` are `1` before the arrival of their hypothesis and padding does not change `F`.
For the weighted certificates, the dynamic e-closure contains the self-consistent sets of online
e-BH.

## Main statements

* `ProbabilityTheory.existsUnique_weight_of_le_padOne`: cross-horizon rigidity
  [dH26, Theorem 4.8].
* `ProbabilityTheory.padOne_eq_of_eq_weightedCertificate`: neutral padding does not change a family
  of weighted certificates.
* `ProbabilityTheory.exists_const_weight_of_symmetric`,
  `ProbabilityTheory.eq_one_of_symmetric_of_infinite`: the symmetric case [dH26, Corollary 4.13].
* `ProbabilityTheory.isDynamicECollection_of_isEMerging`,
  `ProbabilityTheory.isProjective_of_padOne_eq`: the collections of merged e-processes
  [dH26, Proposition 4.7].
* `ProbabilityTheory.isDynamicECollection_weightedCertificate`,
  `ProbabilityTheory.isProjective_weightedCertificate`: the collection of the weighted certificates
  [dH26, Corollary 4.10].
* `ProbabilityTheory.IsWeightedSelfConsistent.mem_dynamicEClosure_weightedCertificate`: its dynamic
  e-closure contains the weighted self-consistent sets of arrived hypotheses.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} [DecidableEq ι] {F : (S : Finset ι) → (S → ℝ≥0∞) → ℝ≥0∞}

/-! ### Rigidity -/

section Rigidity

/-- If the one-coordinate certificate of weight `a ≤ 1` is at most that of weight `b ≤ 1` at every
finite argument, the two weights are equal. -/
private lemma eq_of_forall_one_sub_add_mul_le {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : ∀ x : ℝ≥0, (1 - a) + a * x ≤ (1 - b) + b * x) : a = b := by
  refine le_antisymm ?_ ?_
  · -- at `2`, the certificates are `1 + a` and `1 + b`
    have h2 := h 2
    simp only [ENNReal.coe_ofNat, mul_two, ← add_assoc, tsub_add_cancel_of_le, ha, hb] at h2
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h2
  · -- at `0`, the certificates are `1 - a` and `1 - b`
    have h0 := h 0
    simp only [ENNReal.coe_zero, mul_zero, add_zero] at h0
    exact (ENNReal.sub_le_sub_iff_left hb ENNReal.one_ne_top).1 h0

/-- A function equal to a weighted certificate at the arguments in `ℝ≥0` is equal to it at the
arguments of `ℝ≥0∞` with no infinite coordinate. -/
private lemma eq_weightedCertificate_of_ne_top {κ : Type*} [Fintype κ] {G : (κ → ℝ≥0∞) → ℝ≥0∞}
    {v : κ → ℝ≥0∞} (hG : ∀ x : κ → ℝ≥0, G (fun k ↦ x k) = weightedCertificate v (fun k ↦ x k) univ)
    {x : κ → ℝ≥0∞} (hx : ∀ k, x k ≠ ∞) : G x = weightedCertificate v x univ := by
  lift x to κ → ℝ≥0 using hx
  exact hG x

variable {w : ι → ℝ≥0∞}

omit [DecidableEq ι] in
/-- If `F {i}` is the weighted certificate of the weight `w i` at finite arguments, this weight is
the excess over `1` of `F {i}` at `2` [dH26, (4.10)]. -/
lemma apply_two_sub_one_eq_weight {i : ι} (hF : ∀ x : ({i} : Finset ι) → ℝ≥0,
      F {i} (fun j ↦ x j) = weightedCertificate (fun j : ({i} : Finset ι) ↦ w j) (fun j ↦ x j) univ)
    (hw : w i ≤ 1) : F {i} (fun _ ↦ 2) - 1 = w i := by
  have h := hF fun _ ↦ 2
  rw [weightedCertificate_coe_univ w (fun _ ↦ ((2 : ℝ≥0) : ℝ≥0∞)) {i}] at h
  rw [← weightedCertificate_singleton_sub_one (x := fun _ ↦ ((2 : ℝ≥0) : ℝ≥0∞)) hw (by simp), ← h]
  simp

omit [DecidableEq ι] in
/-- If `F {i}` is the weighted certificate of the weight `w i` at finite arguments, this weight is
the loss from `1` of `F {i}` at `0` [dH26, (4.10)]. -/
lemma one_sub_apply_zero_eq_weight {i : ι} (hF : ∀ x : ({i} : Finset ι) → ℝ≥0,
      F {i} (fun j ↦ x j) = weightedCertificate (fun j : ({i} : Finset ι) ↦ w j) (fun j ↦ x j) univ)
    (hw : w i ≤ 1) : 1 - F {i} (fun _ ↦ 0) = w i := by
  have h := hF fun _ ↦ 0
  rw [weightedCertificate_coe_univ w (fun _ ↦ ((0 : ℝ≥0) : ℝ≥0∞)) {i}] at h
  rw [← one_sub_weightedCertificate_singleton (x := fun _ ↦ ((0 : ℝ≥0) : ℝ≥0∞)) hw (by simp), ← h]
  simp

/-- **Cross-horizon rigidity of admissible e-merging functions** [dH26, Theorem 4.8]: if every
`F S`, `S` nonempty, is an admissible e-merging function, and padding one coordinate with the
neutral e-value `1` never decreases its merged value at finite arguments, there is a unique family
`w` of weights with `∑' i, w i ≤ 1` such that every `F S`, `S` nonempty, is the weighted certificate
of the weights `w i`, `i ∈ S`, at finite arguments. -/
theorem existsUnique_weight_of_le_padOne
    (hadm : ∀ S : Finset ι, S.Nonempty → IsAdmissibleEMerging (F S))
    (hcoh : ∀ S : Finset ι, ∀ i ∈ S, ∀ x : ℝ≥0,
      F {i} (fun _ ↦ x) ≤ F S (padOne fun _ : ({i} : Finset ι) ↦ (x : ℝ≥0∞))) :
    ∃! w : ι → ℝ≥0∞, ∑' i, w i ≤ 1 ∧ ∀ S : Finset ι, S.Nonempty → ∀ x : S → ℝ≥0,
      F S (fun i ↦ x i) = weightedCertificate (fun i : S ↦ w i) (fun i ↦ x i) univ := by
  -- every `F S` is the weighted certificate of weights `v S` that depend on `S`
  choose v hv hF using fun (S : Finset ι) (hS : S.Nonempty) ↦
    (isAdmissibleEMerging_iff_exists_weightedCertificate.1 (hadm S hS)).2
  have hv1 (S : Finset ι) (hS : S.Nonempty) (i : S) : v S hS i ≤ 1 :=
    (single_le_sum_of_canonicallyOrdered (mem_univ i)).trans (hv S hS)
  -- the weight of `i` in `S` is read by padding the coordinate `i`
  have hpad (S : Finset ι) (hS : S.Nonempty) (i : S) (x : ℝ≥0) :
      F S (padOne fun _ : ({(i : ι)} : Finset ι) ↦ (x : ℝ≥0∞)) =
        (1 - v S hS i) + v S hS i * x := by
    rw [eq_weightedCertificate_of_ne_top (hF S hS) (padOne_ne_top fun _ ↦ ENNReal.coe_ne_top),
      weightedCertificate_eq_of_subset (subset_univ {i}) (hv S hS) fun j _ hj ↦
        padOne_of_notMem _ fun h ↦ hj (mem_singleton.2 (Subtype.ext (mem_singleton.1 h))),
      weightedCertificate_singleton, padOne_of_mem _ (mem_singleton_self (i : ι))]
  -- hence it does not depend on `S`
  set w : ι → ℝ≥0∞ := fun i ↦ v {i} (singleton_nonempty i) ⟨i, mem_singleton_self i⟩
  have hvw (S : Finset ι) (hS : S.Nonempty) (i : S) : v S hS i = w i := by
    refine (eq_of_forall_one_sub_add_mul_le (hv1 _ _ _) (hv1 _ _ _) fun x ↦ ?_).symm
    rw [← hpad S hS i, ← hpad {(i : ι)} (singleton_nonempty _) ⟨i, mem_singleton_self _⟩]
    convert hcoh S i i.property x using 2
    ext j
    exact padOne_of_mem _ j.property
  have hw : ∑' i, w i ≤ 1 := CompleteLattice.summable.tsum_le_of_sum_le fun S ↦ by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    · rw [← sum_coe_sort S w]
      simpa only [hvw S hS] using hv S hS
  have hFw (S : Finset ι) (hS : S.Nonempty) (x : S → ℝ≥0) :
      F S (fun i ↦ x i) = weightedCertificate (fun i : S ↦ w i) (fun i ↦ x i) univ := by
    rw [hF S hS, funext (hvw S hS)]
  -- the weights are read from the singletons
  refine ⟨w, ⟨hw, hFw⟩, fun w' ⟨hw', hFw'⟩ ↦ funext fun i ↦ ?_⟩
  rw [← one_sub_apply_zero_eq_weight (hFw' {i} (singleton_nonempty i)) ((le_tsum _ i).trans hw'),
    one_sub_apply_zero_eq_weight (hFw {i} (singleton_nonempty i)) ((le_tsum _ i).trans hw)]

/-- If every `F S`, `S` nonempty, is the weighted certificate of the weights `w` at finite
arguments, with `∑' i, w i ≤ 1`, neutral padding does not change the value of `F` at finite
arguments [dH26, Theorem 4.8]. -/
lemma padOne_eq_of_eq_weightedCertificate (hw : ∑' i, w i ≤ 1)
    (hF : ∀ S : Finset ι, S.Nonempty → ∀ x : S → ℝ≥0,
      F S (fun i ↦ x i) = weightedCertificate (fun i : S ↦ w i) (fun i ↦ x i) univ)
    {B S : Finset ι} (hB : B.Nonempty) (hBS : B ⊆ S) (x : B → ℝ≥0) :
    F S (padOne fun i ↦ (x i : ℝ≥0∞)) = F B fun i ↦ x i := by
  rw [eq_weightedCertificate_of_ne_top (hF S (hB.mono hBS))
      (padOne_ne_top fun _ ↦ ENNReal.coe_ne_top),
    weightedCertificate_padOne hBS ((sum_le_tsum S).trans hw), hF B hB]

/-- **The symmetric case** [dH26, Corollary 4.13]: under the hypotheses of cross-horizon rigidity
(`ProbabilityTheory.existsUnique_weight_of_le_padOne`), if every `F S` is invariant under the
permutations of its coordinates at finite arguments, then `F` has the same weight `c` for all the
hypotheses, with `∑' _ : ι, c ≤ 1`. -/
lemma exists_const_weight_of_symmetric
    (hadm : ∀ S : Finset ι, S.Nonempty → IsAdmissibleEMerging (F S))
    (hcoh : ∀ S : Finset ι, ∀ i ∈ S, ∀ x : ℝ≥0,
      F {i} (fun _ ↦ x) ≤ F S (padOne fun _ : ({i} : Finset ι) ↦ (x : ℝ≥0∞)))
    (hsymm : ∀ (S : Finset ι) (σ : Equiv.Perm S) (x : S → ℝ≥0),
      F S (fun i ↦ x (σ i)) = F S fun i ↦ x i) :
    ∃ c : ℝ≥0∞, ∑' _ : ι, c ≤ 1 ∧ ∀ S : Finset ι, S.Nonempty → ∀ x : S → ℝ≥0,
      F S (fun i ↦ x i) = weightedCertificate (fun _ ↦ c) (fun i ↦ x i) univ := by
  obtain ⟨w, ⟨hw, hF⟩, -⟩ := existsUnique_weight_of_le_padOne hadm hcoh
  -- the weights of `i` and `j` are read from `F {i, j}`, at `(2, 1)` and at `(1, 2)`
  have hpair (i j : ι) : w i = w j := by
    have h2 (k : ι) (hk : k ∈ ({i, j} : Finset ι)) : F {i, j}
        (fun l ↦ ((if l = ⟨k, hk⟩ then 2 else 1 : ℝ≥0) : ℝ≥0∞)) = F {k} fun _ ↦ 2 := by
      have h := padOne_eq_of_eq_weightedCertificate hw hF (singleton_nonempty k)
        (singleton_subset_iff.2 hk) fun _ ↦ 2
      rw [← ENNReal.coe_ofNat, ← h]
      congr with l
      by_cases hl : (l : ι) = k <;> simp [padOne_apply, hl, Subtype.ext_iff]
    have hread (k : ι) : F {k} (fun _ ↦ 2) - 1 = w k :=
      apply_two_sub_one_eq_weight (hF {k} (singleton_nonempty k)) ((le_tsum _ k).trans hw)
    rw [← hread i, ← hread j, ← h2 i (by simp), ← h2 j (by simp),
      ← hsymm _ (Equiv.swap ⟨i, by simp⟩ ⟨j, by simp⟩)]
    simp [Equiv.swap_apply_eq_iff]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact ⟨0, by simp, fun S ⟨i, _⟩ ↦ hι.elim i⟩
  · rw [funext fun j ↦ hpair j i] at hw
    exact ⟨w i, hw, fun S hS x ↦ by rw [hF S hS, funext fun j : S ↦ hpair j i]⟩

/-- **Symmetry is impossible for infinitely many hypotheses** [dH26, Corollary 4.13]: under the
hypotheses of cross-horizon rigidity (`ProbabilityTheory.existsUnique_weight_of_le_padOne`), if
every `F S` is invariant under the permutations of its coordinates at finite arguments and the
hypotheses are infinitely many, then every `F S`, `S` nonempty, is `1` at finite arguments. -/
lemma eq_one_of_symmetric_of_infinite [Infinite ι]
    (hadm : ∀ S : Finset ι, S.Nonempty → IsAdmissibleEMerging (F S))
    (hcoh : ∀ S : Finset ι, ∀ i ∈ S, ∀ x : ℝ≥0,
      F {i} (fun _ ↦ x) ≤ F S (padOne fun _ : ({i} : Finset ι) ↦ (x : ℝ≥0∞)))
    (hsymm : ∀ (S : Finset ι) (σ : Equiv.Perm S) (x : S → ℝ≥0),
      F S (fun i ↦ x (σ i)) = F S fun i ↦ x i)
    {S : Finset ι} (hS : S.Nonempty) (x : S → ℝ≥0) : F S (fun i ↦ x i) = 1 := by
  obtain ⟨c, hc, hF⟩ := exists_const_weight_of_symmetric hadm hcoh hsymm
  have hc0 : c = 0 := by
    by_contra h
    rw [ENNReal.tsum_const_eq_top_of_ne_zero h] at hc
    exact ENNReal.one_ne_top (top_unique hc)
  simp [hF S hS, hc0, weightedCertificate_def]

end Rigidity

/-! ### Collections of merged e-processes -/

section Collection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {H : ι → Set (Measure Ω)}
  {I : ℕ → Finset ι} {M : ι → ℕ → Ω → ℝ≥0∞} {w : ι → ℝ≥0∞}

omit [DecidableEq ι] in
/-- **E-merging functions generate dynamic intersection collections** [dH26, Proposition 4.7]: for
e-processes `M i` for the hypotheses, in one filtration and with no assumption on their dependence,
and e-merging functions `F S`, the processes `F S (M · t)` form a dynamic intersection e-process
collection. -/
lemma isDynamicECollection_of_isEMerging (hF : ∀ S : Finset ι, S.Nonempty → IsEMerging (F S))
    (hM : ∀ i, IsEProcess (M i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i}) :
    IsDynamicECollection (fun S t ω ↦ F S fun i : S ↦ M i t ω) H ℱ where
  isEProcess S hS := (hF S hS).isEProcess_comp (fun _ hP ↦ (Set.mem_ofPred.1 hP).1) fun i ↦
    (hM i).anti_set fun _ hP ↦
      Set.mem_ofPred.2 ⟨(Set.mem_ofPred.1 hP).1, (Set.mem_ofPred.1 hP).2 i i.property⟩

/-- **Families that are consistent under neutral padding generate projectively consistent
collections** [dH26, Proposition 4.7]: if padding does not change `F`, and the processes `M i` are
`1` before the arrival of their hypothesis, the processes `F S (M · t)` form a projectively
consistent collection. -/
lemma isProjective_of_padOne_eq
    (hpad : ∀ B S : Finset ι, B ⊆ S → ∀ x : B → ℝ≥0∞, F S (padOne x) = F B x)
    (hdormant : ∀ i t, i ∉ I t → ∀ ω, M i t ω = 1) :
    IsProjective (fun S t ω ↦ F S fun i : S ↦ M i t ω) I ℱ where
  -- a function of no coordinate is constant
  adapted_empty _ := by
    simp only [Subsingleton.elim (fun i : (∅ : Finset ι) ↦ M i _ _) fun _ ↦ 1, measurable_const]
  eq_inter S t := funext fun ω ↦ by
    rw [← hpad _ S inter_subset_left, padOne_restrict (x := fun i ↦ M i t ω)]
    exact fun i hiS hi ↦ hdormant i t (fun hit ↦ hi (mem_inter.2 ⟨hiS, hit⟩)) ω

omit [DecidableEq ι] in
/-- **The weighted certificates of e-processes form a dynamic intersection collection**
[dH26, Corollary 4.10], for weights `w` with `∑' i, w i ≤ 1` and e-processes `M i` for the
hypotheses in one filtration, with no assumption on their dependence. -/
lemma isDynamicECollection_weightedCertificate
    (hM : ∀ i, IsEProcess (M i) ℱ {P | IsProbabilityMeasure P ∧ P ∈ H i}) (hw : ∑' i, w i ≤ 1) :
    IsDynamicECollection (fun S t ω ↦ weightedCertificate w (fun i ↦ M i t ω) S) H ℱ := by
  have hcoe : (fun S t ω ↦ weightedCertificate w (fun i ↦ M i t ω) S) =
      fun (S : Finset ι) t ω ↦ weightedCertificate (fun i : S ↦ w i) (fun i ↦ M i t ω) univ := by
    ext S t ω
    exact (weightedCertificate_coe_univ w (fun i ↦ M i t ω) S).symm
  rw [hcoe]
  exact isDynamicECollection_of_isEMerging (fun S _ ↦
    (isAdmissibleEMerging_weightedCertificate_coe ((sum_le_tsum S).trans hw)).isEMerging) hM

/-- **The collection of the weighted certificates is projectively consistent**
[dH26, Corollary 4.10], for weights `w` with `∑' i, w i ≤ 1` and processes `M i` equal to `1` before
the arrival of their hypothesis. -/
lemma isProjective_weightedCertificate (hdormant : ∀ i t, i ∉ I t → ∀ ω, M i t ω = 1)
    (hw : ∑' i, w i ≤ 1) :
    IsProjective (fun S t ω ↦ weightedCertificate w (fun i ↦ M i t ω) S) I ℱ where
  adapted_empty _ := by simp only [weightedCertificate_empty, measurable_const]
  eq_inter S t := funext fun ω ↦
    weightedCertificate_eq_of_subset inter_subset_left ((sum_le_tsum S).trans hw)
      fun i hiS hi ↦ hdormant i t (fun hit ↦ hi (mem_inter.2 ⟨hiS, hit⟩)) ω

/-- **The weighted certificates accept the rejection sets of online e-BH**: a set of arrived
hypotheses that is self-consistent for the weights `w` and the current evidence belongs to the
dynamic e-closure of the weighted certificates, for the false discovery proportion. -/
lemma IsWeightedSelfConsistent.mem_dynamicEClosure_weightedCertificate {α : ℝ≥0∞} {t : ℕ} {ω : Ω}
    {R : Finset ι} (hR : IsWeightedSelfConsistent w (fun i ↦ M i t ω) α R) (hRI : R ⊆ I t) :
    R ∈ dynamicEClosure fdp α (fun S t ω ↦ weightedCertificate w (fun i ↦ M i t ω) S) I t ω :=
  ProbabilityTheory.mem_dynamicEClosure.2 ⟨hRI, fun S _ _ ↦ (hR.fdp_le S).trans <| by
    gcongr
    exact sum_mul_le_weightedCertificate _ _ S⟩

end Collection

/-! ### Projective families of process mergers -/

/-- The weighted certificates of weights `w` with `∑' i, w i ≤ 1` form a neutral-padding projective
family of pointwise e-process mergers, as remarked after Theorem 4.8 of [dH26]. -/
lemma isProjectiveMergerFamily_weightedCertificate {ι : Type} [DecidableEq ι] {w : ι → ℝ≥0∞}
    (hw : ∑' i, w i ≤ 1) :
    IsProjectiveMergerFamily fun (S : Finset ι) x ↦
      weightedCertificate (fun i : S ↦ w i) x univ where
  empty x := by simp [weightedCertificate_def]
  isProcessMerger S _ := isProcessMerger_iff_isEMerging.2
    (isAdmissibleEMerging_weightedCertificate_coe ((sum_le_tsum S).trans hw)).isEMerging
  padOne_eq _ S hBS x := weightedCertificate_padOne hBS ((sum_le_tsum S).trans hw) x

end ProbabilityTheory
