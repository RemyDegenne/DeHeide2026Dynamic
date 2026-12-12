/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.TimeUniform

/-!
# Nondecreasing e-processes

An adapted process whose supremum over time has expectation at most `1` under the null is an
e-process (`ProbabilityTheory.IsEProcess.of_lintegral_iSup_le_one`), and the converse fails in
general. It holds for the processes that are nondecreasing in time, by monotone convergence: for
them, validity at the stopping times, at the fixed times and of the supremum over time are the same
condition [dH26, Proposition 2.9]. Being an e-process then no longer depends on the filtration,
beyond adaptedness.

The evidence of a nondecreasing e-process is never lost, but it has a price: the process must start
below `1` to be nontrivial. An e-process that is almost surely at least as large at time `n` as at
time `m`, where its expectation is already `1`, has not moved
(`ProbabilityTheory.IsEProcess.ae_eq_of_ae_le`).

The null is an arbitrary set of measures. A process is nondecreasing when `E n ≤ E (n + 1)`
quasi-surely for every `n`, that is, almost surely under every member of the null.

## Main statements

* `ProbabilityTheory.isEVar_iSup_iff`: the supremum of a nondecreasing sequence is an e-variable
  exactly when every term is one.
* `ProbabilityTheory.isEProcess_iff_forall_isEVar`, `ProbabilityTheory.isEProcess_iff_isEVar_iSup`:
  an adapted nondecreasing process is an e-process exactly when its values at the fixed times are
  e-variables, and exactly when its supremum over time is an e-variable [dH26, Proposition 2.9].
* `ProbabilityTheory.IsEProcess.isEVar_iSup`: the supremum over time of a nondecreasing e-process is
  an e-variable.
* `ProbabilityTheory.IsEProcess.of_adapted`: a nondecreasing e-process is an e-process for every
  filtration to which it is adapted.
* `ProbabilityTheory.IsEProcess.ae_eq_of_ae_le`: an e-process does not increase from a time where
  its expectation is `1`.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒢 ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)}
  {P : Measure Ω} {E : ℕ → Ω → ℝ≥0∞}

/-- The supremum of a nondecreasing sequence of functions is an e-variable exactly when every term
is an e-variable, by monotone convergence. -/
lemma isEVar_iSup_iff (hE : ∀ n, Measurable (E n))
    (hmono : ∀ n, E n ≤ᶠ[quasiSure S] E (n + 1)) :
    IsEVar (fun ω ↦ ⨆ n, E n ω) S ↔ ∀ n, IsEVar (E n) S := by
  refine ⟨fun h n ↦ h.mono (hE n) fun ω ↦ le_iSup (E · ω) n, fun h ↦ ⟨.iSup hE, fun P hP ↦ ?_⟩⟩
  rw [lintegral_iSup_ae hE fun n ↦ ae_of_eventually_quasiSure (hmono n) hP]
  exact iSup_le fun n ↦ (h n).lintegral_le_one hP

/-- The supremum over time of a nondecreasing e-process is an e-variable. This fails for general
e-processes (`ProbabilityTheory.exists_isEProcess_one_lt_lintegral_iSup`). -/
lemma IsEProcess.isEVar_iSup (hE : IsEProcess E ℱ S)
    (hmono : ∀ n, E n ≤ᶠ[quasiSure S] E (n + 1)) : IsEVar (fun ω ↦ ⨆ n, E n ω) S :=
  (isEVar_iSup_iff hE.measurable hmono).2 hE.isEVar

/-- An adapted nondecreasing process is an e-process exactly when its supremum over time is an
e-variable [dH26, Proposition 2.9]. -/
lemma isEProcess_iff_isEVar_iSup (hE : Adapted ℱ E)
    (hmono : ∀ n, E n ≤ᶠ[quasiSure S] E (n + 1)) :
    IsEProcess E ℱ S ↔ IsEVar (fun ω ↦ ⨆ n, E n ω) S :=
  ⟨fun h ↦ h.isEVar_iSup hmono, fun h ↦ .of_lintegral_iSup_le_one hE fun _ hP ↦
    h.lintegral_le_one hP⟩

/-- An adapted nondecreasing process is an e-process exactly when its value at every fixed time is
an e-variable [dH26, Proposition 2.9]. -/
lemma isEProcess_iff_forall_isEVar (hE : Adapted ℱ E)
    (hmono : ∀ n, E n ≤ᶠ[quasiSure S] E (n + 1)) : IsEProcess E ℱ S ↔ ∀ n, IsEVar (E n) S :=
  (isEProcess_iff_isEVar_iSup hE hmono).trans (isEVar_iSup_iff (fun _ ↦ hE.measurable) hmono)

/-- A nondecreasing e-process for one filtration is an e-process for every filtration to which it
is adapted, in particular for every finer one: no adjuster is needed to lift it. -/
lemma IsEProcess.of_adapted (hE : IsEProcess E 𝒢 S)
    (hmono : ∀ n, E n ≤ᶠ[quasiSure S] E (n + 1)) (hEℱ : Adapted ℱ E) : IsEProcess E ℱ S :=
  (isEProcess_iff_forall_isEVar hEℱ hmono).2 hE.isEVar

/-- If the expectation of an e-process is already `1` at time `m`, under a member `P` of the null,
and its value at time `n` is almost surely at least its value at time `m`, then the two values are
almost surely equal. So a nondecreasing e-process that starts at `1` is trivial. -/
lemma IsEProcess.ae_eq_of_ae_le (hE : IsEProcess E ℱ S) (hP : P ∈ S) {m n : ℕ}
    (hm : 1 ≤ ∫⁻ ω, E m ω ∂P) (hmn : E m ≤ᵐ[P] E n) : E m =ᵐ[P] E n :=
  ae_eq_of_ae_le_of_lintegral_le hmn
    (ne_top_of_le_ne_top ENNReal.one_ne_top ((hE.isEVar m).lintegral_le_one hP))
    (hE.measurable n).aemeasurable (((hE.isEVar n).lintegral_le_one hP).trans hm)

end ProbabilityTheory
