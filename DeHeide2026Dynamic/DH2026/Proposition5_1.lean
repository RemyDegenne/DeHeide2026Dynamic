/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import DeHeide2026Dynamic.DH2026.Defs
import LMLExplore.Probability.Distributions.Gaussian.Real
import LMLExplore.Probability.Kernel.CondLaw

/-!
# Proposition 5.1: global validity with a shared control

For a treatment arm activated at time `a ≥ 1`, whose outcome `X_t` and the shared control outcome
`C_t` are, given the global past `ℱ (t - 1)`, independent with laws `N(μ, 1)` and `N(0, 1)`, with
`μ ≤ 0`, the shared-control process `∏_{a ≤ u ≤ t} exp (λ Z_u - λ² / 2)`,
`Z_u = (X_u - C_u) / √2`, is a test supermartingale for the global filtration
[dH26, Proposition 5.1]. Nothing is assumed on the other arms, whose outcomes may share the
control; the paper's conditioning on `ℱ_{a - 1}` at activation needs `a ≥ 1`.

## References

* [dH26] R. de Heide, *Dynamic e-closure for online hypotheses with any-time-valid evidence:
  closure principles and projective mergers*, arXiv:2608.09927v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DeHeide2026Dynamic

/-! ### The conditional expectation of a factor -/

/-- The factor `exp (l * Z - l² / 2)` of one round of the shared-control process, with
`Z = (x - c) / √2` the normalized contrast of the outcome `z.1 = x` of the arm and the outcome
`z.2 = c` of the control. -/
noncomputable def sharedControlFactor (l : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (l * ((z.1 - z.2) / √2) - l ^ 2 / 2))

@[fun_prop]
lemma measurable_sharedControlFactor (l : ℝ) : Measurable (sharedControlFactor l) := by
  unfold sharedControlFactor
  fun_prop

/-- The shared-control process is the product of the factors of the rounds since activation. -/
lemma sharedControlProcess_eq_prod {Ω : Type*} (a : ℕ) (l : ℝ) (X C : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    sharedControlProcess a l X C t ω =
      ∏ u ∈ Finset.Icc a t, sharedControlFactor l (X u ω, C u ω) := by
  simp [sharedControlProcess, sharedControlFactor]

/-- The shared-control process with the rounds numbered from `0`: the factor of the round `k` is
that of time `k + 1`, replaced by `1` before activation. -/
lemma sharedControlProcess_eq_prod_range {Ω : Type*} {a : ℕ} (ha : 0 < a) (l : ℝ)
    (X C : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    sharedControlProcess a l X C t ω = ∏ k ∈ Finset.range t,
      if a ≤ k + 1 then sharedControlFactor l (X (k + 1) ω, C (k + 1) ω) else 1 := by
  rw [sharedControlProcess_eq_prod]
  induction t with
  | zero => simp [ha]
  | succ t ih =>
    rw [Finset.prod_range_succ, ← ih]
    split_ifs with h
    · rw [Finset.prod_Icc_succ_top h]
    · rw [Finset.Icc_eq_empty h, Finset.Icc_eq_empty fun h' ↦ h (h'.trans t.le_succ), mul_one]

/-- **The mean of a factor** [dH26, proof of Proposition 5.1]: for independent outcomes of laws
`N(μ, 1)` and `N(0, 1)`, the factor has expectation `exp (l μ / √2)`. -/
lemma lintegral_sharedControlFactor (μ l : ℝ) :
    ∫⁻ z, sharedControlFactor l z ∂((gaussianReal μ 1).prod (gaussianReal 0 1)) =
      ENNReal.ofReal (Real.exp (l * μ / √2)) := by
  have h (z : ℝ × ℝ) : sharedControlFactor l z =
      ENNReal.ofReal (Real.exp (-(l ^ 2 / 2) + l / √2 * z.1)) *
        ENNReal.ofReal (Real.exp (-(l / √2) * z.2)) := by
    rw [sharedControlFactor, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  simp_rw [h]
  rw [lintegral_prod_mul (f := fun x ↦ ENNReal.ofReal (Real.exp (-(l ^ 2 / 2) + l / √2 * x)))
    (g := fun c ↦ ENNReal.ofReal (Real.exp (-(l / √2) * c))) (by fun_prop) (by fun_prop)]
  simp_rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul _ (by fun_prop), LMLExplore.lintegral_ofReal_exp_mul_gaussianReal,
    LMLExplore.lintegral_ofReal_exp_mul_gaussianReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
  congr 2
  have : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  simp only [NNReal.coe_one, one_mul, zero_mul, zero_add, neg_sq, div_pow, this]
  ring

/-- For a null mean `μ ≤ 0` and a bet `l ≥ 0`, the factor has expectation at most `1`. -/
lemma lintegral_sharedControlFactor_le_one {μ l : ℝ} (hμ : μ ≤ 0) (hl : 0 ≤ l) :
    ∫⁻ z, sharedControlFactor l z ∂((gaussianReal μ 1).prod (gaussianReal 0 1)) ≤ 1 := by
  rw [lintegral_sharedControlFactor, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hl hμ) (Real.sqrt_nonneg 2)

/-! ### The test supermartingale -/

/-- **Global validity with a shared control** [dH26, Proposition 5.1]. -/
theorem proposition_5_1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X C : ℕ → Ω → ℝ} {a : ℕ} (ha : 0 < a) {μ : ℝ}
    (hμ : μ ≤ 0) {l : ℝ} (hl : 0 < l) (hX : ∀ t, a ≤ t → Measurable[ℱ t] (X t))
    (hC : ∀ t, a ≤ t → Measurable[ℱ t] (C t))
    (hlaw : ∀ t, a ≤ t → ∃ κ : Kernel[ℱ (t - 1)] Ω(ℝ × ℝ),
      HasCondDistrib (m𝓧 := ℱ (t - 1)) (fun ω ↦ (X t ω, C t ω)) id κ P ∧
        ∀ ω, κ ω = (gaussianReal μ 1).prod (gaussianReal 0 1)) :
    IsTestSupermartingale (sharedControlProcess a l X C) ℱ {P} := by
  have hprod : sharedControlProcess a l X C = fun t ω ↦ ∏ k ∈ Finset.range t,
      if a ≤ k + 1 then sharedControlFactor l (X (k + 1) ω, C (k + 1) ω) else 1 := by
    ext t ω
    exact sharedControlProcess_eq_prod_range ha l X C t ω
  have hmeas (k : ℕ) : Measurable[ℱ (k + 1)] fun ω ↦
      if a ≤ k + 1 then sharedControlFactor l (X (k + 1) ω, C (k + 1) ω) else 1 := by
    split_ifs with h
    · exact (measurable_sharedControlFactor l).comp ((hX _ h).prodMk (hC _ h))
    · exact measurable_const
  rw [hprod]
  -- Each factor is a conditional e-variable given the global past.
  refine isTestSupermartingale_prod (by simp) hmeas fun k ↦
    ⟨(hmeas k).mono (ℱ.le _) le_rfl, fun Q hQ s hs ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 hQ]
  split_ifs with h
  · obtain ⟨κ, hκ, hκ_eq⟩ := hlaw (k + 1) h
    rw [hκ.hasCondLaw.setLIntegral_comp (ℱ.le k) (g := fun _ z ↦ sharedControlFactor l z)
      ((measurable_sharedControlFactor l).comp measurable_snd) hs]
    simp_rw [hκ_eq]
    rw [setLIntegral_const]
    exact mul_le_of_le_one_left' (lintegral_sharedControlFactor_le_one hμ hl.le)
  · simp

end DeHeide2026Dynamic
