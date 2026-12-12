/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.NumberTheory.Harmonic.Defs
import LMLExplore.NumberTheory.Harmonic.Basic
import Mathlib.Data.Rat.BigOperators

/-!
# Harmonic numbers in the extended nonnegative reals

Addition to `LMLExplore.NumberTheory.Harmonic.Basic`: the harmonic number
`H_K = ∑_{i = 1}^K 1 / i`, read in `ℝ≥0∞` as `ENNReal.ofReal (harmonic K)`.

## Main statements

* `ENNReal.ofReal_harmonic`: it is the sum `∑_{j < K} 1 / (j + 1)` of `ℝ≥0∞`.
* `ENNReal.one_le_ofReal_harmonic`: it is at least `1` for `K ≠ 0`.
* `one_lt_harmonic`: it is larger than `1` for `K ≥ 2`.
-/

public section

open Finset
open scoped ENNReal

namespace ENNReal

/-- The harmonic number `H_K` in `ℝ≥0∞` is the sum of the inverses of `1, …, K`. -/
lemma ofReal_harmonic (K : ℕ) :
    ENNReal.ofReal (harmonic K) = ∑ j ∈ range K, ((j : ℝ≥0∞) + 1)⁻¹ := by
  rw [harmonic]
  push_cast
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ← Nat.cast_succ, ENNReal.ofReal_natCast,
    Nat.cast_succ]

/-- The harmonic numbers `H_K`, `K ≠ 0`, are at least `1`. -/
lemma one_le_ofReal_harmonic {K : ℕ} (hK : K ≠ 0) : 1 ≤ ENNReal.ofReal (harmonic K) := by
  rw [ofReal_harmonic]
  simpa using single_le_sum (f := fun j : ℕ ↦ ((j : ℝ≥0∞) + 1)⁻¹) (fun _ _ ↦ zero_le)
    (mem_range.2 (Nat.pos_of_ne_zero hK))

/-- The harmonic numbers `H_K`, `K ≠ 0`, do not vanish. -/
lemma ofReal_harmonic_ne_zero {K : ℕ} (hK : K ≠ 0) : ENNReal.ofReal (harmonic K) ≠ 0 :=
  (zero_lt_one.trans_le (one_le_ofReal_harmonic hK)).ne'

end ENNReal

/-- The harmonic numbers `H_K`, `K ≥ 2`, are larger than `1`. -/
lemma one_lt_harmonic {K : ℕ} (hK : 1 < K) : 1 < harmonic K := by
  refine lt_of_lt_of_le ?_ (harmonic_mono hK)
  norm_num [harmonic_succ]
