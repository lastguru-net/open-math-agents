/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
import Hironaka.Algebra.Local.PowerSeries
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-! Approximation by total-degree truncation in the parameter ideal. -/

namespace MvPowerSeries

/-- The total-degree truncation represents the series modulo the corresponding
power of the maximal ideal. -/
theorem sub_truncTotal_mem_maximalIdeal_pow {σ k : Type*} [Finite σ] [Field k]
    (F : MvPowerSeries σ k) (n : ℕ) :
    F - (truncTotal n F : MvPolynomial σ k) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k)^n := by
  rw [maximalIdeal_eq_span_range_X, mem_span_range_X_pow_iff_le_order]
  apply le_order
  intro d hd
  rw [map_sub,MvPolynomial.coeff_coe,coeff_truncTotal F (by exact_mod_cast hd),sub_self]

end MvPowerSeries
