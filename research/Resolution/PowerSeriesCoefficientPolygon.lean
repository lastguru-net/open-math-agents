import research.Resolution.LocalCoefficientPolygon
import Mathlib.RingTheory.PowerSeries.Order

/-! Compatibility of the local-coefficient polygon with the usual
three-variable characteristic polyhedron when the third parameter is explicit. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k : Type*} [Field k]

/-- Collect coefficients of the third formal parameter. -/
def collectThirdVariable (F : MvPowerSeries (Fin 3) k) : MvPowerSeries (Fin 2) (PowerSeries k) :=
  fun d => PowerSeries.mk fun n => coeff (spaceIndex (d 0) (d 1) n) F

private theorem parameter_order {c : PowerSeries k} (nz : c ≠ 0) :
    IsGreatest {n : ℕ | c ∈ maximalIdeal (PowerSeries k)^n} c.order.toNat := by
  have mem (n : ℕ) : c ∈ maximalIdeal (PowerSeries k)^n ↔ PowerSeries.X^n ∣ c := by
    rw [PowerSeries.maximalIdeal_eq_span_X,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  refine ⟨(mem _).mpr PowerSeries.X_pow_order_dvd,?_⟩
  intro n hn
  by_contra! lt
  exact PowerSeries.coeff_order nz (PowerSeries.X_pow_dvd_iff.mp ((mem _).mp hn) _ lt)

/-- Taking the order in the third parameter before forming the convex
upper hull gives exactly the original characteristic polyhedron. -/
theorem localCoefficientPolyhedron_eq_polyhedron (p : ℕ) (F : MvPowerSeries (Fin 3) k) :
    localCoefficientPolyhedron p (collectThirdVariable F) = polyhedron p 0 F := by
  have slice (i m n : ℕ) : PowerSeries.coeff n (coeff (planeIndex i m) (collectThirdVariable F)) =
      coeff (spaceIndex i m n) F := by
    change PowerSeries.coeff n (PowerSeries.mk (fun t => coeff (spaceIndex i m t) F)) = _
    rw [PowerSeries.coeff_mk]
  apply Set.Subset.antisymm
  · intro x hx K cv up _ inc
    apply hx K cv up
    intro i m n nz ord
    obtain rfl := ord.unique (parameter_order nz)
    exact inc _ ((slice i m _ ▸ PowerSeries.coeff_order nz))
  · intro x hx K cv up inc
    apply hx K cv up (by simp)
    intro d active
    let i := d 0
    let m := d 1
    let t := d 2
    have idx : spaceIndex i m t = d := by ext a; fin_cases a <;> rfl
    let c := coeff (planeIndex i m) (collectThirdVariable F)
    have ct : PowerSeries.coeff t c ≠ 0 := by rw [show PowerSeries.coeff t c = _ from slice i m t,idx]; exact active
    have nz : c ≠ 0 := fun eq => ct (by rw [eq,map_zero])
    have bound : c.order.toNat ≤ t := by
      by_contra! lt
      exact ct (PowerSeries.coeff_of_lt_order_toNat _ lt)
    apply up _ (inc i m c.order.toNat nz (parameter_order nz))
    rw [← idx]
    intro a
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    apply Nat.cast_le.mpr
    fin_cases a
    · exact le_rfl
    · exact le_rfl
    · exact bound

end Resolution.ArtinSchreier
