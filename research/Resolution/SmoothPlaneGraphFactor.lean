import research.Resolution.PlaneGraphPointPath

/-! At a regular point of a polynomial plane curve a formal graph root
is the only branch. The other factor is a unit at the origin. -/
noncomputable section
namespace Resolution.PlaneBranch
open Polynomial
variable {k : Type*} [Field k]
local notation "A" => Polynomial k
local notation "B" => Polynomial (Polynomial k)
local notation "S" => PowerSeries k

/-- Extending only the y-coefficients to k[[y]] preserves all order
tests at the origin in the polynomial variable z. -/
theorem graph_base_order (g : B) (r : ℕ) :
    g.map Polynomial.coeToPowerSeries.ringHom ∈
        ((Ideal.span {(PowerSeries.X:S)}).comap (constantCoeff : Polynomial S →+* S))^r ↔
      g∈(origin k)^r := by
  rw [PlanePrime.mem_pow_iff,origin,PlanePrime.mem_pow_iff]
  apply forall_congr'
  intro i
  simp only [coeff_map,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff,Polynomial.X_pow_dvd_iff,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coeff_coe]

/-- A graph root at a nonsingular point is a simple factor, with inverse
cofactor in the local power series ring at the selected point. -/
theorem smooth_graph_factor (g : B) (b : S) (zero : PowerSeries.constantCoeff b=0)
    (root : onGraph b g=0) (smooth : g∉(origin k)^2) :
    ∃ v : Polynomial S, g.map Polynomial.coeToPowerSeries.ringHom=(X-C b)*v ∧
      PowerSeries.constantCoeff (v.coeff 0)≠0 := by
  let G := g.map Polynomial.coeToPowerSeries.ringHom
  have r : G.eval b=0 := by simpa [G,Polynomial.eval_map,onGraph] using root
  obtain ⟨v,hv⟩ := Polynomial.dvd_iff_isRoot.mpr r
  refine ⟨v,hv,?_⟩
  intro z
  let I := (Ideal.span {(PowerSeries.X:S)}).comap (constantCoeff : Polynomial S →+* S)
  have first : X-C b∈I := by
    apply Ideal.mem_span_singleton.mpr
    apply PowerSeries.X_dvd_iff.mpr
    simp [zero]
  have second : v∈I := Ideal.mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr z)
  apply smooth ((graph_base_order g 2).mp ?_)
  change G∈I^2
  rw [hv,show I^(2:ℕ)=I*I from _root_.pow_two I]
  exact Ideal.mul_mem_mul first second

end Resolution.PlaneBranch
