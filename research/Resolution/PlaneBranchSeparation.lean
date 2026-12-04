import research.Resolution.PlanePrimePowers
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! A rational point blowup directed by a smooth formal graph lowers the
order of the transverse derivative whenever the plane curve is singular.
This gives a finite path of strict transforms to a nonsingular plane curve. -/
noncomputable section
namespace Resolution.PlaneBranch
open Polynomial
variable {k : Type*} [Field k]
local notation "A" => Polynomial k
local notation "B" => Polynomial (Polynomial k)
local notation "S" => PowerSeries k

/-- The maximal ideal of the rational origin in the polynomial plane. -/
def origin (k : Type*) [Field k] : Ideal (Polynomial (Polynomial k)) :=
  (Ideal.span {Polynomial.X}).comap Polynomial.constantCoeff

/-- Evaluate a plane curve on the formal graph z = b(y). -/
def onGraph (b : S) : B →+* S := eval₂RingHom Polynomial.coeToPowerSeries.ringHom b

@[simp] theorem onGraph_C (b : S) (v : A) : onGraph b (C v)=(v:S) := by
  simp [onGraph]

@[simp] theorem onGraph_X (b : S) : onGraph b X=b := by simp [onGraph]

/-- Pullback in the y-chart of the blowup at the origin, recentered at slope a. -/
def chart (a : k) : B →+* B := compRingHom (C X*(X+C (C a)))

private theorem chart_onGraph (a : k) (b c : S) (dir : b=PowerSeries.X*(c+PowerSeries.C a)) :
    (onGraph c).comp (chart a)=onGraph b := by
  apply Polynomial.ringHom_ext
  · intro v; simp [chart]
  · simp [chart,dir,Polynomial.coe_X,Polynomial.coe_C]

private theorem chart_derivative (a : k) (g : B) :
    derivative (chart a g) = C X * chart a (derivative g) := by
  change derivative (g.comp _) = C X * (derivative g).comp _
  simp [derivative_comp,derivative_mul,mul_comm]

private theorem chart_singular (a : k) (g : B) (singular : g∈(origin k)^2) :
    (C (X : A))^2 ∣ chart a g := by
  have div (h : B) (mem : h∈origin k) : C (X : A) ∣ chart a h := by
    have constant : (X : A) ∣ h.coeff 0 := Ideal.mem_span_singleton.mp mem
    have factor : (X:B) ∣ h-C (h.coeff 0) := X_dvd_iff.mpr (by simp)
    have one : C (X:A) ∣ chart a (h-C (h.coeff 0)) := by
      have image := map_dvd (chart a) factor
      rw [show chart a X=C (X:A)*(X+C (C a)) by simp [chart]] at image
      exact (dvd_mul_right (C (X:A)) _).trans image
    have two : C (X:A) ∣ chart a (C (h.coeff 0)) := by simpa [chart] using _root_.map_dvd C constant
    simpa using dvd_add one two
  have le : (origin k).map (chart a) ≤ Ideal.span {C (X:A)} :=
    Ideal.map_le_iff_le_comap.mpr (fun x hx => Ideal.mem_span_singleton.mpr (div x hx))
  have mem := Ideal.mem_map_of_mem (chart a) singular
  rw [Ideal.map_pow] at mem
  have high := Ideal.pow_right_mono le 2 mem
  rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at high

/-- Each arrow is one rational point blowup with the full power of the
exceptional parameter removed. The graph follows the selected point. -/
def Step (u v : B × S) : Prop :=
  ∃ (a : k) (m : ℕ), 2 ≤ m ∧ u.2=PowerSeries.X*(v.2+PowerSeries.C a) ∧
    chart a u.1 = C (X:A)^m*v.1 ∧ ¬ C (X:A)∣v.1

/-- At a singular point the selected chart gives a strict transform with a
strictly smaller transverse derivative order on the graph. -/
theorem singular_successor (g : B) (b : S) (atOrigin : PowerSeries.constantCoeff b=0)
    (root : onGraph b g=0) (nz : onGraph b (derivative g)≠0) (singular : g∈(origin k)^2) :
    ∃ (h : B) (c : S), Step (g,b) (h,c) ∧ PowerSeries.constantCoeff c=0 ∧
      onGraph c h=0 ∧ onGraph c (derivative h)≠0 ∧
      (onGraph c (derivative h)).order.toNat < (onGraph b (derivative g)).order.toNat := by
  obtain ⟨v,hv⟩ := PowerSeries.X_dvd_iff.mpr atOrigin
  let a := PowerSeries.constantCoeff v
  let c := v-PowerSeries.C a
  have cz : PowerSeries.constantCoeff c=0 := by simp [c,a]
  have dir : b=PowerSeries.X*(c+PowerSeries.C a) := by simpa [c] using hv
  have compat (q : B) : onGraph c (chart a q)=onGraph b q := RingHom.congr_fun (chart_onGraph a b c dir) q
  have diff : onGraph c (derivative (chart a g))=PowerSeries.X*onGraph b (derivative g) := by
    rw [chart_derivative,map_mul,onGraph_C,Polynomial.coe_X,compat]
  have nn : chart a g≠0 := by intro z; rw [z,map_zero,map_zero] at diff; exact (mul_ne_zero PowerSeries.X_ne_zero nz) diff.symm
  have nu : ¬ IsUnit (C (X:A) : B) := by simpa using (Polynomial.not_isUnit_X (R := k))
  let m := multiplicity (C (X:A)) (chart a g)
  have finite := FiniteMultiplicity.of_not_isUnit nu nn
  obtain ⟨h,fac,clean⟩ := finite.exists_eq_pow_mul_and_not_dvd
  change chart a g=C (X:A)^m*h at fac
  have two : 2≤m := finite.pow_dvd_iff_le_multiplicity.mp (chart_singular a _ singular)
  have mapped : onGraph c (C (X:A)^m)=PowerSeries.X^m := by rw [map_pow,onGraph_C,Polynomial.coe_X]
  have zero := (compat g).trans root
  rw [fac,map_mul,mapped] at zero
  have equality := diff.symm
  rw [fac,← map_pow C,derivative_C_mul,map_mul,onGraph_C,Polynomial.coe_pow,Polynomial.coe_X] at equality
  have hn : onGraph c (derivative h)≠0 := by
    intro z; rw [z,mul_zero] at equality; exact (mul_ne_zero PowerSeries.X_ne_zero nz) equality
  have order := congrArg PowerSeries.order equality
  rw [PowerSeries.order_mul,PowerSeries.order_mul,PowerSeries.order_X,PowerSeries.order_X_pow,
    ← PowerSeries.coe_toNat_order nz,← PowerSeries.coe_toNat_order hn] at order
  have nat : 1+(onGraph b (derivative g)).order.toNat=m+(onGraph c (derivative h)).order.toNat := by exact_mod_cast order
  exact ⟨h,c,⟨a,m,two,dir,fac,clean⟩,cz,(mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero),hn,by omega⟩

/-- A reduced graph root with nonzero transverse derivative eventually
has a nonsingular strict transform in the rational point charts it selects. -/
theorem finite_separation (g : B) (b : S) (atOrigin : PowerSeries.constantCoeff b=0)
    (root : onGraph b g=0) (nz : onGraph b (derivative g)≠0) :
    ∃ (h : B) (c : S), Relation.ReflTransGen Step (g,b) (h,c) ∧
      PowerSeries.constantCoeff c=0 ∧ onGraph c h=0 ∧ h∉(origin k)^2 := by
  generalize eq : (onGraph b (derivative g)).order.toNat = n
  induction n using Nat.strong_induction_on generalizing g b with
  | h n ih =>
    by_cases singular : g∈(origin k)^2
    · obtain ⟨q,d,step,z,r,nz',lt⟩ := singular_successor g b atOrigin root nz singular
      obtain ⟨h,c,path,result⟩ := ih _ (lt.trans_eq eq) q d z r nz' rfl
      exact ⟨h,c,path.head step,result⟩
    · exact ⟨g,b,.refl,atOrigin,root,singular⟩

end Resolution.PlaneBranch
