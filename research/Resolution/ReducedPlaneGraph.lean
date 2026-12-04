import research.Resolution.PlaneBranchSeparation
import research.Resolution.ReducedFormalBase
import Mathlib.Algebra.Squarefree.Basic

/-! A formal graph on an irreducible plane curve over a perfect field
of positive characteristic has nonzero transverse derivative. -/
noncomputable section
namespace Resolution.PlaneBranch
open Polynomial
variable {k : Type*} [Field k]
local notation "A" => Polynomial k
local notation "B" => Polynomial (Polynomial k)
local notation "S" => PowerSeries k
local notation "T" => PowerSeries (PowerSeries k)
local notation "P" => MvPolynomial (Option Unit) k
local notation "F" => MvPowerSeries (Option Unit) k

private def splitPlane (k : Type*) [Field k] : MvPolynomial (Option Unit) k ≃+* Polynomial (Polynomial k) :=
  (MvPolynomial.optionEquivLeft k Unit).toRingEquiv.trans (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv k Unit).toRingEquiv)

private def nested (k : Type*) [Field k] : Polynomial (Polynomial k) →+* PowerSeries (PowerSeries k) :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom Polynomial.coeToPowerSeries.ringHom)

private theorem compare (q : P) :
    MvPowerSeries.optionEquivLeft Unit k (q:F)=nested k (splitPlane k q) := by
  let f := (MvPowerSeries.optionEquivLeft Unit k).toRingHom.comp (algebraMap P F)
  let g := (nested k).comp (splitPlane k).toRingHom
  change f q = g q
  apply RingHom.congr_fun (f := f) (g := g)
  have alg (q : P) : algebraMap P F q=(q:F) := rfl
  have uc (r : k) : MvPolynomial.uniqueAlgEquiv k Unit (MvPolynomial.C r)=C r :=
    MvPolynomial.eval₂_C _ _ _
  have ux (i : Unit) : MvPolynomial.uniqueAlgEquiv k Unit (MvPolynomial.X i)=X :=
    MvPolynomial.eval₂_X _ _ _
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [f,g,nested,splitPlane,Polynomial.mapEquiv_apply,alg,uc]
    rfl
  · rintro (_|⟨⟩)
    · simp [f,g,nested,splitPlane,Polynomial.mapEquiv_apply,alg]
    · simp [f,g,nested,splitPlane,Polynomial.mapEquiv_apply,alg,ux]
      rfl

/-- No double graph factor appears after extending the polynomial
coefficients to the univariate power series ring. -/
theorem derivative_ne_zero_of_prime (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (g : B) (prime : Prime g) (b : S) (atOrigin : PowerSeries.constantCoeff b=0)
    (root : onGraph b g=0) : onGraph b (derivative g)≠0 := by
  let e := splitPlane k
  let E := MvPowerSeries.optionEquivLeft Unit k
  let q := e.symm g
  have pq : Prime q := (MulEquiv.prime_iff e.symm).mpr prime
  let : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime pq.ne_zero).mpr pq
  have reduced := polynomial_prime_formally_radical p (Ideal.span {q})
  rw [Ideal.map_span,Set.image_singleton] at reduced
  have qnz : (q:F)≠0 := by
    intro z; exact pq.ne_zero (MvPolynomial.coe_injective _ _ (z.trans (map_zero MvPolynomial.coeToMvPowerSeries.ringHom).symm))
  have free : Squarefree (q:F) := (isRadical_iff_span_singleton.mpr reduced).squarefree qnz
  let ι := (Polynomial.coeToPowerSeries.ringHom : A →+* S)
  let G := g.map ι
  have root' : G.eval b=0 := by simpa [G,Polynomial.eval_map,onGraph] using root
  by_contra vanish
  have dz : G.derivative.eval b=0 := by
    simpa [G,Polynomial.derivative_map,Polynomial.eval_map,onGraph] using vanish
  obtain ⟨h,hh⟩ := Polynomial.dvd_iff_isRoot.mpr root'
  have r : h.eval b=0 := by simpa [hh,derivative_mul] using dz
  have twice : (X-C b)*(X-C b)∣G := by
    obtain ⟨v,hv⟩ := Polynomial.dvd_iff_isRoot.mpr r
    exact ⟨v,by rw [hh,hv,mul_assoc]⟩
  let L : T := PowerSeries.X - PowerSeries.C b
  have fac : L*L∣nested k g := by
    simpa [L,nested,Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_C,G,ι] using
      _root_.map_dvd (Polynomial.coeToPowerSeries.ringHom : Polynomial S →+* T) twice
  have comp : E (q:F)=nested k g := (compare q).trans (congrArg (nested k) (e.apply_symm_apply g))
  rw [← comp] at fac
  have back := _root_.map_dvd E.symm fac
  rw [map_mul,E.symm_apply_apply] at back
  have unit := (free _ back).map E.toRingHom
  change IsUnit (E (E.symm L)) at unit
  rw [E.apply_symm_apply] at unit
  have atZero := (unit.map PowerSeries.constantCoeff).map PowerSeries.constantCoeff
  simp [L,atOrigin] at atZero

/-- Every formal graph through the origin on a prime plane curve is
separated by finitely many rational point blowups along that graph. -/
theorem finite_separation_of_prime (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (g : B) (prime : Prime g) (b : S) (atOrigin : PowerSeries.constantCoeff b=0)
    (root : onGraph b g=0) :
    ∃ (h : B) (c : S), Relation.ReflTransGen Step (g,b) (h,c) ∧
      PowerSeries.constantCoeff c=0 ∧ onGraph c h=0 ∧ h∉(origin k)^2 :=
  finite_separation g b atOrigin root (derivative_ne_zero_of_prime p g prime b atOrigin root)

end Resolution.PlaneBranch
