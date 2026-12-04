import research.Resolution.EquimultipleCurveEquations
import research.Resolution.FrobeniusApproximation
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! For polynomial order-p purely inseparable threefolds, the improving
formal curve alternative has algebraic base equations and an algebraic
ordinate translation on a principal open neighborhood of the origin. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Matrix IsLocalRing
open scoped Matrix
universe u v

private theorem clear_ordinate_denominators {R : Type*} [CommRing R] (q : Ideal R) [q.IsPrime]
    (I : Ideal R) (p : ℕ) (pos : 0 < p) (f : R) (x : Localization.AtPrime q)
    (high : algebraMap R _ f - x^p ∈ I.map (algebraMap R (Localization.AtPrime q))) :
    ∃ d b : R, d ∉ q ∧ d^p*f-b^p ∈ I := by
  let A := Localization.AtPrime q
  let h := algebraMap R A
  obtain ⟨⟨b,s⟩,eq⟩ := IsLocalization.surj q.primeCompl x
  change x * h s = h b at eq
  have scaled : h ((s:R)^p*f-b^p) ∈ I.map h := by
    have same : h ((s:R)^p*f-b^p) = (h f-x^p)*(h s)^p := by
      rw [map_sub,map_mul,map_pow,map_pow,← eq,mul_pow]
      ring
    exact same ▸ (I.map h).mul_mem_right _ high
  obtain ⟨r,hr,mem⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A I _).mp scaled
  refine ⟨r*s,r*b,q.primeCompl.mul_mem hr s.2,?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  convert I.mul_mem_left (r^n) mem using 1
  simp only [mul_pow, pow_succ]
  ring

variable {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- A formal p-th power modulo an extended polynomial ideal at the origin
is the p-th power of a quotient of polynomials with denominator a unit at
the origin. The resulting certificate holds in the polynomial ring itself. -/
theorem polynomial_ordinate_descent {σ : Type*} [Fintype σ] (I : Ideal (MvPolynomial σ k))
    (f : MvPolynomial σ k) (t : MvPowerSeries σ k)
    (high : (f : MvPowerSeries σ k)-t^p ∈ I.map MvPolynomial.coeToMvPowerSeries.ringHom) :
    ∃ d b : MvPolynomial σ k, MvPolynomial.constantCoeff d ≠ 0 ∧ d^p*f-b^p ∈ I := by
  let R := MvPolynomial σ k
  let m := MvPolynomial.idealOfVars σ k
  let q := RingHom.ker (MvPolynomial.constantCoeff : R →+* k)
  have : q.IsPrime := RingHom.ker_isPrime _
  let A := Localization.AtPrime q
  let h := algebraMap R A
  have contain : m ≤ q := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact MvPolynomial.constantCoeff_X k i)
  have inside : m.map h ≤ maximalIdeal A := (Ideal.map_mono contain).trans
    (IsLocalization.AtPrime.map_eq_maximalIdeal q A).le
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (algebraMap k A), CharP.cast_eq_zero, map_zero])
  let E := (MvPowerSeries.toAdicCompletionAlgEquiv σ k).toRingHom
  have comp : E.comp MvPolynomial.coeToMvPowerSeries.ringHom = algebraMap R (AdicCompletion m R) :=
    RingHom.ext fun a => MvPowerSeries.toAdicCompletion_coe a
  have mapped := Ideal.mem_map_of_mem E high
  rw [Ideal.map_map,comp,map_sub,map_pow] at mapped
  have val : E (f : MvPowerSeries σ k) = algebraMap R _ f := RingHom.congr_fun comp f
  rw [val] at mapped
  obtain ⟨x,mx⟩ := frobenius_local_ordinate p (Lipman.finite_frobenius_of_essFiniteType k A p)
    h m I inside f (E t) mapped
  exact clear_ordinate_denominators q I p (Fact.out : p.Prime).pos f x mx

/-- For a polynomial order-p coefficient, either finitely many point
blowups improve every geometric branch, or the improving formal curve
has polynomial base equations P,Q and translated ordinate dZ+b with d
invertible at the origin. Its equimultiplicity is certified algebraically. -/
theorem algebraic_order_p_point_or_curve (F : MvPolynomial (Fin 3) k)
    (ord : (prepared p (F : TernarySeries k)).order = p) :
    (∃ j, FinitePointImprovement.{u,v} p j (F : TernarySeries k)) ∨
    ∃ (j : Fin 3) (e : TernarySeries k ≃ₐ[k] TernarySeries k)
      (P Q d b : MvPolynomial (Fin 3) k),
      ImprovingCurveCoordinates.{u,v} p (F : TernarySeries k) j e ∧
      linearRow (P : TernarySeries k) ⨯₃ linearRow (Q : TernarySeries k) ≠ 0 ∧
      Ideal.span {(P : TernarySeries k),(Q : TernarySeries k)} =
        (Ideal.span (X '' (PointTransform.other j : Set (Fin 3)))).map e.symm.toRingHom ∧
      MvPolynomial.constantCoeff d ≠ 0 ∧ d^p*F-b^p ∈ Ideal.span {P,Q}^p := by
  obtain done | ⟨j,e,P,Q,good,ind,base,t,high⟩ := polynomial_point_or_curve.{u,v} p F ord
  · exact Or.inl done
  have gen : (Ideal.span {P,Q}^p).map MvPolynomial.coeToMvPowerSeries.ringHom =
      Ideal.span {(P : TernarySeries k),(Q : TernarySeries k)}^p := by
    rw [Ideal.map_pow,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    rfl
  obtain ⟨d,b,unit,certificate⟩ := polynomial_ordinate_descent p _ F t (gen.symm ▸ high)
  exact Or.inr ⟨j,e,P,Q,d,b,good,ind,base,unit,certificate⟩

end Resolution.Inseparable
