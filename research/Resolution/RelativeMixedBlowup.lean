import research.Resolution.RelativeOrdinateChart
import research.Resolution.AlgebraicMixedCurveBlowup
import Mathlib.RingTheory.Polynomial.Quotient

/-! The base-direction charts of a mixed cover with a regular ordinate
are actual monic covers of the charts of the base blowup. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable AlgebraicGeometry Polynomial
universe u

private theorem transverse_monic {T D : Type*} [CommRing T] [CommRing D]
    (e : T ≃+* Polynomial D) (a : T) (b : D) (image : e a=C b)
    (G : T) (v : Polynomial D) (unit : IsUnit v) (P : Polynomial D) (monic : P.Monic)
    (eq : e G=v*P) :
    Ideal.Quotient.mk (Ideal.span {a}) G ∈ nonZeroDivisors _ := by
  let I := Ideal.span {b}
  let J := I.map (C : D →+* Polynomial D)
  have ideals : J=(Ideal.span {a}).map e.toRingHom := by
    simp [J,I,Ideal.map_span,Set.image_singleton,image]
  let q := Ideal.quotientEquiv (Ideal.span {a}) J e ideals
  let h := q.trans I.polynomialQuotientEquivQuotientPolynomial.symm
  apply mem_nonZeroDivisors_of_injective (f := h.toRingHom) h.injective
  change I.polynomialQuotientEquivQuotientPolynomial.symm (Ideal.Quotient.mk J (e G))∈_
  rw [Ideal.polynomialQuotientEquivQuotientPolynomial_symm_mk,eq,Polynomial.map_mul]
  exact (nonZeroDivisors _).mul_mem
    (unit.map (Polynomial.mapRingHom (Ideal.Quotient.mk I))).mem_nonZeroDivisors
    ((monic.map _).mem_nonZeroDivisors)

private theorem chart_division {R : Type*} [CommRing R] (I : Ideal R) (a : R) (ha : a∈I)
    (n : ℕ) {x : R} (hx : x∈I^n) :
    let j := algebraMap R (affineBlowUpAlgebra I a)
    ∃ y, j x=(j a)^n*y := by
  intro j
  have mem := Ideal.mem_map_of_mem j hx
  rwa [Ideal.map_pow,affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at mem

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each base chart of the blowup of the cover is a monic mixed
hypersurface over the corresponding blowup chart of the base ideal.
The equivalence respects the original coefficients and sends the
old center ordinate to the exceptional parameter times the new root. -/
theorem relative_mixed_blowup_chart {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (I : Ideal R) (a : R) (ha : a∈I) (M F z d : R) (unit : IsUnit d)
    (lin : (d:R)^(p-1)*M∈I^(p-1)) (con : (d:R)^p*F-z^p+(d:R)^(p-1)*M*z∈I^p) :
    let D : Type u := affineBlowUpAlgebra I a
    let j := algebraMap R D
    let G := coverPolynomial p M F
    let π := AdjoinRoot.mk G
    let H := ordinateCurveIdeal I (d:R) z
    let B := affineBlowUpAlgebra (H.map π) (π (C a))
    let g := algebraMap (AdjoinRoot G) B
    ∃ m f : D, j ((d:R)^(p-1)*M)=(j a)^(p-1)*m ∧
      j ((d:R)^p*F-z^p+(d:R)^(p-1)*M*z)=(j a)^p*f ∧
      ∃ E : B ≃+* AdjoinRoot (coverPolynomial p m f),
        (∀ x : R, E (g (π (C x)))=AdjoinRoot.of (coverPolynomial p m f) (j x)) ∧
        E (g (π (C (d:R)*X+C z)))=AdjoinRoot.of (coverPolynomial p m f) (j a)*AdjoinRoot.root (coverPolynomial p m f) := by
  obtain ⟨d,rfl⟩ := unit
  intro D j G π H B g
  let : Semiring D := (inferInstance : CommRing D).toSemiring
  let T : Type u := affineBlowUpAlgebra H (C a)
  let t := algebraMap (Polynomial R) T
  have ha' : C a∈H := (le_sup_left : I.map C ≤ H) (Ideal.mem_map_of_mem C ha)
  obtain ⟨e,coef,ordinate⟩ := relative_ordinate_chart I a ha d z
  obtain ⟨m,hm⟩ := chart_division I a ha (p-1) lin
  obtain ⟨f,hf⟩ := chart_division I a ha p con
  let P := coverPolynomial p m f
  let U := (Units.map ((C : D →+* Polynomial D).comp j).toMonoidHom d)^p
  have unitEq : e (t (C (d:R)^p))=(U:Polynomial D) := by rw [map_pow,map_pow,coef]; rfl
  have pred : (C (j a))^(p-1)*C (j a)=(C (j a))^p := by
    rw [← pow_succ,Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero]
  have scaled : (U:Polynomial D)*e (t G)=(C (j a))^p*P := by
    let μ := e.toRingHom.comp t
    let s : Polynomial R := C (d:R)*X+C z
    let L := (d:R)^(p-1)*M
    let A := (d:R)^p*F-z^p+(d:R)^(p-1)*M*z
    have id : μ (C (d:R)^p*G)=μ (s^p-C L*s+C A) :=
      congrArg μ (mixed_ordinate_identity p M F (d:R) z)
    have μC (x : R) : μ (C x)=C (j x) := coef x
    have μs : μ s=C (j a)*X := ordinate
    rw [map_mul,show μ (C (d:R)^p)=(U:Polynomial D) from unitEq,map_add,map_sub,map_pow,map_mul,
      μs,μC,μC,show j L=(j a)^(p-1)*m from hm,show j A=(j a)^p*f from hf,map_mul,map_mul,
      map_pow,map_pow] at id
    change (U:Polynomial D)*μ G=_
    rw [id]
    change _ = (C (j a))^p*(X^p-C m*X+C f)
    rw [mul_pow]
    linear_combination -(C m*X)*pred
  let Γ := e.symm ((↑U⁻¹:Polynomial D)*P)
  have γeq : e Γ=(↑U⁻¹:Polynomial D)*P := e.apply_symm_apply _
  have div : t G=(t (C a))^p*Γ := by
    apply e.injective
    rw [map_mul,map_pow,coef,γeq]
    calc
      e (t G)=(↑U⁻¹:Polynomial D)*((U:Polynomial D)*e (t G)) := by rw [← mul_assoc,U.inv_mul,one_mul]
      _=_ := by rw [scaled]; ring
  have monic : P.Monic := by
    cases subsingleton_or_nontrivial D with
    | inl h => exact Subsingleton.elim _ _
    | inr h => exact (monic_coverPolynomial p (Fact.out : p.Prime).one_lt m f).1
  have regular := transverse_monic e (t (C a)) (j a) (coef a) Γ _ U⁻¹.isUnit P monic γeq
  obtain ⟨equiv,he⟩ := Lipman.hypersurface_blowup_chart_equiv ha' G p Γ div regular
  have ideals : Ideal.span {P}=(Ideal.span {Γ}).map e.toRingHom := by
    rw [Ideal.map_span,Set.image_singleton]
    change Ideal.span {P}=Ideal.span {e Γ}
    rw [γeq,mul_comm,Ideal.span_singleton_mul_right_unit U⁻¹.isUnit]
  let q := Ideal.quotientEquiv (Ideal.span {Γ}) (Ideal.span {P}) e ideals
  let E : B ≃+* AdjoinRoot P := equiv.symm.trans q
  have Ebase (v : Polynomial R) : E (g (π v))=AdjoinRoot.mk P (e (t v)) := by
    let x := Ideal.Quotient.mk (Ideal.span {Γ}) (t v)
    have back : equiv.symm (g (π v))=x := (congrArg equiv.symm (he v)).symm.trans (equiv.symm_apply_apply x)
    exact congrArg q back
  refine ⟨m,f,hm,hf,E,fun x => ?_,?_⟩
  · exact (Ebase (C x)).trans (congrArg (AdjoinRoot.mk P) (coef x))
  · exact (Ebase _).trans ((congrArg (AdjoinRoot.mk P) ordinate).trans ((AdjoinRoot.mk P).map_mul _ _))

end Resolution.ArtinSchreier
