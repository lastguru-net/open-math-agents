import research.Resolution.AlgebraicOrderPCurve

/-! The improving formal center, including its ordinate in the cover,
is the extension of a single ideal in the polynomial ambient four-space. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Matrix PointTransform
open scoped Matrix
universe u v
variable {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Adjoining an equation differing from a unit multiple of another
equation by a member of the given ideal generates the same ideal. -/
private theorem sup_span_of_unit_congruence {A : Type*} [CommRing A] (I : Ideal A)
    {z y d : A} (unit : IsUnit d) (err : y-d*z ∈ I) :
    I ⊔ Ideal.span {y} = I ⊔ Ideal.span {z} := by
  apply le_antisymm <;> refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · have hz : z ∈ I ⊔ Ideal.span {z} := (le_sup_right : Ideal.span {z} ≤ I ⊔ _) (Ideal.mem_span_singleton_self z)
    exact sub_add_cancel y (d*z) ▸ (I ⊔ Ideal.span {z}).add_mem ((le_sup_left : I ≤ I ⊔ _) err)
      ((I ⊔ Ideal.span {z}).mul_mem_left d hz)
  · have hy : y ∈ I ⊔ Ideal.span {y} := (le_sup_right : Ideal.span {y} ≤ I ⊔ _) (Ideal.mem_span_singleton_self y)
    apply ((I ⊔ Ideal.span {y}).unit_mul_mem_iff_mem unit).mp
    exact sub_sub_cancel y (d*z) ▸ (I ⊔ Ideal.span {y}).sub_mem hy ((le_sup_left : I ≤ I ⊔ _) err)

omit [PerfectField k] in
private theorem curve_root_mem (j : Fin 3) (s : TernarySeries k)
    (high : s^p ∈ Ideal.span (X '' (other j : Set (Fin 3)))^p) :
    s ∈ Ideal.span (X '' (other j : Set (Fin 3))) := by
  obtain ⟨l,i,il,pair⟩ : ∃ l i : Fin 3, l ∉ ({i} : Finset (Fin 3)) ∧ insert l {i} = other j := by
    fin_cases j <;> decide
  have ps : (other j : Set (Fin 3)) = insert l (({i} : Finset (Fin 3)) : Set (Fin 3)) := by
    simp [← pair]
  rw [ps] at high ⊢
  have large := (centerOrder_iff_ideal_power {i} l il p _).mpr high
  rw [← pow_one (Ideal.span _)]
  apply (centerOrder_iff_ideal_power {i} l il 1 s).mp
  intro d hd
  have nz : coeff (p • d) (s^p) ≠ 0 := by rw [coeff_pow_at_multiple]; exact pow_ne_zero _ hd
  have bound := large _ nz
  simp only [Finsupp.smul_apply,smul_eq_mul,← Finset.mul_sum] at bound
  by_contra! zero
  have z : ∑ a ∈ insert l {i}, d a = 0 := by omega
  rw [z,mul_zero] at bound
  exact (Fact.out : p.Prime).pos.not_ge bound

/-- The ideal defining the graph of the curve in polynomial four-space. -/
def ordinateCurveIdeal {R : Type*} [CommRing R] (I : Ideal R) (d b : R) :
    Ideal (Polynomial R) := I.map Polynomial.C ⊔ Ideal.span {Polynomial.C d*Polynomial.X+Polynomial.C b}

private theorem cover_center_eq (F P Q d b : MvPolynomial (Fin 3) k) (j : Fin 3)
    (e : TernarySeries k ≃ₐ[k] TernarySeries k)
    (good : ImprovingCurveCoordinates.{u,v} p (F : TernarySeries k) j e)
    (base : Ideal.span {(P : TernarySeries k),(Q : TernarySeries k)} =
      (Ideal.span (X '' (other j : Set (Fin 3)))).map e.symm.toRingHom)
    (unit : MvPolynomial.constantCoeff d ≠ 0) (certificate : d^p*F-b^p ∈ Ideal.span {P,Q}^p) :
    let φ := e.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom
    let J : Ideal (TernarySeries k) := Ideal.span (X '' (other j : Set (Fin 3)))
    (ordinateCurveIdeal (Ideal.span {P,Q}) d b).map (Polynomial.mapRingHom φ) =
      ordinateCurveIdeal J 1 (rootPart p (φ F)) := by
  let φ := e.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom
  let J : Ideal (TernarySeries k) := Ideal.span (X '' (other j : Set (Fin 3)))
  let T := rootPart p (φ F)
  have mapped : (Ideal.span {P,Q}).map φ = J := by
    rw [show φ = e.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom from rfl,← Ideal.map_map,
      Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    change (Ideal.span {(P : TernarySeries k),(Q : TernarySeries k)}).map _ = _
    rw [base,Ideal.map_map]
    have inv : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ := RingHom.ext e.apply_symm_apply
    rw [inv,Ideal.map_id]
  have either := good.1
  obtain ⟨l,i,il,pair⟩ : ∃ l i : Fin 3, l ∉ ({i} : Finset (Fin 3)) ∧ insert l {i} = other j := by
    fin_cases j <;> decide
  rw [← pair] at either
  have high : φ F-T^p ∈ J^p := by
    have mem := (centerOrder_iff_ideal_power {i} l il p _).mp either
    change prepared p (e (F : TernarySeries k)) ∈ J^p
    simpa only [J,← pair,Finset.coe_insert] using mem
  have algebraic := Ideal.mem_map_of_mem φ certificate
  rw [Ideal.map_pow,mapped,map_sub,map_mul,map_pow,map_pow] at algebraic
  have err : φ b-φ d*T ∈ J := by
    apply curve_root_mem p j
    have : CharP (TernarySeries k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
    rw [sub_pow_char,mul_pow]
    convert (J^p).sub_mem ((J^p).mul_mem_left ((φ d)^p) high) algebraic using 1
    ring
  have non : IsUnit (φ d) := by
    apply IsUnit.map e.toRingHom
    apply isUnit_iff_constantCoeff.mpr
    exact isUnit_iff_ne_zero.mpr unit
  let ψ := Polynomial.mapRingHom φ
  have comm : ψ.comp Polynomial.C = Polynomial.C.comp φ := RingHom.ext fun _ => Polynomial.map_C φ
  change (ordinateCurveIdeal (Ideal.span {P,Q}) d b).map ψ = ordinateCurveIdeal J 1 T
  unfold ordinateCurveIdeal
  rw [Ideal.map_sup,Ideal.map_map,comm,← Ideal.map_map,mapped,Ideal.map_span ψ,Set.image_singleton,Polynomial.C_1,one_mul]
  change J.map Polynomial.C ⊔ Ideal.span {Polynomial.map φ (Polynomial.C d * Polynomial.X + Polynomial.C b)} = _
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C]
  apply sup_span_of_unit_congruence (J.map Polynomial.C) (non.map Polynomial.C)
  convert Ideal.mem_map_of_mem Polynomial.C err using 1
  rw [map_sub,map_mul]
  ring

/-- The full algebraic hypersurface equation has multiplicity at least p
along the algebraic center on the principal open where d is invertible. -/
theorem ordinateCurveIdeal_equimultiple {R : Type*} [CommRing R] [CharP R p]
    (I : Ideal R) (d b F : R) (certificate : d^p*F-b^p ∈ I^p) :
    Polynomial.C d^p * ArtinSchreier.coverPolynomial p 0 F ∈ (ordinateCurveIdeal I d b)^p := by
  let J := ordinateCurveIdeal I d b
  let X := (Polynomial.X : Polynomial R)
  let g := Polynomial.C d*X + Polynomial.C b
  have gm : g ∈ J := (le_sup_right : Ideal.span {g} ≤ J) (Ideal.mem_span_singleton_self g)
  have rem := Ideal.mem_map_of_mem (Polynomial.C : R →+* Polynomial R) certificate
  rw [Ideal.map_pow] at rem
  have r : Polynomial.C (d^p*F-b^p) ∈ J^p :=
    (Ideal.pow_right_mono (show I.map Polynomial.C ≤ J from le_sup_left) p) rem
  have eq : Polynomial.C d^p * ArtinSchreier.coverPolynomial p 0 F = g^p + Polynomial.C (d^p*F-b^p) := by
    simp only [g,X,ArtinSchreier.coverPolynomial,map_zero,zero_mul,sub_zero,add_pow_char,mul_pow,map_sub,map_mul,map_pow]
    ring
  exact eq ▸ (J^p).add_mem (Ideal.pow_mem_pow gm p) r

/-- The curve alternative gives a polynomial ideal in the original
ambient four-space that becomes the actual improving graph center under
completion and change of formal base coordinates. -/
theorem polynomial_ambient_point_or_curve (F : MvPolynomial (Fin 3) k)
    (ord : (prepared p (F : TernarySeries k)).order = p) :
    (∃ j, FinitePointImprovement.{u,v} p j (F : TernarySeries k)) ∨
    ∃ (j : Fin 3) (e : TernarySeries k ≃ₐ[k] TernarySeries k) (P Q d b : MvPolynomial (Fin 3) k),
      ImprovingCurveCoordinates.{u,v} p (F : TernarySeries k) j e ∧
      linearRow (P : TernarySeries k) ⨯₃ linearRow (Q : TernarySeries k) ≠ 0 ∧
      MvPolynomial.constantCoeff d ≠ 0 ∧ d^p*F-b^p ∈ Ideal.span {P,Q}^p ∧
      let H := ordinateCurveIdeal (Ideal.span {P,Q}) d b
      let φ := e.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom
      let J := Ideal.span (X '' (other j : Set (Fin 3)))
      Polynomial.C d^p * ArtinSchreier.coverPolynomial p 0 F ∈ H^p ∧
        H.map (Polynomial.mapRingHom φ) = ordinateCurveIdeal J 1 (rootPart p (φ F)) := by
  obtain done | ⟨j,e,P,Q,d,b,good,ind,base,unit,cert⟩ := algebraic_order_p_point_or_curve.{u,v} p F ord
  · exact Or.inl done
  exact Or.inr ⟨j,e,P,Q,d,b,good,ind,unit,cert,ordinateCurveIdeal_equimultiple p _ _ _ _ cert,
    cover_center_eq p F P Q d b j e good base unit cert⟩

end Resolution.Inseparable
