import research.Resolution.EquimultipleCurveDifferentials
import research.Resolution.OrderPPointOrCurve

/-! A two-generator equimultiple ideal of an order-p pure equation is
uniquely determined by two ordinary derivatives. For a polynomial input
this identifies the formal base curve ideal by polynomial equations. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Matrix PointTransform IsLocalRing
open scoped Matrix
universe u v
variable {k : Type u} [Field k]

private theorem linearRow_combination (r s a b : TernarySeries k) (ca : constantCoeff a = 0)
    (cb : constantCoeff b = 0) (i : Fin 3) :
    linearRow (r*a+s*b) i = constantCoeff r*linearRow a i+constantCoeff s*linearRow b i := by
  simp [linearRow,Derivation.leibniz,smul_eq_mul,ca,cb]

/-- Independent linear parts of two members of a two-generated ideal in
the maximal ideal imply that those members generate it. -/
theorem span_pair_of_independent_linear_parts (a b f g : TernarySeries k)
    (ca : constantCoeff a = 0) (cb : constantCoeff b = 0)
    (hf : f ∈ Ideal.span {a,b}) (hg : g ∈ Ideal.span {a,b})
    (independent : linearRow f ⨯₃ linearRow g ≠ 0) : Ideal.span {f,g} = Ideal.span {a,b} := by
  obtain ⟨r,s,rf⟩ := Ideal.mem_span_pair.mp hf
  obtain ⟨u,v,ug⟩ := Ideal.mem_span_pair.mp hg
  let D := r*v-s*u
  have det : linearRow f ⨯₃ linearRow g = constantCoeff D • (linearRow a ⨯₃ linearRow b) := by
    ext i
    rw [← rf,← ug]
    fin_cases i <;> simp [cross_apply,linearRow_combination r s a b ca cb,linearRow_combination u v a b ca cb,D] <;> ring
  have unit : IsUnit D := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr fun z =>
    independent (det.trans (by rw [z,zero_smul])))
  let J := Ideal.span {f,g}
  have fm : f ∈ J := Ideal.subset_span (by simp)
  have gm : g ∈ J := Ideal.subset_span (by simp)
  have am : a ∈ J := by
    apply (J.unit_mul_mem_iff_mem unit).mp
    have h := J.sub_mem (J.mul_mem_left v fm) (J.mul_mem_left s gm)
    convert h using 1
    rw [← rf,← ug]
    dsimp [D]
    ring
  have bm : b ∈ J := by
    apply (J.unit_mul_mem_iff_mem unit).mp
    have h := J.sub_mem (J.mul_mem_left r gm) (J.mul_mem_left u fm)
    convert h using 1
    rw [← rf,← ug]
    dsimp [D]
    ring
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ (rfl | h)
    · exact hf
    · exact Set.mem_singleton_iff.mp h ▸ hg
  · rintro _ (rfl | h)
    · exact am
    · exact Set.mem_singleton_iff.mp h ▸ bm

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- One pair of polynomial derivatives, chosen from the original input,
generates every two-generated equimultiple formal base ideal at the origin. -/
theorem polynomial_equimultiple_ideal (F : MvPolynomial (Fin 3) k)
    (ord : (prepared p (F : TernarySeries k)).order = p) :
    ∃ P Q : MvPolynomial (Fin 3) k, linearRow (P : TernarySeries k) ⨯₃ linearRow (Q : TernarySeries k) ≠ 0 ∧
      ∀ a b t : TernarySeries k, constantCoeff a = 0 → constantCoeff b = 0 →
        (F : TernarySeries k)-t^p ∈ Ideal.span {a,b}^p →
          Ideal.span {(P : TernarySeries k),(Q : TernarySeries k)} = Ideal.span {a,b} := by
  obtain ⟨u,v,_,_,ind,univ⟩ := independent_equimultiple_equations p _ ord
  obtain ⟨P,hP⟩ := iteratedPartial_polynomial u F
  obtain ⟨Q,hQ⟩ := iteratedPartial_polynomial v F
  rw [← hP,← hQ] at univ ind
  refine ⟨P,Q,ind,fun a b t ca cb high => ?_⟩
  obtain ⟨pm,qm⟩ := univ (Ideal.span {a,b}) t high
  exact span_pair_of_independent_linear_parts a b _ _ ca cb pm qm ind

/-- An equimultiple formal coordinate curve gives two parameters in the
original coordinates and a translated ordinate with the same ideal order. -/
theorem formal_curve_equimultiple_data (m : ℕ) (f : TernarySeries k) (j : Fin 3)
    (e : TernarySeries k ≃ₐ[k] TernarySeries k)
    (inCenter : CenterOrderAtLeast (other j) m (prepared p (e f))) :
    ∃ a b t : TernarySeries k, constantCoeff a = 0 ∧ constantCoeff b = 0 ∧
      (Ideal.span (X '' (other j : Set (Fin 3)))).map e.symm.toRingHom = Ideal.span {a,b} ∧
      f-t^p ∈ Ideal.span {a,b}^m := by
  obtain ⟨l,i,il,pair⟩ : ∃ l i : Fin 3, i ≠ l ∧ insert l ({i} : Finset (Fin 3)) = other j := by
    fin_cases j <;> decide
  let a := e.symm (X l)
  let b := e.symm (X i)
  let I := Ideal.span {a,b}
  have ca (s : Fin 3) : constantCoeff (e.symm (X s)) = 0 := by
    by_contra non
    have unit := (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr non)).map e.toRingHom
    change IsUnit (e (e.symm (X s))) at unit
    rw [e.apply_symm_apply,isUnit_iff_constantCoeff,constantCoeff_X] at unit
    exact not_isUnit_zero unit
  have pairSet : (other j : Set (Fin 3)) = insert l {i} := by simp [← pair]
  have image : (Ideal.span (X '' (other j : Set (Fin 3)))).map e.symm.toRingHom = I := by
    rw [pairSet,Set.image_insert_eq,Set.image_singleton,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    rfl
  rw [← pair] at inCenter
  have mem := (centerOrder_iff_ideal_power {i} l (by simpa using Ne.symm il) m _).mp inCenter
  let t := e.symm (rootPart p (e f))
  have lift : f-t^p ∈ I^m := by
    have h := Ideal.mem_map_of_mem e.symm.toRingHom mem
    rw [Ideal.map_pow] at h
    have id : (Ideal.span (X '' insert l (({i} : Finset (Fin 3)) : Set (Fin 3)))).map e.symm.toRingHom = I := by
      simpa only [Finset.coe_singleton,← pairSet] using image
    rw [id] at h
    change e.symm (e f - (rootPart p (e f)) ^ p) ∈ I ^ m at h
    rwa [map_sub, map_pow, e.symm_apply_apply] at h
  exact ⟨a,b,t,ca l,ca i,image,lift⟩

/-- For polynomial input, even the formal-curve alternative has a base
ideal generated by two polynomials with independent linear terms. -/
theorem polynomial_point_or_curve (F : MvPolynomial (Fin 3) k)
    (ord : (prepared p (F : TernarySeries k)).order = p) :
    (∃ j, FinitePointImprovement.{u,v} p j (F : TernarySeries k)) ∨
    ∃ (j : Fin 3) (e : TernarySeries k ≃ₐ[k] TernarySeries k) (P Q : MvPolynomial (Fin 3) k),
      ImprovingCurveCoordinates.{u,v} p (F : TernarySeries k) j e ∧
      linearRow (P : TernarySeries k) ⨯₃ linearRow (Q : TernarySeries k) ≠ 0 ∧
      let I := Ideal.span {(P : TernarySeries k),(Q : TernarySeries k)}
      I = (Ideal.span (X '' (other j : Set (Fin 3)))).map e.symm.toRingHom ∧
      ∃ t : TernarySeries k, (F : TernarySeries k)-t^p ∈ I^p := by
  obtain done | ⟨j,e,good⟩ := order_p_point_or_curve.{u,v} p _ ord
  · exact Or.inl done
  obtain ⟨P,Q,ind,identify⟩ := polynomial_equimultiple_ideal p F ord
  refine Or.inr ⟨j,e,P,Q,good,ind,?_⟩
  obtain ⟨a,b,t,ca,cb,image,lift⟩ := formal_curve_equimultiple_data p p (F : TernarySeries k) j e good.1
  have exactI := identify a b t ca cb lift
  exact ⟨exactI.trans image.symm,t,exactI.symm ▸ lift⟩

end Resolution.Inseparable
