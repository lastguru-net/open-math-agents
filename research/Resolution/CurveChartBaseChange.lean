import research.Resolution.AffineBlowupFlatBaseChange
import Mathlib.RingTheory.RingHom.Flat

/-! Flat base change of an affine blowup chart preserves compatible
residue-field evaluations, including when the exceptional generator
changes by a unit. -/
noncomputable section
namespace Resolution
open AlgebraicGeometry TensorProduct
variable {R S : Type*} [CommRing R] [CommRing S]

private theorem chart_map_of_associated (I : Ideal R) {a b : R} (ha : a∈I) (hb : b∈I) (ab : Associated a b) :
    ∃ f : affineBlowUpAlgebra I a →+* affineBlowUpAlgebra I b,
      f.comp (algebraMap R (affineBlowUpAlgebra I a))=algebraMap R (affineBlowUpAlgebra I b) := by
  let D := affineBlowUpAlgebra I b
  let j := algebraMap R D
  obtain ⟨u,eu⟩ := ab.symm
  have unit : IsUnit (j (u:R)) := u.isUnit.map j
  have regular : j a∈nonZeroDivisors D := by
    rw [← eu,map_mul]
    exact (nonZeroDivisors D).mul_mem (affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors (I := I) (a := b)) unit.mem_nonZeroDivisors
  have eq : I.map j=Ideal.span {j a} := by
    rw [← eu,map_mul,Ideal.span_singleton_mul_right_unit unit]
    exact affineBlowUpAlgebra.map_algebraMap_eq_span_singleton hb
  exact ⟨affineBlowUpAlgebra.lift j ha regular eq,affineBlowUpAlgebra.lift_comp_algebraMap j ha regular eq⟩

private theorem chart_end_eq_id (I : Ideal R) (a : R) (ha : a∈I) (f : affineBlowUpAlgebra I a →+* affineBlowUpAlgebra I a)
    (comm : f.comp (algebraMap R _) = algebraMap R _) : f=RingHom.id _ := by
  let j := algebraMap R (affineBlowUpAlgebra I a)
  have reg := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors (I := I) (a := a)
  have eq := affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha
  exact (affineBlowUpAlgebra.lift_unique j ha reg eq f comm).trans
    (affineBlowUpAlgebra.lift_unique j ha reg eq (RingHom.id _) (RingHom.id_comp j)).symm

/-- Associated generators have isomorphic affine blowup charts over R. -/
theorem chart_equiv_of_associated (I : Ideal R) {a b : R} (ha : a∈I) (hb : b∈I) (ab : Associated a b) :
    ∃ e : affineBlowUpAlgebra I a ≃+* affineBlowUpAlgebra I b,
      e.toRingHom.comp (algebraMap R (affineBlowUpAlgebra I a))=algebraMap R (affineBlowUpAlgebra I b) := by
  obtain ⟨f,hf⟩ := chart_map_of_associated I ha hb ab
  obtain ⟨g,hg⟩ := chart_map_of_associated I hb ha ab.symm
  have gf := chart_end_eq_id I a ha (g.comp f) (by rw [RingHom.comp_assoc,hf,hg])
  have fg := chart_end_eq_id I b hb (f.comp g) (by rw [RingHom.comp_assoc,hg,hf])
  exact ⟨RingEquiv.ofRingHom f g fg gf,hf⟩

/-- A compatible pair of evaluations of the old chart and the new base
extends to the base-changed chart. The exceptional parameter can be
specified up to an associate. -/
theorem compatible_chart_evaluations (f : R →+* S) (flat : f.Flat) (I : Ideal R) (a : R) (ha : a∈I)
    (J : Ideal S) (image : I.map f=J) (b : S) (hb : b∈J) (ab : Associated (f a) b) :
    let D := affineBlowUpAlgebra I a
    let T := affineBlowUpAlgebra J b
    ∃ j : D →+* T, j.comp (algebraMap R D)=(algebraMap S T).comp f ∧
      ∀ {K : Type*} [CommRing K] (β : D →+* K) (α : S →+* K), β.comp (algebraMap R D)=α.comp f →
        ∃ γ : T →+* K, γ.comp j=β ∧ γ.comp (algebraMap S T)=α := by
  subst J
  let := f.toAlgebra
  let : Module.Flat R S := flat
  let D := affineBlowUpAlgebra I a
  let J := I.map f
  let T := affineBlowUpAlgebra J b
  let U := affineBlowUpAlgebra J (f a)
  let d : D →ₐ[R] U := affineBlowUpAlgebra.baseChangeHom S a I
  obtain ⟨e,he⟩ := chart_equiv_of_associated J (Ideal.mem_map_of_mem f ha) hb ab
  let j := e.toRingHom.comp d.toRingHom
  have coeff (x : S) : e (algebraMap S U x)=algebraMap S T x := RingHom.congr_fun he x
  have comm (x : R) : d (algebraMap R D x)=algebraMap S U (f x) := d.commutes x
  refine ⟨j,RingHom.ext (fun x => (congrArg e (comm x)).trans (coeff (f x))),?_⟩
  intro K _ β α agree
  let := α.toAlgebra
  let := (α.comp f).toAlgebra
  have : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let β' : D →ₐ[R] K := ⟨β,fun r => RingHom.congr_fun agree r⟩
  let α' : S →ₐ[R] K := ⟨α,fun r => rfl⟩
  let g := Algebra.TensorProduct.lift α' β' (fun _ _ => Commute.all _ _)
  let t := AlgEquiv.ofBijective (affineBlowUpAlgebra.tensorHom S a I)
    (affineBlowUpAlgebra.tensorHom_bijective_of_flat S a I)
  let δ : U →+* K := g.toRingHom.comp t.symm.toRingHom
  let γ := δ.comp e.symm.toRingHom
  have eval (x : S) (z : D) : δ (algebraMap S U x*d z)=α x*β z := by
    change g (t.symm (algebraMap S U x*d z))=_
    have pair : t (x ⊗ₜ[R] z)=algebraMap S U x*d z := affineBlowUpAlgebra.tensorHom_tmul S a I x z
    rw [← pair]
    rw [t.symm_apply_apply]; exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
  refine ⟨γ,RingHom.ext (fun z => ?_),RingHom.ext (fun x => ?_)⟩
  · change δ (e.symm (e (d z)))=β z
    rw [e.symm_apply_apply]; simpa using eval 1 z
  · change δ (e.symm (algebraMap S T x))=α x
    rw [← coeff,e.symm_apply_apply]; simpa using eval x 1

end Resolution
