import research.Resolution.FiniteNormalModels
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Comparing finite normalizations via their dominant field-valued points. -/

/- Criteria for a model over an affine domain to be birational, using a
point valued in its fraction field. -/
noncomputable section LipmanAffineGenericPoint
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped nonZeroDivisors
universe u
variable {A : Type u} [CommRing A] [IsDomain A] {X : Scheme.{u}} [IsIntegral X]
attribute [local instance] nonemptyTop

theorem generic_comp_affine (p : X ⟶ Spec (.of A)) :
    (X.fromSpecStalk (genericPoint X) ≫ p) = Spec.map (CommRingCat.ofHom (scalarFunctionField p)) := by
  have eq : p = (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (baseToGlobal p))) := by
    change p = (X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop))
    rw [Spec.map_comp,← Category.assoc,← Scheme.toSpecΓ_naturality,Category.assoc,toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]
  calc
    _ = _ := congrArg (X.fromSpecStalk (genericPoint X) ≫ ·) eq
    _ = _ := by rw [← Category.assoc,Scheme.fromSpecStalk_toSpecΓ,← Spec.map_comp]; rfl

theorem birational_over_affine_of_fraction_point (q : X ⟶ Spec (.of A)) [LocallyOfFiniteType q] [IsSeparated q]
    (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
    (g : Spec (.of K) ⟶ X) [IsDominant g] (w : (g ≫ q) = Spec.map (CommRingCat.ofHom (algebraMap A K))) :
    Scheme.BirationalOver q (𝟙 _) := by
  let S := Spec (.of A)
  letI : Algebra A S.functionField := (StructureSheaf.toStalk A (genericPoint S)).hom.toAlgebra
  have : IsFractionRing A S.functionField := functionField_isFractionRing_of_affine (.of A)
  let e := IsLocalization.algEquiv A⁰ K S.functionField
  let v := Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)
  have iso : IsIso v := by
    let inv := Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom)
    refine ⟨inv,?_,?_⟩
    · change (Spec.map _ ≫ Spec.map _) = _
      rw [← Spec.map_comp,Spec.map_eq_id]
      ext a
      exact e.apply_symm_apply a
    · change (Spec.map _ ≫ Spec.map _) = _
      rw [← Spec.map_comp,Spec.map_eq_id]
      ext a
      exact e.symm_apply_apply a
  apply birational_of_dominant_generic_section q (v ≫ g)
  rw [Category.assoc,w,Spec.fromSpecStalk_eq']
  change (Spec.map _ ≫ Spec.map _) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  exact e.commutes a

variable (p : X ⟶ Spec (.of A)) [UniversallyClosed p] (bp : Scheme.BirationalOver p (𝟙 _))
    (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]

include bp in
theorem exists_fraction_generic_equiv : ∃ v : X.functionField ≃+* K,
    (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ X.fromSpecStalk (genericPoint X) ≫ p) =
      Spec.map (CommRingCat.ofHom (algebraMap A K)) := by
  letI := (scalarFunctionField p).toAlgebra
  have := birational_functionField p bp
  let v := IsLocalization.algEquiv A⁰ X.functionField K
  refine ⟨v.toRingEquiv,?_⟩
  rw [generic_comp_affine,← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  exact v.commutes a

end Resolution.Lipman
end LipmanAffineGenericPoint

/- Relative normalization gives a finite diagram over a finite map of bases. -/
noncomputable section LipmanFieldDiagram
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

variable {T A B : Scheme.{u}} (p : T ⟶ A) [IsProper p] (m : B ⟶ A) [IsFinite m]
    {K L : Type u} [Field K] [Field L] (j : Spec (.of L) ⟶ Spec (.of K)) [IsDominant j]
    (a : Spec (.of K) ⟶ T) [QuasiCompact a] [QuasiSeparated a] (b : Spec (.of L) ⟶ T) [QuasiCompact b] [QuasiSeparated b]
    (h : b = (j ≫ a)) (s : Spec (.of L) ⟶ B) (sq : (b ≫ p) = (s ≫ m))
    [IsFinite a.fromNormalization] [IsFinite b.fromNormalization]

include h sq in
theorem finite_comparison_of_field_points :
    ∃ (d : b.normalization ⟶ a.normalization) (q : b.normalization ⟶ B),
      IsFinite d ∧ IsDominant d ∧ IsProper q ∧ (d ≫ a.fromNormalization) = b.fromNormalization ∧
      (b.toNormalization ≫ q) = s ∧ (q ≫ m) = (b.fromNormalization ≫ p) := by
  let d := b.normalizationDesc (j ≫ a.toNormalization) a.fromNormalization (by simpa using h)
  have dp : (d ≫ a.fromNormalization) = b.fromNormalization := b.normalizationDesc_comp ..
  have : IsFinite (d ≫ a.fromNormalization) := dp ▸ inferInstanceAs (IsFinite b.fromNormalization)
  have df : IsFinite d := IsFinite.of_comp d a.fromNormalization
  have jh : (b.toNormalization ≫ d) = (j ≫ a.toNormalization) := b.toNormalization_normalizationDesc ..
  have : IsDominant (b.toNormalization ≫ d) := jh ▸ inferInstanceAs (IsDominant (j ≫ a.toNormalization))
  have dd := IsDominant.of_comp b.toNormalization d
  let u := pullback.lift b s sq
  let t := pullback.fst p m
  let e := b.normalizationDesc u t (pullback.lift_fst ..).symm
  let q := e ≫ pullback.snd p m
  have et : (e ≫ t) = b.fromNormalization := b.normalizationDesc_comp ..
  have eb : (b.toNormalization ≫ e) = u := b.toNormalization_normalizationDesc ..
  have qm : (q ≫ m) = (b.fromNormalization ≫ p) := by
    change ((e ≫ pullback.snd p m) ≫ m) = _
    rw [Category.assoc,← pullback.condition,← Category.assoc,et]
  have : IsProper (q ≫ m) := qm ▸ inferInstanceAs (IsProper (b.fromNormalization ≫ p))
  refine ⟨d,q,df,dd,IsProper.of_comp q m,dp,?_,qm⟩
  change (b.toNormalization ≫ e ≫ pullback.snd p m) = s
  rw [← Category.assoc,eb,pullback.lift_snd]

end Resolution.Lipman
end LipmanFieldDiagram
