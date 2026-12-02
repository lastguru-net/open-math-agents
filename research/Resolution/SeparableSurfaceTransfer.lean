import research.Resolution.NormalComparisonDiagram
import research.Resolution.BlowupModelExtension
import research.Resolution.LipmanModelComparison

/-! Finite comparison diagrams and transfer of bounded first cohomology. -/

/- Simultaneous normal modifications in two fraction fields over a common
proper birational model of the base. -/
noncomputable section NormalizedDiagram
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Singularity.Curves TopologicalSpace
open scoped nonZeroDivisors
universe u

theorem exists_normal_finite_diagram (k A B K L : Type u) [Field k] [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra A B] [Module.Finite A B] [Algebra k A] [Algebra.EssFiniteType k A]
    [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A L] [Algebra K L]
    [IsFractionRing A K] [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {T : Scheme.{u}} [IsIntegral T] (p : T ⟶ Spec (.of A)) [IsProper p] (bp : Scheme.BirationalOver p (𝟙 _)) :
    ∃ (X Z : Scheme.{u}) (_ : IsIntegral X) (_ : IsIntegral Z)
      (x : X ⟶ T) (z : Z ⟶ T) (d : Z ⟶ X) (q : Z ⟶ Spec (.of B)),
      IsFinite x ∧ IsFinite z ∧ IsFinite d ∧ IsDominant d ∧ IsProper q ∧ (d ≫ x) = z ∧
      (q ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) = (z ≫ p) ∧
      Scheme.BirationalOver (x ≫ p) (𝟙 _) ∧ Scheme.BirationalOver q (𝟙 _) ∧
      (∀ y : X, IsIntegrallyClosed (X.presheaf.stalk y)) ∧ (∀ y : Z, IsIntegrallyClosed (Z.presheaf.stalk y)) := by
  letI := (scalarFunctionField p).toAlgebra
  have := birational_functionField p bp
  let v := IsLocalization.algEquiv A⁰ T.functionField K
  let σ := (algebraMap K L).comp v.toRingEquiv.toRingHom
  letI : Algebra T.functionField L := σ.toAlgebra
  have sq : (algebraMap T.functionField L).comp v.symm.toRingEquiv.toRingHom =
      (RingEquiv.refl L).toRingHom.comp (algebraMap K L) := by ext a; exact congrArg (algebraMap K L) (v.apply_symm_apply a)
  have := Module.Finite.of_equiv_equiv v.symm.toRingEquiv (RingEquiv.refl L) sq
  have := Algebra.IsSeparable.of_equiv_equiv v.symm.toRingEquiv (RingEquiv.refl L) sq
  let a := extensionPoint (X := T) T.functionField
  let b := extensionPoint (X := T) L
  let j := Spec.map (CommRingCat.ofHom σ)
  let s := Spec.map (CommRingCat.ofHom (algebraMap B L))
  let m := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have fm : IsFinite m := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have dj : IsDominant j := by
    constructor
    change DenseRange (PrimeSpectrum.comap σ)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,(RingHom.injective_iff_ker_eq_bot _).mp σ.injective]
    exact bot_le
  have aa : a = genericHom T := by
    change (Spec.map _ ≫ _) = _
    have id : CommRingCat.ofHom (algebraMap T.functionField T.functionField) = 𝟙 T.functionField := rfl
    erw [id,Spec.map_id,Category.id_comp]
  have ba : b = (j ≫ a) := by rw [aa]
  have ap : (a ≫ p) = Spec.map (CommRingCat.ofHom (algebraMap A T.functionField)) := aa ▸ generic_comp_affine p
  have bm : (b ≫ p) = (s ≫ m) := by
    rw [ba,Category.assoc,ap]
    change (Spec.map _ ≫ Spec.map _) = (Spec.map _ ≫ Spec.map _)
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    ext u
    change algebraMap K L (v (algebraMap A T.functionField u)) = algebraMap B L (algebraMap A B u)
    rw [v.commutes,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  have fa : IsFinite a.fromNormalization := finite_field_normalization T.functionField k p
  have fb : IsFinite b.fromNormalization := finite_field_normalization L k p
  obtain ⟨d,q,fd,dd,pq,dx,bq,qm⟩ := finite_comparison_of_field_points p m j a b ba s bm
  have aeq : (a.toNormalization ≫ a.fromNormalization ≫ p) = Spec.map (CommRingCat.ofHom (algebraMap A T.functionField)) := by
    rw [← Category.assoc,Scheme.Hom.toNormalization_fromNormalization,ap]
  refine ⟨a.normalization,b.normalization,inferInstance,inferInstance,a.fromNormalization,b.fromNormalization,d,q,
    fa,fb,fd,dd,pq,dx,qm,?_,?_,normal_field_normalization T.functionField,normal_field_normalization L⟩
  · exact birational_over_affine_of_fraction_point _ T.functionField a.toNormalization aeq
  · exact birational_over_affine_of_fraction_point q L b.toNormalization bq

end Resolution.Lipman
end NormalizedDiagram

noncomputable section Cofinal
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
universe u

theorem cofinal_finite_models_of_separable (k A B K L : Type u) [Field k] [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra A B] [Module.Finite A B] [Algebra k A] [Algebra.EssFiniteType k A]
    [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A L] [Algebra K L]
    [IsFractionRing A K] [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] : HasCofinalFiniteModels A B := by
  have : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing k A
  have : Algebra.IsAlgebraic A L := ⟨fun t => (IsFractionRing.isAlgebraic_iff A K L).mpr (Algebra.IsAlgebraic.isAlgebraic t)⟩
  have inj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  let m := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have fm : IsFinite m := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let s := Spec.map (CommRingCat.ofHom (algebraMap B L))
  have sm : (s ≫ m) = Spec.map (CommRingCat.ofHom (algebraMap A L)) := by
    change (Spec.map _ ≫ Spec.map _) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq A B L).symm)
  intro Y _ q _ bq _
  obtain ⟨i,di,iw⟩ := genericPoint_on_birationalModel q bq L
  have iw' : (i ≫ q ≫ m) = Spec.map (CommRingCat.ofHom (algebraMap A L)) := by rw [← Category.assoc,iw]; exact sm
  obtain ⟨J,ne,fg,it,pt,bt,H⟩ := exists_blowup_dominating_proper_model inj (q ≫ m) i iw'
  let π := affineBlowupMap J
  obtain ⟨X,Z,ix,iz,x,z,d,t,fx,fz,fd,dd,proper,dx,tm,bx,bt',nx,nz⟩ := exists_normal_finite_diagram k A B K L π bt
  obtain ⟨v,ve⟩ := exists_fraction_generic_equiv t bt' L
  let j := Spec.map (CommRingCat.ofHom v.toRingHom)
  let g := Z.fromSpecStalk (genericPoint Z)
  have dj : IsDominant j := by
    constructor
    change DenseRange (PrimeSpectrum.comap v.toRingHom)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,(RingHom.injective_iff_ker_eq_bot v.toRingHom).mp v.injective]
    exact bot_le
  have dg : IsDominant g := dominant_fromSpecStalk Z _
  have ve' : (j ≫ g ≫ t) = s := ve
  have compat : (j ≫ g ≫ z ≫ π) = Spec.map (CommRingCat.ofHom (algebraMap A L)) := by
    rw [← tm,← Category.assoc g,← Category.assoc j,ve',sm]
  obtain ⟨r,pr,rgen,commutes⟩ := H z v compat nz
  have rt : (r ≫ q) = t := by
    apply ext_of_isDominant (j ≫ g)
    rw [Category.assoc,Category.assoc,← Category.assoc g r,← Category.assoc j,rgen,iw,ve']
  have br : Scheme.BirationalOver (r ≫ q) (𝟙 _) := rt ▸ bt'
  refine ⟨X,Z,ix,iz,x ≫ π,r,d,inferInstance,pr,fd,dd,?_,bx,br,birational_over_of_composite r q bq br,nx,nz⟩
  rw [← Category.assoc,dx,rt,tm]

/-- The uniform-bound transfer of Stacks 0AXL for normal local surfaces
essentially of finite type over fields. -/
theorem bounded_model_H1_of_finite_separable (k k' A B K L : Type u) [Field k] [Field k']
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [IsLocalRing A] [IsLocalRing B]
    [IsIntegrallyClosed B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Finite A B]
    [Algebra k A] [Algebra.EssFiniteType k A] [Algebra k' B] [Algebra.EssFiniteType k' B]
    (dim : (maximalIdeal B).height = 2)
    [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A L] [Algebra K L]
    [IsFractionRing A K] [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (hA : HasBoundedModelH1 A) : HasBoundedModelH1 B :=
  bounded_model_H1_of_cofinal k' A B K L dim (cofinal_finite_models_of_separable k A B K L) hA

end Resolution.Lipman
end Cofinal
