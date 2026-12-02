import research.Resolution.LipmanSurfaceBound
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-! Finite normal models in finite separable extensions of the function field.
The initial generic-point identifications are from Singularity.Curves.Resolution. -/

namespace Singularity.Curves
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
section Generic

variable (X : Scheme.{u}) [IsIntegral X]

/-- The morphism from the spectrum of the function field to `X`. -/
noncomputable abbrev genericHom : Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

lemma genericPoint_mem (U : X.Opens) [h : Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using h)

lemma genericHom_preimage (U : X.Opens) [Nonempty U] : genericHom X ⁻¹ᵁ U = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  have : y = IsLocalRing.closedPoint X.functionField :=
    Subsingleton.elim (α := PrimeSpectrum X.functionField) _ _
  subst this
  change X.fromSpecStalk (genericPoint X) (IsLocalRing.closedPoint _) ∈ U
  rw [Scheme.fromSpecStalk_closedPoint]
  exact genericPoint_mem X U

/-- The sections of `Spec K` over the preimage of `U` are the function field `K`. -/
noncomputable def genericIso (U : X.Opens) [Nonempty U] :
    X.functionField ≅ Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U) :=
  (Scheme.ΓSpecIso _).symm ≪≫
    (Spec X.functionField).presheaf.mapIso (eqToIso (genericHom_preimage X U)).op

lemma genericHom_app (U : X.Opens) [Nonempty U] :
    (genericHom X).app U = X.germToFunctionField U ≫ (genericIso X U).hom := by
  rw [Scheme.fromSpecStalk_app (genericPoint_mem X U)]
  simp only [genericIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
  rfl

end Generic
end Singularity.Curves

/- Sections on the relative normalization of an integral scheme in a finite
extension of its function field, and finiteness over an essentially finite
type base. -/
noncomputable section LipmanFieldNormalization
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Singularity.Curves
open scoped nonZeroDivisors
universe u
variable {X : Scheme.{u}} [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

abbrev extensionPoint : Spec (.of L) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫ genericHom X

instance extensionPoint_quasiCompact : QuasiCompact (extensionPoint (X := X) L) :=
  quasiCompact_of_noetherianSpace_source _

private def fullSectionsIso (D : CommRingCat.{u}) (V : (Spec D).Opens) (h : V = ⊤) : D ≅ Γ(Spec D,V) :=
  (Scheme.ΓSpecIso D).symm ≪≫ (Spec D).presheaf.mapIso (eqToIso h).op

private theorem fullSectionsIso_natural {D T : CommRingCat.{u}} (a : D ⟶ T) (V : (Spec D).Opens) (h : V = ⊤) :
    ((fullSectionsIso D V h).hom ≫ (Spec.map a).app V) = (a ≫
      (fullSectionsIso T (Spec.map a ⁻¹ᵁ V) (by rw [h]; rfl)).hom) := by
  subst V
  change ((Scheme.ΓSpecIso D).inv ≫ (Spec.map a).appTop) = (a ≫ (Scheme.ΓSpecIso T).inv ≫ _)
  have E : (Spec T).presheaf.map ((eqToIso (show Spec.map a ⁻¹ᵁ ⊤ = ⊤ by rfl)).op.hom) = 𝟙 _ := (Spec T).presheaf.map_id _
  erw [Functor.mapIso_hom,E,Category.comp_id]
  exact (Scheme.ΓSpecIso_inv_naturality a).symm

abbrev extensionGenericIso (U : X.Opens) [Nonempty U] : CommRingCat.of L ≅ Γ(Spec (.of L), extensionPoint (X := X) L ⁻¹ᵁ U) :=
  fullSectionsIso _ _ (by change Spec.map _ ⁻¹ᵁ (genericHom X ⁻¹ᵁ U) = ⊤; rw [genericHom_preimage]; rfl)

theorem extensionPoint_app (U : X.Opens) [Nonempty U] :
    (extensionPoint (X := X) L).app U = (X.germToFunctionField U ≫ CommRingCat.ofHom (algebraMap X.functionField L) ≫
       (extensionGenericIso L U).hom) := by
  change ((Spec.map _ ≫ genericHom X).app U) = _
  rw [Scheme.Hom.comp_app,genericHom_app,Category.assoc]
  exact congrArg (X.germToFunctionField U ≫ ·) (fullSectionsIso_natural _ _ (genericHom_preimage X U))

abbrev affineFieldAlgebra (U : X.Opens) [Nonempty U] : Algebra Γ(X,U) L :=
  ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra

def extensionSectionEquiv (U : X.Opens) [Nonempty U] :
    letI := affineFieldAlgebra L U
    letI := ((extensionPoint (X := X) L).app U).hom.toAlgebra
    L ≃ₐ[Γ(X,U)] Γ(Spec (.of L),extensionPoint (X := X) L ⁻¹ᵁ U) := by
  letI := affineFieldAlgebra L U
  letI := ((extensionPoint (X := X) L).app U).hom.toAlgebra
  refine AlgEquiv.ofRingEquiv (f := (extensionGenericIso L U).commRingCatIsoToRingEquiv) (fun a => ?_)
  change _ = (extensionPoint (X := X) L).app U a
  rw [extensionPoint_app]
  rfl

def normalizedAffineEquiv (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := affineFieldAlgebra L U
    integralClosure Γ(X,U) L ≃+* Γ((extensionPoint (X := X) L).normalization,(extensionPoint (X := X) L).fromNormalization ⁻¹ᵁ U) := by
  letI := affineFieldAlgebra L U
  letI := ((extensionPoint (X := X) L).app U).hom.toAlgebra
  exact ((extensionSectionEquiv L U).mapIntegralClosure.toRingEquiv).trans
    ((extensionPoint (X := X) L).normalizationObjIso hU).commRingCatIsoToRingEquiv.symm

end Resolution.Lipman
end LipmanFieldNormalization

/- A finite separable extension of the function field gives a finite normal
model for schemes essentially of finite type over a field. -/
noncomputable section LipmanFiniteNormalization
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Singularity.Curves
open scoped nonZeroDivisors
universe u
variable {X : Scheme.{u}} [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
    [FiniteDimensional X.functionField L]

private theorem affineFieldTower (U : X.Opens) [Nonempty U] :
    letI := affineFieldAlgebra L U
    IsScalarTower Γ(X,U) X.functionField L :=
  letI := affineFieldAlgebra L U
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem normal_field_normalization (y : (extensionPoint (X := X) L).normalization) :
    IsIntegrallyClosed ((extensionPoint (X := X) L).normalization.presheaf.stalk y) := by
  let ν := (extensionPoint (X := X) L).fromNormalization
  obtain ⟨_,⟨U,hU,rfl⟩,hy,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ν y)) isOpen_univ
  have : Nonempty U := ⟨⟨ν y,hy⟩⟩
  letI := affineFieldAlgebra L U
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := affineFieldTower L U
  have := integralClosure.isIntegrallyClosedOfFiniteExtension (R := Γ(X,U)) X.functionField (L := L)
  have := IsIntegrallyClosed.of_equiv (normalizedAffineEquiv L U hU)
  have : Nonempty (ν ⁻¹ᵁ U) := ⟨⟨y,hy⟩⟩
  have hV : IsAffineOpen (ν ⁻¹ᵁ U) := hU.preimage ν
  let := ((extensionPoint (X := X) L).normalization).presheaf.algebra_section_stalk (U := ν ⁻¹ᵁ U) ⟨y,hy⟩
  have := hV.isLocalization_stalk ⟨y,hy⟩
  exact isIntegrallyClosed_of_isLocalization (R := Γ((extensionPoint (X := X) L).normalization,ν ⁻¹ᵁ U)) _ (hV.primeIdealOf ⟨y,hy⟩).asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors _)

variable [Algebra.IsSeparable X.functionField L]
variable {A : Type u} [CommRing A] (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (s : X ⟶ Spec (.of A)) [LocallyOfFiniteType s]

include k s in
private theorem closure_finite_on_affine (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := affineFieldAlgebra L U
    Module.Finite Γ(X,U) (integralClosure Γ(X,U) L) := by
  let R := Γ(X,U)
  letI := affineFieldAlgebra L U
  let α := ((Scheme.ΓSpecIso (.of A)).inv ≫ s.appLE ⊤ U (by simp)).hom
  letI : Algebra A R := α.toAlgebra
  have : Algebra.FiniteType A R := by
    have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) s ‹_› ⟨⊤,isAffineOpen_top _⟩ ⟨U,hU⟩ (by simp)
    exact RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).2)
  letI : Algebra k R := (α.comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType k R := Algebra.EssFiniteType.comp k A R
  have : IsNoetherianRing R := Algebra.EssFiniteType.isNoetherianRing k R
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := affineFieldTower L U
  have := finite_normalization_essential_domain k R
  have finite : Module.Finite R (integralClosure R X.functionField) :=
    Module.Finite.equiv (IsLocalization.algEquiv R⁰ (FractionRing R) X.functionField).mapIntegralClosure.toLinearEquiv
  exact Singularity.Algebra.finite_integralClosure_of_tower R X.functionField X.functionField L finite

include k s in
theorem finite_field_normalization : IsFinite (extensionPoint (X := X) L).fromNormalization := by
  let f := extensionPoint (X := X) L
  refine ⟨fun U hU => ?_⟩
  rcases isEmpty_or_nonempty U with he | h
  · have eq : U = ⊥ := by ext x; exact ⟨fun hx => (he.false ⟨x,hx⟩).elim,False.elim⟩
    subst U
    have : Subsingleton Γ(f.normalization,f.fromNormalization ⁻¹ᵁ ⊥) := inferInstanceAs (Subsingleton Γ(f.normalization,⊥))
    exact RingHom.Finite.of_surjective _ fun y => ⟨0,Subsingleton.elim _ _⟩
  · rw [Scheme.Hom.fromNormalization_app _ hU]
    letI := affineFieldAlgebra L U
    letI := (f.app U).hom.toAlgebra
    have H := closure_finite_on_affine L k s U hU
    have H' := Module.Finite.equiv (extensionSectionEquiv L U).mapIntegralClosure.toLinearEquiv
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (f.normalizationObjIso hU).inv).2) (RingHom.finite_algebraMap.mpr H')

end Resolution.Lipman
end LipmanFiniteNormalization

/- A separated morphism with a dominant section over the generic point
is birational. -/
noncomputable section LipmanGenericSection
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u

theorem birational_of_dominant_generic_section {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y]
    (q : Y ⟶ S) [IsSeparated q] [LocallyOfFiniteType q] (g : Spec S.functionField ⟶ Y) [IsDominant g]
    (w : (g ≫ q) = S.fromSpecStalk (genericPoint S)) : Scheme.BirationalOver q (𝟙 S) := by
  have hw : (g ≫ q) = (S.fromSpecStalk _ ≫ 𝟙 _) := w.trans (Category.comp_id _).symm
  let P := Scheme.PartialMap.ofFromSpecStalk (𝟙 S) q g hw
  let U := P.domain
  let W := q ⁻¹ᵁ U
  have hη : genericPoint S ∈ U := Scheme.PartialMap.mem_domain_ofFromSpecStalk ..
  have fac : (P.hom ≫ q) = U.ι := (Scheme.PartialMap.ofFromSpecStalk_comp (𝟙 S) q g hw).trans (Category.comp_id _)
  have hg : (U.fromSpecStalkOfMem _ hη ≫ P.hom) = g := Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk ..
  have : IsDominant (U.fromSpecStalkOfMem _ hη ≫ P.hom) := hg ▸ inferInstanceAs (IsDominant g)
  have dom : IsDominant P.hom := IsDominant.of_comp (U.fromSpecStalkOfMem _ hη) P.hom
  have inc : Set.range P.hom ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change q (P.hom x) ∈ U
    exact (show q (P.hom x) = U.ι x from congrArg (fun (t : U.toScheme ⟶ S) => t x) fac) ▸ x.property
  let j := IsOpenImmersion.lift W.ι P.hom inc
  have hj : (j ≫ W.ι) = P.hom := IsOpenImmersion.lift_fac ..
  have : IsDominant j := by
    constructor
    apply W.ι.isOpenEmbedding.isInducing.dense_iff.mpr
    intro x
    rw [← Set.range_comp]
    exact (show DenseRange (j ≫ W.ι) from hj ▸ P.hom.denseRange) (W.ι x)
  let r := q ∣_ U
  have right : (j ≫ r) = 𝟙 _ := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc,morphismRestrict_ι,← Category.assoc,hj,fac,Category.id_comp]
  have left : (r ≫ j) = 𝟙 _ := by
    apply (cancel_mono W.ι).mp
    refine ext_of_isDominant_of_isSeparated q ?_ j ?_
    · simp only [Category.assoc,Category.id_comp,hj,fac,morphismRestrict_ι,r,W]
    · rw [← Category.assoc j,← Category.assoc j r,right,Category.id_comp,Category.id_comp]
  have : IsIso r := ⟨j,left,right⟩
  have dw : Dense (W : Set Y) := W.isOpen.dense ⟨_,(Set.mem_range.mp (inc ⟨⟨_,hη⟩,rfl⟩)).choose.property⟩
  refine ⟨⟨W,dw,U,P.dense_domain,asIso r⟩,?_⟩
  change (r ≫ U.ι ≫ 𝟙 _) = (W.ι ≫ q)
  rw [Category.comp_id,morphismRestrict_ι]

end Resolution.Lipman
end LipmanGenericSection

/- Right cancellation of birationality for proper modifications. -/
noncomputable section LipmanBirationalCancellation
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u

private theorem restrict_iso_smaller {X Y : Scheme.{u}} (f : X ⟶ Y) {U W : Y.Opens} (h : U ≤ W)
    [IsIso (f ∣_ W)] : IsIso (f ∣_ U) := by
  let e := morphismRestrictRestrict f W (W.ι ⁻¹ᵁ U)
  have he : W.ι ''ᵁ (W.ι ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
  rw [← MorphismProperty.isomorphisms.iff,
    ← (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (e ≪≫ morphismRestrictEq f he)]
  exact inferInstanceAs (IsIso ((f ∣_ W) ∣_ (W.ι ⁻¹ᵁ U)))

theorem birational_over_of_composite {X Y S : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral S]
    (r : X ⟶ Y) (q : Y ⟶ S) [IsProper q] [IsProper (r ≫ q)]
    (bq : Scheme.BirationalOver q (𝟙 _)) (b : Scheme.BirationalOver (r ≫ q) (𝟙 _)) :
    Scheme.BirationalOver r (𝟙 _) := by
  obtain ⟨U,du,iu⟩ := exists_dense_isIso_restriction q bq
  obtain ⟨V,dv,iv⟩ := exists_dense_isIso_restriction (r ≫ q) b
  let W := U ⊓ V
  have hw : (W : Set S).Nonempty := ⟨genericPoint S,
    (genericPoint_specializes _).mem_open U.isOpen du.nonempty.choose_spec,
    (genericPoint_specializes _).mem_open V.isOpen dv.nonempty.choose_spec⟩
  let T := q ⁻¹ᵁ W
  obtain ⟨x,hx⟩ := (Scheme.surjective_of_birationalOver_id (r ≫ q) b) hw.choose
  have hx' : x ∈ r ⁻¹ᵁ T := by
    change (r ≫ q) x ∈ W
    rw [hx]
    exact hw.choose_spec
  have iq : IsIso (q ∣_ W) := restrict_iso_smaller q inf_le_left
  have ic : IsIso ((r ≫ q) ∣_ W) := restrict_iso_smaller (r ≫ q) inf_le_right
  rw [morphismRestrict_comp] at ic
  have ic' : IsIso ((r ∣_ T) ≫ (q ∣_ W)) := ic
  have ir : IsIso (r ∣_ T) := IsIso.of_isIso_comp_right (r ∣_ T) (q ∣_ W)
  refine ⟨⟨r ⁻¹ᵁ T,(r ⁻¹ᵁ T).isOpen.dense ⟨x,hx'⟩,T,T.isOpen.dense ⟨r x,hx'⟩,asIso (r ∣_ T)⟩,?_⟩
  change ((r ∣_ T) ≫ T.ι ≫ 𝟙 _) = ((r ⁻¹ᵁ T).ι ≫ r)
  rw [Category.comp_id,morphismRestrict_ι]

end Resolution.Lipman
end LipmanBirationalCancellation
