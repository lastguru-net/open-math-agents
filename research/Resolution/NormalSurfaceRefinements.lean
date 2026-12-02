import research.Resolution.MaximalSurfaceVanishing
import research.Resolution.ExceptionalSurfaceValues
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! Maximality of the first cohomology of a normal local surface model
forces vanishing of the first derived direct image on every normal refinement. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u

/-- A finite fiber of a proper birational morphism to a normal integral
scheme has a neighborhood over which the morphism is an isomorphism. -/
theorem normal_modification_iso_near_finite_fiber {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (r : Z ⟶ X) [IsProper r] (bir : Scheme.BirationalOver r (𝟙 _))
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (x : X) (finite : (r ⁻¹' {x}).Finite) :
    ∃ D : X.Opens, x ∈ D ∧ IsIso (r ∣_ D) := by
  obtain ⟨V,hx,fin⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton r x finite
  let x' : V := ⟨x,hx⟩
  obtain ⟨_,⟨W,affW,rfl⟩,mem,_⟩ := V.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x') isOpen_univ
  let D := V.ι ''ᵁ W
  have affD : IsAffineOpen D := affW.image_of_isOpenImmersion V.ι
  have : IsFinite (r ∣_ D) := (MorphismProperty.arrow_mk_iso_iff (show MorphismProperty Scheme from @IsFinite) (morphismRestrictRestrict r V W)).mp
    (inferInstance : IsFinite (r ∣_ V ∣_ W))
  have : IsAffine D.toScheme := affD
  have : IsAffine (r ⁻¹ᵁ D).toScheme := isAffine_of_isAffineHom (r ∣_ D)
  have iso : IsIso (r.app (D.ι ''ᵁ ⊤)) := (ConcreteCategory.isIso_iff_bijective _).mpr
    (bijective_app_of_normal_modification r bir normal (D.ι_image_top.symm ▸ affD))
  have isoApp : IsIso (r ∣_ D).appTop := by
    rw [morphismRestrict_appTop]
    let e := image_morphismRestrict_preimage r D ⊤
    exact (asIso (r.app (D.ι ''ᵁ ⊤)) ≪≫ Z.presheaf.mapIso (eqToIso e).op).isIso_hom
  refine ⟨D,V.mem_ι_image_iff.mpr mem,?_⟩
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (arrowIsoSpecΓOfIsAffine (r ∣_ D))).mpr (inferInstanceAs (IsIso (Spec.map (r ∣_ D).appTop)))

/-- On a proper birational morphism from an integral Noetherian surface
to a normal integral scheme, all fibers away from finitely many closed
points are singletons. -/
theorem normal_surface_fibers_singleton_off_finite {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    [NoetherianSpace Z] (r : Z ⟶ X) [IsProper r] (bir : Scheme.BirationalOver r (𝟙 _))
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (dim : topologicalKrullDim Z ≤ 2) :
    ∃ T : Set X, T.Finite ∧ (∀ x ∈ T, IsClosed ({x} : Set X)) ∧ ∀ x ∉ T, ∃! y, r y = x := by
  obtain ⟨finite,closed⟩ := infinite_surface_fibers_finite_closed r bir dim
  refine ⟨_,finite,closed,?_⟩
  intro x hx
  obtain ⟨D,hD,iso⟩ := normal_modification_iso_near_finite_fiber r bir normal x (not_not.mp hx)
  obtain ⟨y,eq⟩ := Scheme.surjective_of_birationalOver_id r bir x
  exact ⟨y,eq,fun z hz => fiber_subsingleton_of_restrict_iso r D x hD hz eq⟩

/-- A normal two-dimensional Noetherian local domain essentially of finite
type over a field and with bounded first-cohomology lengths admits a
normal model on which every normal proper birational refinement has
zero first derived direct image of its structure sheaf. -/
theorem exists_model_all_normal_refinements_R1_zero {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : ringKrullDim A = 2) (bound : HasBoundedModelH1 A) :
    ∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of A)), IsProper p ∧
      Scheme.BirationalOver p (𝟙 _) ∧ (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) ∧
      ∀ {Z : Scheme.{u}} [IsIntegral Z] (r : Z ⟶ X) [IsProper r], Scheme.BirationalOver r (𝟙 _) →
        (∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) →
        IsZero (((pushModules r A).rightDerived 1).obj (structureModule Z (r.appTop.hom.comp (baseToGlobal p)))) := by
  obtain ⟨X,ix,p,pp,bp,norm,vanish⟩ := exists_model_vanishing_of_bounded_H1 k dim bound
  refine ⟨X,ix,p,pp,bp,norm,?_⟩
  intro Z iz r pr br nz
  have compbir : Scheme.BirationalOver (r ≫ p) (𝟙 _) := by
    obtain ⟨e,he⟩ := br
    apply Scheme.BirationalOver.trans (sY := p) _ bp
    refine ⟨e,?_⟩
    simpa only [Scheme.PartialIso.IsOver,Category.comp_id,Category.assoc,Category.id_comp] using
      congrArg (fun j => j ≫ p) he
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (r ≫ p)
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (r ≫ p)
  have : IsNoetherian Z := {}
  exact vanish r br nz (normal_surface_fibers_singleton_off_finite r br norm
    ((birational_model_dimension_le (r ≫ p) compbir).trans_eq dim))

end Resolution.Lipman
