import research.Resolution.SurfaceModelDimension
import research.Resolution.TwoAffineSecondCohomology
import research.Resolution.DirectImageSingletonFiber

/-! The second cohomology of a local surface model finite over one blowup
vanishes. A model attaining the maximal first-cohomology length therefore
satisfies the first direct-image vanishing criterion of Stacks 0AXF. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace
universe u
attribute [local instance] HasExt.standard
variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
variable {Y : Scheme.{u}} [IsIntegral Y]

/-- A proper birational model finite over a single affine blowup of a
two-dimensional Noetherian local domain admits a two-affine cover. -/
theorem two_affines_finite_over_surface_blowup (dim : ringKrullDim A = 2) (J : Ideal A)
    (ν : Y ⟶ affineBlowup J) [IsFinite ν] (bir : Scheme.BirationalOver (ν ≫ affineBlowupMap J) (𝟙 _)) :
    ∃ U V : Y.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  let p := ν ≫ affineBlowupMap J
  have : IsProper (affineBlowupMap J) := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have : IsProper p := inferInstanceAs (IsProper (ν ≫ affineBlowupMap J))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian Y := {}
  apply two_affines_of_closed_fiber_curve p _ (surface_closed_fiber_dimension_le p bir dim)
  intro S fin
  obtain ⟨f,n,hf,pos,inside⟩ := projective_finite_points_basic_open (ReesAlgebra.homogeneousPart J) (fin.image ν)
  let U : (affineBlowup J).Opens := Proj.basicOpen (ReesAlgebra.homogeneousPart J) f
  have aff : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ hf pos
  exact ⟨ν ⁻¹ᵁ U,aff.preimage ν,fun x hx => inside ⟨x,hx,rfl⟩⟩

/-- The second structure-sheaf cohomology of every such model is zero. -/
theorem H2_zero_finite_over_surface_blowup (dim : ringKrullDim A = 2) (J : Ideal A)
    (ν : Y ⟶ affineBlowup J) [IsFinite ν] (bir : Scheme.BirationalOver (ν ≫ affineBlowupMap J) (𝟙 _))
    {B : Type u} [CommRing B] (a : B →+* Γ(Y,⊤))
    (x : Ext.{u+1} (unitSheaf (Opens.grothendieckTopology Y) B) (structureModule Y a) 2) : x = 0 := by
  obtain ⟨U,V,hU,hV,cover⟩ := two_affines_finite_over_surface_blowup dim J ν bir
  have : IsProper (affineBlowupMap J) := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from (ν ≫ affineBlowupMap J)]
    infer_instance
  exact two_affine_H2_zero a cover hU hV (hU.inf hV) x

/-- With a uniform genus bound, some normal model has vanishing first
derived direct image for every normal modification with singleton fibers
away from finitely many closed points. -/
theorem exists_model_vanishing_of_bounded_H1 (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    [IsIntegrallyClosed A] (dim : ringKrullDim A = 2) (bound : HasBoundedModelH1 A) :
    ∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of A)), IsProper p ∧
      Scheme.BirationalOver p (𝟙 _) ∧ (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) ∧
      ∀ {Z : Scheme.{u}} [IsIntegral Z] (r : Z ⟶ X) [IsProper r], Scheme.BirationalOver r (𝟙 _) →
        (∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) →
        (∃ T : Set X, T.Finite ∧ (∀ x ∈ T, IsClosed ({x} : Set X)) ∧ ∀ x ∉ T, ∃! y, r y = x) →
        IsZero (((pushModules r A).rightDerived 1).obj (structureModule Z (r.appTop.hom.comp (baseToGlobal p)))) := by
  obtain ⟨N,J,ne,fg,X,ix,ν,fin,bν,bir,norm,hmax,upper⟩ := exists_maximal_finite_over_blowup k bound
  let p := ν ≫ affineBlowupMap J
  have : IsProper (affineBlowupMap J) := affineBlowupMap_isProper _ fg
  have : IsProper p := inferInstanceAs (IsProper (ν ≫ affineBlowupMap J))
  refine ⟨X,ix,p,inferInstance,bir,norm,?_⟩
  intro Z iz r pr br nz hT
  obtain ⟨T,hfin,closed,fibers⟩ := hT
  have compbir : Scheme.BirationalOver (r ≫ p) (𝟙 _) := by
    obtain ⟨e,he⟩ := br
    apply Scheme.BirationalOver.trans (sY := p) _ bir
    refine ⟨e,?_⟩
    simpa only [Scheme.PartialIso.IsOver,Category.comp_id,Category.assoc,Category.id_comp] using
      congrArg (fun j => j ≫ p) he
  have top : r.appTop.hom.comp (baseToGlobal p) = baseToGlobal (r ≫ p) := by
    unfold baseToGlobal
    rw [Scheme.Hom.comp_appTop]
    rfl
  have finite : Module.length A (firstCohomology X A (structureModule X (baseToGlobal p))) ≠ ⊤ :=
    hmax ▸ (WithTop.coe_lt_top _).ne
  apply first_direct_image_zero_of_normal_modification r br norm (baseToGlobal p) finite _ _ T hfin closed fibers
  · apply le_antisymm (H1_length_le_of_modification r br norm _)
    rw [top]
    exact (upper (r ≫ p) compbir nz).trans_eq hmax.symm
  · exact H2_zero_finite_over_surface_blowup dim J ν bir _

end Resolution.Lipman
