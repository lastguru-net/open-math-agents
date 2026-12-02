import research.Resolution.BirationalDimension
import research.Resolution.ClosedFiberAffineCover
import research.Resolution.LipmanSurfaceBound

/-! The dimension of a proper birational model of a Noetherian domain
is at most the dimension of its base. For a two-dimensional local base,
the closed fiber has dimension at most one. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Order
universe u
attribute [local instance] nonemptyTop

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] {X : Scheme.{u}} [IsIntegral X]
variable (p : X ⟶ Spec (.of A)) [IsProper p] (bir : Scheme.BirationalOver p (𝟙 _))

include bir in
private theorem affine_model_dimension_le (U : X.Opens) [Nonempty U] (aff : IsAffineOpen U) :
    topologicalKrullDim U ≤ ringKrullDim A := by
  let K := X.functionField
  let : Algebra A K := (scalarFunctionField p).toAlgebra
  have : IsFractionRing A K := birational_functionField p bir
  let α := ((Scheme.ΓSpecIso (.of A)).inv ≫ p.appLE ⊤ U (by simp)).hom
  let : Algebra A Γ(X,U) := α.toAlgebra
  have : Algebra.FiniteType A Γ(X,U) := by
    have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) p inferInstance ⟨⊤,isAffineOpen_top _⟩ ⟨U,aff⟩ (by simp)
    exact RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).2)
  have : IsScalarTower A Γ(X,U) K := by
    apply IsScalarTower.of_algebraMap_eq
    intro t
    exact (ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE (show U ≤ ⊤ from le_top)) _ _)
      (baseToGlobal p t)).symm
  have inject : Function.Injective (algebraMap A Γ(X,U)) :=
    Function.Injective.of_comp (f := algebraMap Γ(X,U) K) (by
      change Function.Injective ((algebraMap Γ(X,U) K).comp (algebraMap A Γ(X,U)))
      rw [← IsScalarTower.algebraMap_eq]
      exact IsFractionRing.injective A K)
  have alg (x : Γ(X,U)) : IsAlgebraic A x := by
    apply (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom A Γ(X,U) K) (X.germToFunctionField_injective U)).mp
    exact (IsFractionRing.isAlgebraic_iff A K K).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  have b := finite_type_algebraic_dimension_le A Γ(X,U) inject alg
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X,U)] at b
  exact (IsHomeomorph.topologicalKrullDim_eq _ aff.isoSpec.hom.homeomorph.isHomeomorph).le.trans b

attribute [local instance] specializationOrder in
private theorem coheight_le_open_dimension {T : Type*} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    {U : Set T} (openU : IsOpen U) {x : T} (hx : x ∈ U) :
    (coheight x : WithBot ℕ∞) ≤ topologicalKrullDim U := by
  have : QuasiSober U := openU.isOpenEmbedding_subtypeVal.quasiSober
  let y : U := ⟨x,hx⟩
  change (coheight y.val : WithBot ℕ∞) ≤ krullDim (IrreducibleCloseds U)
  rw [openU.isOpenEmbedding_subtypeVal.coheight_eq (x := y) Subtype.val,
    @krullDim_eq_of_orderIso _ U _ (specializationOrder U).toPreorder (irreducibleSetEquivPoints (α := U))]
  exact @coheight_le_krullDim U (specializationOrder U).toPreorder y

attribute [local instance] specializationOrder in
include bir in
/-- A proper birational model of an integral affine Noetherian scheme
cannot have greater dimension than the base. -/
theorem birational_model_dimension_le : topologicalKrullDim X ≤ ringKrullDim A := by
  change krullDim (IrreducibleCloseds X) ≤ _
  rw [krullDim_eq_of_orderIso irreducibleSetEquivPoints,krullDim_eq_iSup_coheight]
  apply iSup_le
  intro x
  obtain ⟨_,⟨U,aff,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x,hx⟩⟩
  exact (coheight_le_open_dimension U.isOpen hx).trans (affine_model_dimension_le p bir U aff)

include bir in
/-- Over a two-dimensional local domain, a proper birational model has a
closed fiber of dimension at most one. -/
theorem surface_closed_fiber_dimension_le [IsLocalRing A] (dim : ringKrullDim A = 2) :
    topologicalKrullDim {x : X | p x = IsLocalRing.closedPoint A} ≤ 1 := by
  have : Surjective p := ⟨Scheme.surjective_of_birationalOver_id p bir⟩
  have miss : p (genericPoint X) ≠ IsLocalRing.closedPoint A := by
    rw [image_generic,genericPoint_eq_bot_of_affine]
    intro e
    have field := (IsLocalRing.isField_iff_maximalIdeal_eq (R := A)).mpr (congrArg PrimeSpectrum.asIdeal e).symm
    exact (by decide : (0 : WithBot ℕ∞) ≠ 2) ((ringKrullDim_eq_zero_of_isField field).symm.trans dim)
  apply closed_dimension_drop ((IsLocalRing.isClosed_singleton_closedPoint (R := A)).preimage p.continuous) _ 1
  · exact (birational_model_dimension_le p bir).trans_eq dim
  · intro x hx
    rw [genericPoints_eq_singleton] at hx
    exact (Set.mem_singleton_iff.mp hx) ▸ miss

end Resolution.Lipman
