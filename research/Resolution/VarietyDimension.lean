import research.Resolution.SurfaceModelDimension
import Hironaka.Algebra.Local.IntegralKrullDim
import Hironaka.Algebra.RegularSmooth.Stalk
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.KrullDimension.Field

/-! The dimension of a nonempty affine chart of an integral variety
depends only on its function field. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
universe u

/-- Dimension of an affine domain of finite type over a field in terms of
the transcendence degree of its fraction field, via Noether normalization. -/
theorem ringKrullDim_eq_trdeg_fraction_field (k A K : Type u) [Field k] [CommRing A] [IsDomain A]
    [Field K] [Algebra k A] [Algebra.FiniteType k A] [Algebra A K] [IsFractionRing A K]
    [Algebra k K] [IsScalarTower k A K] :
    ringKrullDim A = (Algebra.trdeg k K).toNat := by
  obtain ⟨n,g,inj,int⟩ := exists_integral_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin n) k
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun t => (g.commutes t).symm
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  have : Algebra.IsIntegral P A := ⟨int⟩
  have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have tr : Algebra.trdeg k K = n := by
    rw [← trdeg_add_eq k A (A := K),trdeg_eq_zero (R := A) (A := K),add_zero,
      ← trdeg_add_eq k P (A := A),trdeg_eq_zero (R := P) (A := A),add_zero]
    simp [P,MvPolynomial.trdeg_of_isDomain]
  rw [tr,IsLocalRing.ringKrullDim_eq_of_isIntegral_of_injective g.toRingHom int inj,
    MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]
  simp

/-- Affine coordinate rings of all nonempty affine opens of an integral
variety have the same dimension. -/
theorem affine_open_dimension_eq_trdeg (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (U : X.Opens) (aff : IsAffineOpen U) [Nonempty U] :
    letI := s.stalkAlgebra (genericPoint X)
    topologicalKrullDim U = (Algebra.trdeg k X.functionField).toNat := by
  let := s.sectionsAlgebra U
  let := s.stalkAlgebra (genericPoint X)
  have : Algebra.FiniteType k Γ(X,U) := s.finiteType_sectionsAlgebra aff
  have := functionField_isFractionRing_of_isAffineOpen X U aff
  have : IsScalarTower k Γ(X,U) X.functionField := s.isScalarTower_sectionsAlgebra_stalk U
    (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U)))
  calc
    topologicalKrullDim U = topologicalKrullDim (PrimeSpectrum Γ(X,U)) :=
      IsHomeomorph.topologicalKrullDim_eq _ aff.isoSpec.hom.homeomorph.isHomeomorph
    _ = _ := (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X,U)).trans
      (ringKrullDim_eq_trdeg_fraction_field k Γ(X,U) X.functionField)

/-- Each nonempty affine open already has the full dimension of an
integral scheme locally of finite type over a field. -/
theorem dimension_eq_nonempty_affine_open (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (U : X.Opens) (aff : IsAffineOpen U) [Nonempty U] :
    topologicalKrullDim X = topologicalKrullDim U := by
  refine le_antisymm ?_ U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le
  let := specializationOrder X
  change krullDim (IrreducibleCloseds X) ≤ _
  rw [krullDim_eq_of_orderIso irreducibleSetEquivPoints,krullDim_eq_iSup_coheight]
  apply iSup_le
  intro x
  obtain ⟨_,⟨V,hV,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty V := ⟨⟨x,hx⟩⟩
  exact (Lipman.coheight_le_open_dimension V.isOpen hx).trans_eq
    ((affine_open_dimension_eq_trdeg k s V hV).trans (affine_open_dimension_eq_trdeg k s U aff).symm)

/-- A nonempty open subvariety of an integral variety has the same dimension. -/
theorem dimension_eq_of_open_immersion (k : Type u) [Field k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (j : X ⟶ Y) [IsOpenImmersion j] : topologicalKrullDim X = topologicalKrullDim Y := by
  obtain ⟨_,⟨U,aff,rfl⟩,mem,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint X)) isOpen_univ
  let W : X.Opens := U
  have : Nonempty W := ⟨⟨_,mem⟩⟩
  have : IsAffine W.toScheme := aff
  let a := W.ι ≫ j
  have : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (W.ι ≫ j))
  have : Nonempty a.opensRange.toScheme := Nonempty.map a.isoOpensRange.hom (inferInstance : Nonempty W.toScheme)
  exact (dimension_eq_nonempty_affine_open k (j ≫ s) W aff).trans
    ((IsHomeomorph.topologicalKrullDim_eq _ a.isoOpensRange.hom.homeomorph.isHomeomorph).trans
      (dimension_eq_nonempty_affine_open k s a.opensRange (isAffineOpen_opensRange a)).symm)

end Resolution
