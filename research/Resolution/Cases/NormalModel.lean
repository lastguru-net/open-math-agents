/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
The affine-neighborhood argument is adapted from Singularity.Curves.Resolution.
-/
import research.Resolution.Cases.Singularity.Curves.Resolution
import Mathlib.AlgebraicGeometry.Birational.Birational
import research.Resolution.Cases.FiniteDimension

open AlgebraicGeometry CategoryTheory TopologicalSpace Singularity.Curves

namespace Resolution

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]

/-- A normal stalk on an integral variety has an affine normal neighborhood. -/
theorem normal_affine_neighborhood (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (x : X) [IsIntegrallyClosed (X.presheaf.stalk x)] :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ IsIntegrallyClosed Γ(X, V) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let := sectionAlgebra X f U
  have := finiteType_sectionAlgebra X f U hU
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := Singularity.Algebra.finite_integralClosure_of_isFractionRing k Γ(X, U) X.functionField
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  have := functionField_isScalarTower X U ⟨x, hxU⟩
  obtain ⟨s, hs, hsK⟩ := Singularity.Algebra.exists_smul_mem_of_isIntegrallyClosed_localization
    (K := X.functionField) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal (X.presheaf.stalk (⟨x, hxU⟩ : U))
  have hxV : x ∈ X.basicOpen s := by
    have h : hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
    rw [← h]
    change hU.primeIdealOf ⟨x, hxU⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen s
    rw [hU.fromSpec_preimage_basicOpen]
    exact hs
  have : Nonempty (X.basicOpen s) := ⟨⟨x, hxV⟩⟩
  have := hU.isLocalization_basicOpen s
  have := functionField_isFractionRing_of_isAffineOpen X _ (hU.basicOpen s)
  have : IsScalarTower Γ(X, U) Γ(X, X.basicOpen s) X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp]
    congr 1
    exact (X.presheaf.germ_res _ _ _).symm
  exact ⟨_, hU.basicOpen s, hxV,
    Singularity.Algebra.isIntegrallyClosed_of_isLocalization_away s hsK _⟩

/-- The normalization of an integral variety is birational over the variety. -/
theorem normalization_birational (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    Scheme.BirationalOver (normalizationHom X) (𝟙 X) := by
  have : IsIntegrallyClosed (X.presheaf.stalk (genericPoint X)) :=
    inferInstanceAs (IsIntegrallyClosed X.functionField)
  obtain ⟨V, hV, hη, hnorm⟩ := normal_affine_neighborhood f (genericPoint X)
  have : Nonempty V := ⟨⟨_, hη⟩⟩
  have := isIso_normalizationHom_restrict X V hV
  let π := normalizationHom X
  let U := π ⁻¹ᵁ V
  have hU : (U : Set (genericHom X).normalization).Nonempty := by
    obtain ⟨y, _⟩ := (π ∣_ V).homeomorph.surjective ⟨_, hη⟩
    exact ⟨y.1, y.2⟩
  refine ⟨⟨U, U.isOpen.dense hU, V, V.isOpen.dense ⟨_,hη⟩, asIso (π ∣_ V)⟩, ?_⟩
  change (π ∣_ V) ≫ V.ι ≫ 𝟙 X = U.ι ≫ π
  rw [Category.comp_id, morphismRestrict_ι]

/-- Every stalk of the normalization is integrally closed, in every dimension. -/
theorem normalization_normal (y : (genericHom X).normalization) :
    IsIntegrallyClosed ((genericHom X).normalization.presheaf.stalk y) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (normalizationHom X y)) isOpen_univ
  have : Nonempty U := ⟨⟨_, hyU⟩⟩
  let := ((genericHom X).app U).hom.toAlgebra
  have := isFractionRing_genericHom X U hU
  let e := IsLocalization.algEquiv (nonZeroDivisors Γ(X, U)) (FractionRing Γ(X, U))
    Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U)
  have := integralClosure.isIntegrallyClosedOfFiniteExtension (R := Γ(X, U))
    (FractionRing Γ(X, U)) (L := FractionRing Γ(X, U))
  have := IsIntegrallyClosed.of_equiv e.mapIntegralClosure.toRingEquiv
  have := IsIntegrallyClosed.of_equiv
    ((genericHom X).normalizationObjIso hU).commRingCatIsoToRingEquiv.symm
  have : Nonempty (normalizationHom X ⁻¹ᵁ U) := ⟨⟨y, hyU⟩⟩
  have hV : IsAffineOpen (normalizationHom X ⁻¹ᵁ U) := hU.preimage _
  let := ((genericHom X).normalization).presheaf.algebra_section_stalk
    (U := normalizationHom X ⁻¹ᵁ U) ⟨y, hyU⟩
  have := hV.isLocalization_stalk ⟨y, hyU⟩
  exact isIntegrallyClosed_of_isLocalization (R := Γ(_, normalizationHom X ⁻¹ᵁ U)) _
    (hV.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl (Ideal.primeCompl_le_nonZeroDivisors _)

end Resolution
