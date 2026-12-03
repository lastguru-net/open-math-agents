import research.Resolution.ExceptionalThickeningTopology

/-! Transporting module sheaves across a homeomorphism of underlying spaces
preserves global sections and first cohomology. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace
universe u

variable {A : Type u} [CommRing A]

/-- The two pushforwards on sheaves along mutually inverse homeomorphisms
are an equivalence with the ordinary pushforward as its forward functor. -/
def homeomorphismModuleEquivalence {T S : TopCat.{u}} (h : T ≅ S) :
    T.Sheaf (ModuleCat.{u} A) ≌ S.Sheaf (ModuleCat.{u} A) := by
  let C := ModuleCat.{u} A
  let E := TopCat.Presheaf.presheafEquivOfIso C h
  let F := TopCat.Sheaf.pushforward C h.hom
  let G := TopCat.Sheaf.pushforward C h.inv
  apply CategoryTheory.Equivalence.mk F G
  · exact NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (E.unitIso.app M.obj)) (fun f => by
      exact (sheafToPresheaf _ _).map_injective (E.unitIso.hom.naturality f.hom))
  · exact NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (E.counitIso.app M.obj)) (fun f => by
      exact (sheafToPresheaf _ _).map_injective (E.counitIso.hom.naturality f.hom))

/-- Direct image on module sheaves under a continuous map of underlying
spaces. No morphism of locally ringed spaces is needed. -/
abbrev pushModulesOfContinuous {X Y : Scheme.{u}} (f : TopCat.of X ⟶ TopCat.of Y) (A : Type u) [CommRing A] :
    moduleSheaf X A ⥤ moduleSheaf Y A := TopCat.Sheaf.pushforward (ModuleCat.{u} A) f

attribute [local instance] HasExt.standard

/-- A homeomorphism of underlying spaces preserves H¹ for arbitrary sheaves
of modules. It need not preserve the structure sheaf of the scheme. -/
def homeomorphism_H1 {X Y : Scheme.{u}} (h : TopCat.of X ≅ TopCat.of Y) (M : moduleSheaf X A) :
    firstCohomology Y A ((pushModulesOfContinuous (X := X) (Y := Y) h.hom A).obj M) ≃ₗ[A]
      firstCohomology X A M := by
  let F := pushModulesOfContinuous (X := X) (Y := Y) h.hom A
  let E := homeomorphismModuleEquivalence (A := A) h
  have : F.IsEquivalence := E.isEquivalence_functor
  have : F.Additive := { map_add := rfl }
  have : F.PreservesInjectiveObjects := inferInstance
  let i := Injective.ι M
  let q := cokernel.π i
  have hS : (ShortComplex.mk i q (cokernel.condition i)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
  have : Injective (F.obj (Injective.under M)) := F.injective_obj (Injective.under M)
  exact (sectionsCokernelH1 (hS.map_of_exact F)).symm.trans (sectionsCokernelH1 hS)

/-- Vanishing of H¹ is invariant under transport along a homeomorphism. -/
theorem homeomorphism_H1_zero {X Y : Scheme.{u}} (h : TopCat.of X ≅ TopCat.of Y) (M : moduleSheaf X A)
    (van : ∀ z : firstCohomology X A M, z = 0) :
    ∀ z : firstCohomology Y A ((pushModulesOfContinuous (X := X) (Y := Y) h.hom A).obj M), z = 0 := by
  let e := homeomorphism_H1 (X := X) (Y := Y) h M
  intro z
  exact e.injective ((van (e z)).trans e.map_zero.symm)

end Resolution.Lipman
