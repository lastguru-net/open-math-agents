import research.Resolution.AffinePrincipalParts
import research.Resolution.LocalizeModification

/-! Detecting regularity of rational functions on a localized modification and on its
ambient scheme, using the maps of local rings. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- The open set where a rational function belongs to the local ring. -/
def rationalRegularLocus (X : Scheme.{u}) [IsIntegral X] (v : X.functionField) : X.Opens where
  carrier := {x | v ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)}
  is_open' := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨b,hb⟩
    obtain ⟨U,hx,t,ht⟩ := X.presheaf.exists_germ_eq b
    have : Nonempty U := ⟨⟨x,hx⟩⟩
    have tv : X.germToFunctionField U t = v := (X.algebraMap_germ_eq_germToFunctionField hx t).symm.trans
      ((congrArg (algebraMap (X.presheaf.stalk x) X.functionField) ht).trans hb)
    refine ⟨U,?_,U.isOpen,hx⟩
    intro y hy
    exact ⟨X.presheaf.germ U y hy t,(X.algebraMap_germ_eq_germToFunctionField hy t).trans tv⟩

variable {A : Type u} [CommRing A] (a : A →+* Γ(X,⊤))

/-- Two rational lifts define the same class modulo the structure sheaf precisely
where their difference is regular. -/
theorem rationalClass_zero_iff_le_regularLocus (U : X.Opens) [Nonempty U] (v : X.functionField) :
    rationalClass a U v = 0 ↔ U ≤ rationalRegularLocus X v := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := (rationalClass_zero_iff a U v).mp h
    intro x hx
    exact ⟨X.presheaf.germ U x hx s,(X.algebraMap_germ_eq_germToFunctionField hx s).trans hs⟩
  · intro h
    let M := principalParts a
    apply TopCat.Presheaf.section_ext (X := TopCat.of X) M U
    intro x hx
    obtain ⟨b,hb⟩ := h hx
    obtain ⟨V,inc,hv,s,hs⟩ := X.presheaf.exists_le_germ_eq b hx
    have : Nonempty V := ⟨⟨x,hv⟩⟩
    have vv : X.germToFunctionField V s = v := (X.algebraMap_germ_eq_germToFunctionField hv s).symm.trans
      ((congrArg (algebraMap (X.presheaf.stalk x) X.functionField) hs).trans hb)
    have zero : moduleRes M inc (rationalClass a U v) = 0 :=
      (rationalClass_res a inc v).trans ((rationalClass_zero_iff a V v).mpr ⟨s,vv⟩)
    have e := TopCat.Presheaf.germ_res_apply (X := TopCat.of X) M.obj (homOfLE inc) x hv (rationalClass a U v)
    change TopCat.Presheaf.germ (X := TopCat.of X) M.obj V x hv (moduleRes M inc (rationalClass a U v)) = _ at e
    rw [zero] at e
    exact e.symm.trans (by simp)

/-- The rational pullback commutes with the inclusions of local rings into the
function fields. -/
theorem rationalPullback_stalk (j : Y ⟶ X) [IsDominant j] (y : Y) (v : X.presheaf.stalk (j y)) :
    rationalPullback j (algebraMap (X.presheaf.stalk (j y)) X.functionField v) =
      algebraMap (Y.presheaf.stalk y) Y.functionField (j.stalkMap y v) := by
  obtain ⟨U,hu,b,hb⟩ := X.presheaf.exists_germ_eq v
  have : Nonempty U := ⟨⟨_,hu⟩⟩
  have : Nonempty (j ⁻¹ᵁ U) := ⟨⟨y,hu⟩⟩
  rw [← hb,X.algebraMap_germ_eq_germToFunctionField hu]
  have e := ConcreteCategory.congr_hom (j.germ_stalkMap U y hu) b
  change j.stalkMap y (X.presheaf.germ U (j y) hu b) = Y.presheaf.germ _ y hu (j.app U b) at e
  rw [e]
  exact (ConcreteCategory.congr_hom (rationalPullback_germ j U) b).trans
    (Y.algebraMap_germ_eq_germToFunctionField (U := j ⁻¹ᵁ U) (x := y) hu (j.app U b)).symm

/-- A dominant morphism identifying the stalks reflects and preserves the regular
locus of every rational function. -/
theorem preimage_rationalRegularLocus (j : Y ⟶ X) [IsDominant j] (st : ∀ y, IsIso (j.stalkMap y))
    (v : X.functionField) : j ⁻¹ᵁ rationalRegularLocus X v = rationalRegularLocus Y (rationalPullback j v) := by
  ext y
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨j.stalkMap y b,(rationalPullback_stalk j y b).symm⟩
  · rintro ⟨b,hb⟩
    obtain ⟨c,rfl⟩ := (ConcreteCategory.bijective_of_isIso (j.stalkMap y)).surjective b
    exact ⟨c,(rationalPullback j).hom.injective ((rationalPullback_stalk j y c).trans hb)⟩

end Resolution.Lipman
