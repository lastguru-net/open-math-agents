import research.Resolution.FiniteNormalModels
import research.Resolution.FlasqueAcyclicity

/-! The flasque sheaf of rational functions on an integral scheme, with
coefficients in a fixed ring acting via global functions. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Singularity.Curves
universe u
variable {A : Type u} [CommRing A] {X : Scheme.{u}} [IsIntegral X] (a : A →+* Γ(X,⊤))

abbrev rationalFunctionSheaf : moduleSheaf X A :=
  coefficientSheaf (pushRing (genericHom X)) (pushCoeff (genericHom X) (globalCoefficient X a))

abbrev toRationalFunctions : structureModule X a ⟶ rationalFunctionSheaf a :=
  modulePullback (genericHom X) (globalCoefficient X a)

/-- Sections on any nonempty open identify additively with the function field. -/
def rationalSection (U : X.Opens) [Nonempty U] :
    X.functionField ≃+ (rationalFunctionSheaf a).obj.obj (op U) :=
  (genericIso X U).commRingCatIsoToRingEquiv.toAddEquiv

theorem regular_to_rational (U : X.Opens) [Nonempty U] (s : Γ(X,U)) :
    (toRationalFunctions a).hom.app (op U) s = rationalSection a U (X.germToFunctionField U s) :=
  ConcreteCategory.congr_hom (genericHom_app X U) s

theorem rationalSection_res {U V : X.Opens} [Nonempty U] [Nonempty V] (inc : V ≤ U) (z : X.functionField) :
    moduleRes (rationalFunctionSheaf a) inc (rationalSection a U z) = rationalSection a V z := by
  let D := Spec X.functionField
  let α := (eqToIso (genericHom_preimage X U)).op.hom
  let β := ((Opens.map (genericHom X).base).map (homOfLE inc)).op
  let γ := (eqToIso (genericHom_preimage X V)).op.hom
  have e : (α ≫ β) = γ := Subsingleton.elim _ _
  change D.presheaf.map β (D.presheaf.map α ((Scheme.ΓSpecIso _).inv z)) =
    D.presheaf.map γ ((Scheme.ΓSpecIso _).inv z)
  exact (ConcreteCategory.congr_hom (D.presheaf.map_comp α β) _).symm.trans
    (congrArg (fun j => D.presheaf.map j ((Scheme.ΓSpecIso _).inv z)) e)

theorem rationalFunctions_mono : Mono (toRationalFunctions a) := by
  have (U : X.Opensᵒᵖ) : Mono ((toRationalFunctions a).hom.app U) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro s t he
    by_cases hn : Nonempty U.unop
    · exact X.germToFunctionField_injective U.unop ((rationalSection a U.unop).injective
        ((regular_to_rational a U.unop s).symm.trans (he.trans (regular_to_rational a U.unop t))))
    · exact TopCat.Presheaf.section_ext (X := TopCat.of X) (structureModule X a) U.unop s t
        (fun x hx => (hn ⟨⟨x,hx⟩⟩).elim)
  have : Mono (toRationalFunctions a).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf _ _).mono_of_mono_map this

theorem rationalFunctions_flasque : TopCat.Sheaf.IsFlasque (rationalFunctionSheaf a) := by
  constructor
  intro U V j
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro s
  by_cases hv : Nonempty V.unop
  · have : Nonempty U.unop := hv.map fun x => ⟨x.val,j.unop.le x.property⟩
    obtain ⟨v,rfl⟩ := (rationalSection a V.unop).surjective s
    exact ⟨rationalSection a U.unop v,rationalSection_res a j.unop.le v⟩
  · exact ⟨0,TopCat.Presheaf.section_ext (X := TopCat.of X) (rationalFunctionSheaf a) V.unop _ _
      (fun x hx => (hv ⟨⟨x,hx⟩⟩).elim)⟩

end Resolution.Lipman
