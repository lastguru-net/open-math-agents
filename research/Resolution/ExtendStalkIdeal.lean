import research.Resolution.BlowupStalkBaseChange

/-! Realizing the blowup of any ideal of a local ring by restriction of a global blowup. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.IdealSheafData
universe u

/-- The schematic image of a closed subscheme of a local scheme has the prescribed
ideal at the original point. -/
theorem stalkIdeal_map_fromSpecStalk {X : Scheme.{u}} [QuasiSeparatedSpace X]
    (x : X) (J : Ideal (X.presheaf.stalk x)) :
    ((specIdealSheaf J).map (X.fromSpecStalk x)).stalkIdeal x = J := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  let S := Spec (X.presheaf.stalk x)
  let V := X.fromSpecStalk x ⁻¹ᵁ U
  have e : V = ⊤ := top_unique fun z _ => by
    have hz : X.fromSpecStalk x z ∈ Set.range (X.fromSpecStalk x) := ⟨z,rfl⟩
    rw [Scheme.range_fromSpecStalk] at hz
    exact hz.mem_open U.2 hx
  have av : IsAffineOpen V := e ▸ isAffineOpen_top S
  let ρ := S.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
  have : IsIso (homOfLE (le_top : V ≤ ⊤)) := (eqToIso e).isIso_hom
  have bij : Function.Bijective ρ.hom := (ConcreteCategory.isIso_iff_bijective ρ).mp inferInstance
  let σ := (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv
  have bij' : Function.Bijective σ.hom := (ConcreteCategory.isIso_iff_bijective σ).mp inferInstance
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map_germ _ ⟨U,hU⟩ hx,
    Scheme.IdealSheafData.ideal_map _ _ _ av, Scheme.fromSpecStalk_app hx,
    specIdealSheaf, Scheme.IdealSheafData.ofIdealTop_ideal]
  change (((J.map σ.hom).map ρ.hom).comap (X.presheaf.germ U x hx ≫ σ ≫ ρ).hom).map _ = J
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, ← Ideal.comap_comap, ← Ideal.comap_comap,
    Ideal.comap_map_of_bijective _ bij, Ideal.comap_map_of_bijective _ bij']
  let _ := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  have := hU.isLocalization_stalk ⟨x,hx⟩
  exact IsLocalization.map_under (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl _ J

/-- Every blowup of a local ring at an arbitrary ideal is the pullback of a blowup
of the whole scheme. -/
theorem exists_global_blowup_of_stalk_ideal {X : Scheme.{u}} [QuasiSeparatedSpace X]
    (x : X) (J : Ideal (X.presheaf.stalk x)) :
    ∃ (I : X.IdealSheafData) (g : affineBlowUp J ⟶ blowUp I),
      IsPullback g (affineBlowUp.π J) (blowUpπ I) (X.fromSpecStalk x) := by
  let I := (specIdealSheaf J).map (X.fromSpecStalk x)
  refine ⟨I,?_⟩
  let P (K : Ideal (X.presheaf.stalk x)) :=
    ∃ g : affineBlowUp K ⟶ I.blowUp, IsPullback g (affineBlowUp.π K) I.blowUpπ (X.fromSpecStalk x)
  exact (congrArg P (stalkIdeal_map_fromSpecStalk x J)).mp (exists_isPullback_fromSpecStalk I x)

end Resolution.Lipman
