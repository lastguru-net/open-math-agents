/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
import research.Resolution.BlowupAwayFromCenter
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Flat base change to the local ring of a point. The base-change and
stalk results below come from resolutionorg/hironaka at revision 29f3df9,
from BlowUp/FlatBaseChange and Smooth/{LocalBlowUp,LocalBlowUpStalk}.
The affine universal property is from Smooth/BlowUpSmoothChart. -/

noncomputable section
namespace AlgebraicGeometry
open AlgebraicGeometry CategoryTheory Limits
universe u

section InvertibleComap

variable {X Y : Scheme.{u}}

/-- The inverse image of an invertible ideal sheaf along a flat morphism is invertible (flatness
of `g` makes `g^*𝓘ⁿ → 𝒪` injective [Sta, Tag 0805], here for `n = 1`).  On an affine open
`V ⊆ f⁻¹(U)` with `J(U) = (a)`, `(J.comap f)(V) = (f♯a)` (`ideal_comap_of_le`) and `f♯a` is a
nonzerodivisor because `f♯ : Γ(U) → Γ(V)` is flat and multiplication by `a` is injective. -/
theorem Scheme.IdealSheafData.IsInvertible.comap_of_flat (f : Y ⟶ X)
    [Flat f] {J : X.IdealSheafData} (hJ : J.IsInvertible) : (J.comap f).IsInvertible := fun y => by
  obtain ⟨U, hxU, a, ha, hJU⟩ := hJ (f y)
  obtain ⟨V₁, hyV₁⟩ := Scheme.IdealSheafData.exists_affineOpens_mem y
  obtain ⟨s, hs_le, hys⟩ := V₁.2.exists_basicOpen_le (V := f ⁻¹ᵁ U.1) ⟨y, hxU⟩ hyV₁
  have e : (Y.affineBasicOpen s).1 ≤ f ⁻¹ᵁ U.1 := hs_le
  have hφ : (f.appLE U.1 (Y.affineBasicOpen s).1 e).hom.Flat :=
    f.flat_appLE U.2 (Y.affineBasicOpen s).2 e
  set φ := (f.appLE U.1 (Y.affineBasicOpen s).1 e).hom with hφ_def
  have hnzd : φ a ∈ nonZeroDivisors Γ(Y, Y.affineBasicOpen s) := by
    algebraize [φ]
    have hreg : IsSMulRegular Γ(X, U) a :=
      isLeftRegular_iff.mp
        (isLeftRegular_iff_mem_nonZeroDivisorsLeft.mpr (mem_nonZeroDivisors_iff'.mp ha).1)
    have hreg' : IsSMulRegular Γ(Y, Y.affineBasicOpen s) (algebraMap Γ(X, U) _ a) :=
      hreg.of_flat
    rw [RingHom.algebraMap_toAlgebra] at hreg'
    refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => hreg' ?_, fun x hx => hreg' ?_⟩
    · change φ a • x = φ a • 0
      rw [smul_eq_mul, smul_zero]; exact hx
    · change φ a • x = φ a • 0
      rw [smul_eq_mul, smul_zero, mul_comm]; exact hx
  refine ⟨Y.affineBasicOpen s, hys, φ a, hnzd, ?_⟩
  rw [Scheme.IdealSheafData.ideal_comap_of_le J f U (Y.affineBasicOpen s) e, hJU, Ideal.map_span,
    Set.image_singleton]

end InvertibleComap

section Restrict

variable {X B B' : Scheme.{u}}

/-- The blow-up of an open `U` along `U ∩ Z` is the restriction of `π` to `π⁻¹(U)`
[Hau14, Corollary 5.2 (b)]: a pullback square `B' → B` over `U.ι : U → X` gives an isomorphism
`B' ≅ π⁻¹(U)` carrying `π' : B' ⟶ U` to Mathlib's restriction `π ∣_ U`, because `π⁻¹(U)` with
`π ∣_ U` is a pullback of the same cospan (`isPullback_morphismRestrict`). -/
theorem exists_restrictIso_of_isPullback {π : B ⟶ X} (U : X.Opens) {π' : B' ⟶ U} {φ : B' ⟶ B}
    (H : IsPullback φ π' π U.ι) :
    ∃ e : B' ≅ (π ⁻¹ᵁ U).toScheme, e.hom ≫ (π ∣_ U) = π' :=
  ⟨H.flip.isoIsPullback _ _ (isPullback_morphismRestrict π U),
    H.flip.isoIsPullback_hom_fst _ _ (isPullback_morphismRestrict π U)⟩

end Restrict

namespace IsBlowUp

variable {X₁ X₂ B₁ B₂ : Scheme.{u}} {I : X₂.IdealSheafData}

/-- **Blowing up commutes with flat base change** [Sta, Tag 0805], proved from the universal
property as described in the module docstring: for `g : X₁ ⟶ X₂` flat and blow-ups `π₂ : B₂ ⟶ X₂`
along `I` and `π₁ : B₁ ⟶ X₁` along `I.comap g` in the sense of `IsBlowUp`, there is `φ : B₁ ⟶ B₂`
over `g` with `B₁ = X₁ ×_{X₂} B₂`. -/
theorem exists_isPullback_of_flat (g : X₁ ⟶ X₂) [Flat g] {π₂ : B₂ ⟶ X₂} (h₂ : IsBlowUp I π₂)
    {π₁ : B₁ ⟶ X₁} (h₁ : IsBlowUp (I.comap g) π₁) : ∃ φ : B₁ ⟶ B₂, IsPullback φ π₁ π₂ g := by
  have hcond : Limits.pullback.fst π₂ g ≫ π₂ = Limits.pullback.snd π₂ g ≫ g :=
      Limits.pullback.condition
  -- step 1: the first projection of the fibre product is admissible for `I.comap g`
  have hinv : ((I.comap g).comap (Limits.pullback.snd π₂ g)).IsInvertible := by
    rw [← Scheme.IdealSheafData.comap_comp, ← hcond, Scheme.IdealSheafData.comap_comp]
    exact h₂.admissible.comap_of_flat (Limits.pullback.fst π₂ g)
  obtain ⟨τ, hτ⟩ := h₁.exists_lift (Limits.pullback.snd π₂ g) hinv
  -- step 2: `π₁ ≫ g` is admissible for `I`; its lift is the morphism of the square
  have hadm : (I.comap (π₁ ≫ g)).IsInvertible := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact h₁.admissible
  obtain ⟨φ, hφ⟩ := h₂.exists_lift (π₁ ≫ g) hadm
  let σ : B₁ ⟶ Limits.pullback π₂ g := Limits.pullback.lift φ π₁ hφ
  have hσ₁ : σ ≫ Limits.pullback.fst π₂ g = φ := Limits.pullback.lift_fst _ _ _
  have hσ₂ : σ ≫ Limits.pullback.snd π₂ g = π₁ := Limits.pullback.lift_snd _ _ _
  -- step 3: `σ` and `τ` are inverse, by uniqueness of lifts
  have hστ : σ ≫ τ = 𝟙 B₁ :=
    h₁.hom_ext π₁ h₁.admissible (σ ≫ τ) (𝟙 B₁)
      (by rw [Category.assoc, hτ, hσ₂]) (Category.id_comp π₁)
  have hτφ : τ ≫ φ = Limits.pullback.fst π₂ g :=
    h₂.hom_ext (Limits.pullback.snd π₂ g ≫ g)
      (by rw [Scheme.IdealSheafData.comap_comp]; exact hinv) (τ ≫ φ) (Limits.pullback.fst π₂ g)
      (by rw [Category.assoc, hφ, ← Category.assoc, hτ]) hcond
  have hτσ : τ ≫ σ = 𝟙 (Limits.pullback π₂ g) := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, hσ₁, Category.id_comp, hτφ]
    · rw [Category.assoc, hσ₂, Category.id_comp, hτ]
  exact ⟨φ, IsPullback.of_iso_pullback ⟨hφ⟩ ⟨σ, τ, hστ, hτσ⟩ hσ₁ hσ₂⟩

end IsBlowUp

section AffineModel

variable {R : Type u} [CommRing R]

/-- The affine blow-up `affineBlowUp I` of `Spec R` along `I` is a blow-up in the sense of the
universal property ([Hau14, Definition 4.4]; the predicate `IsBlowUp`): the exceptional ideal is
invertible, and every morphism making `I` invertible lifts uniquely. -/
theorem affineBlowUp.isBlowUp (I : Ideal R) : IsBlowUp (specIdealSheaf I) (affineBlowUp.π I) where
  admissible := affineBlowUp.isInvertible_exceptionalIdeal I
  existsUnique_lift f hf := by
    obtain ⟨g, hg⟩ := affineBlowUp.exists_lift I f hf
    exact ⟨g, hg, fun g' hg' => affineBlowUp.hom_ext I f hf g' g hg' hg⟩

end AffineModel

open Scheme.IdealSheafData
variable {X : Scheme.{u}}

/-- `Spec 𝒪_{X,x} → X` is flat: on an affine open `U ∋ x` it is `Spec` of the localization
`Γ(X, U) → 𝒪_{X,x}` followed by the open immersion `Spec Γ(X, U) ≅ U ⊆ X`. -/
theorem flat_fromSpecStalk (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  change Flat (Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec)
  have : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    rw [Flat.SpecMap_iff]
    let _ := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
    have := hU.isLocalization_stalk ⟨x, hxU⟩
    have hflat : Module.Flat Γ(X, U) (X.presheaf.stalk x) :=
      IsLocalization.flat _ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    exact RingHom.flat_algebraMap_iff.mpr hflat
  have : Flat hU.fromSpec := inferInstance
  exact Flat.comp _ _

/-- The pullback of `Z` along `Spec 𝒪_{X,x} → X` is the ideal sheaf of the stalk `I_x` of `Z`. -/
theorem comap_fromSpecStalk_eq_specIdealSheaf (Z : X.IdealSheafData) (x : X) :
    Z.comap (X.fromSpecStalk x) = specIdealSheaf (Z.stalkIdeal x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  have e : (⊤ : (Spec (X.presheaf.stalk x)).Opens) ≤ X.fromSpecStalk x ⁻¹ᵁ U := by
    intro y _
    have hy : X.fromSpecStalk x y ∈ Set.range (X.fromSpecStalk x) := ⟨y, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hy
    exact hy.mem_open U.2 hxU
  rw [Z.ideal_comap_of_le (X.fromSpecStalk x) ⟨U, hU⟩ ⟨⊤, isAffineOpen_top _⟩ e,
    specIdealSheaf_ideal_top, Scheme.IdealSheafData.stalkIdeal_eq_map_germ Z ⟨U, hU⟩ hxU,
    Ideal.map_map]
  congr 1
  change ((X.fromSpecStalk x).app U ≫
    (Spec (X.presheaf.stalk x)).presheaf.map (homOfLE e).op).hom = _
  rw [Scheme.fromSpecStalk_app hxU, Category.assoc, Category.assoc, ← Functor.map_comp, ← op_comp,
    show homOfLE e ≫ homOfLE (le_top : X.fromSpecStalk x ⁻¹ᵁ U ≤ ⊤) = 𝟙 _ from
      Subsingleton.elim _ _,
    op_id, CategoryTheory.Functor.map_id, Category.comp_id, CommRingCat.hom_comp]
  rfl

/-- The blow-up of `Spec 𝒪_{X,x}` along the stalk `I_x` of `Z`, the affine blow-up of the local
ring, is the base change of `B_Z X` along `Spec 𝒪_{X,x} → X`: the local blow-up as a morphism of
germs ([Hau14, Definition 4.15]; [Sta, Tag 0805]). -/
theorem exists_isPullback_fromSpecStalk (Z : X.IdealSheafData) (x : X) :
    ∃ φ : affineBlowUp (Z.stalkIdeal x) ⟶ blowUp Z,
      IsPullback φ (affineBlowUp.π (Z.stalkIdeal x)) (blowUpπ Z) (X.fromSpecStalk x) := by
  have := flat_fromSpecStalk x
  have h₁ : IsBlowUp (Z.comap (X.fromSpecStalk x)) (affineBlowUp.π (Z.stalkIdeal x)) := by
    rw [comap_fromSpecStalk_eq_specIdealSheaf]
    exact affineBlowUp.isBlowUp _
  exact (blowUp.isBlowUp Z).exists_isPullback_of_flat (X.fromSpecStalk x) h₁

/-- A base change of `Spec 𝒪_{X,x} → X` is flat: `flat_fromSpecStalk` transported through the
cartesian square. -/
theorem flat_of_isPullback_fromSpecStalk {x : X} {Y B : Scheme.{u}} {φ : Y ⟶ B}
    {ψ : Y ⟶ Spec (X.presheaf.stalk x)} {π : B ⟶ X}
    (H : IsPullback φ ψ π (X.fromSpecStalk x)) : Flat φ :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback H.flip (flat_fromSpecStalk x)

/-- A base change of `Spec 𝒪_{X,x} → X` is a preimmersion: Mathlib's instance for
`X.fromSpecStalk x` transported through the cartesian square. -/
theorem isPreimmersion_of_isPullback_fromSpecStalk {x : X} {Y B : Scheme.{u}} {φ : Y ⟶ B}
    {ψ : Y ⟶ Spec (X.presheaf.stalk x)} {π : B ⟶ X}
    (H : IsPullback φ ψ π (X.fromSpecStalk x)) : IsPreimmersion φ :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback H.flip (inferInstance : IsPreimmersion (X.fromSpecStalk x))

/-- The stalks of the local blow-up are the stalks of `B_Z X` (Hauser's two descriptions of the
local blow-up, [Hau14, Definitions 4.15, 4.16]): a base change `φ` of `Spec 𝒪_{X,x} → X` induces
isomorphisms on stalks, since `φ` is a flat preimmersion, so `φ^♯_p` is surjective, and a flat
local homomorphism of local rings is faithfully flat, hence injective. -/
theorem isIso_stalkMap_of_isPullback_fromSpecStalk {x : X} {Y B : Scheme.{u}} {φ : Y ⟶ B}
    {ψ : Y ⟶ Spec (X.presheaf.stalk x)} {π : B ⟶ X}
    (H : IsPullback φ ψ π (X.fromSpecStalk x)) (p : Y) : IsIso (φ.stalkMap p) := by
  have := flat_of_isPullback_fromSpecStalk H
  have := isPreimmersion_of_isPullback_fromSpecStalk H
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, φ.stalkMap_surjective p⟩
  algebraize [(φ.stalkMap p).hom]
  have : Module.FaithfullyFlat (B.presheaf.stalk (φ p)) (Y.presheaf.stalk p) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap φ p)
      (φ.toLRSHom.prop p)
  exact ‹RingHom.FaithfullyFlat _›.injective

end AlgebraicGeometry
