import research.Resolution.ExceptionalCurveDepth
import research.Resolution.ExceptionalCurveCohomology

/-! Geometry of the exceptional divisor of a rational point blowup over its
residue field. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
  Scheme.IdealSheafData
universe u

variable {A : Type u} [CommRing A]

private theorem baseToGlobal_postSpec {B : Type u} [CommRing B] {E : Scheme.{u}}
    (q : E ⟶ Spec (.of B)) (g : A →+* B) :
    baseToGlobal (q ≫ Spec.map (CommRingCat.ofHom g)) = (baseToGlobal q).comp g := by
  unfold baseToGlobal
  rw [Scheme.Hom.comp_appTop,appTop_Spec_map]
  simp only [← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  rfl

variable [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A] [IsNoetherianRing A]

/-- The exceptional divisor is a proper curve over the residue field, the
structure map induces an isomorphism on global functions, H¹ vanishes, and
its one-dimensional local rings are Cohen-Macaulay (Stacks 54.9.5). -/
theorem rational_exceptional_curve (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A) :
    let m := maximalIdeal A
    let π := affineBlowupMap m
    let J := extendedBaseIdeal π m
    let E := J.subscheme
    ∃ f : E ⟶ Spec (.of (ResidueField A)), IsProper f ∧
      (f ≫ Spec.map (CommRingCat.ofHom (residue A))) = (J.subschemeι ≫ π) ∧
      Function.Bijective (baseToGlobal f) ∧ topologicalKrullDim E = 1 ∧
      (∀ z : firstCohomology E (ResidueField A) (structureModule E (baseToGlobal f)), z = 0) ∧
      ∀ z : E, ringKrullDim (E.presheaf.stalk z) = 1 →
        ∃ t ∈ maximalIdeal (E.presheaf.stalk z), t ∈ nonZeroDivisors (E.presheaf.stalk z) := by
  intro m π J E
  have ne : m ≠ ⊥ := fun h => (by decide : (0 : WithBot ℕ∞) ≠ 2)
    ((ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr h)).symm.trans dim)
  obtain ⟨q,hq,nq⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have := Resolution.affineBlowup_integral m ⟨q,hq⟩ nq
  have : IsProper π := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have : IsLocallyNoetherian (affineBlowup m) := LocallyOfFiniteType.isLocallyNoetherian π
  have bir := Resolution.affineBlowup_birational m ⟨q,hq⟩ nq
  have inv : J.IsInvertible := by
    change (extendedBaseIdeal π m).IsInvertible
    rw [extendedBaseIdeal_eq_comap]
    exact (affineBlowupMap_isBlowUp _).admissible
  obtain ⟨f,proper,fac⟩ := proper_extended_subscheme π m
  let good (L : Ideal A) := ∃ e : A ⧸ L ≃+* Γ((extendedBaseIdeal π L).subscheme,⊤),
    e.toRingHom.comp (Ideal.Quotient.mk L) = (extendedBaseIdeal π L).subschemeι.appTop.hom.comp (baseToGlobal π)
  have one : good (m^1) := rational_blowup_thickening_sections k dim rat 1
  obtain ⟨e,he⟩ := (show good m from pow_one m ▸ one)
  have post : (baseToGlobal f).comp (Ideal.Quotient.mk m) = J.subschemeι.appTop.hom.comp (baseToGlobal π) := by
    rw [← baseToGlobal_postSpec,fac]
    unfold baseToGlobal
    rw [Scheme.Hom.comp_appTop]
    rfl
  have ff : baseToGlobal f = e.toRingHom := by
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun (post.trans he.symm) a
  exact ⟨f,proper,fac,ff ▸ e.bijective,exceptional_fiber_dimension π bir dim inv,
    closed_subscheme_H1_zero J.subschemeι (rational_blowup_split_affine_cover k dim rat) _,
    cartier_curve_stalk_regular_element (normal_rational_surface_blowup k dim rat) J inv⟩

end Resolution.Lipman
