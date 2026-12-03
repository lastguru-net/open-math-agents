import research.Resolution.AffineH1Nonreduced
import research.Resolution.RationalExceptionalSections

/-! First structure-sheaf cohomology of closed subschemes of the blowup
of the maximal ideal of a rational surface singularity (Stacks 54.9.5). -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
universe u
variable {X : Scheme.{u}} {A : Type u} [CommRing A]

/-- Pull a split two-affine cover back along a closed immersion. -/
theorem HasSplitAffineCover.preimage_closed {Y : Scheme.{u}} {D : X.Opens}
    (h : HasSplitAffineCover D) (j : Y ⟶ X) [IsClosedImmersion j] :
    HasSplitAffineCover (j ⁻¹ᵁ D) := by
  obtain ⟨U,V,cov,hu,hv,hw,sp⟩ := h
  refine ⟨j ⁻¹ᵁ U,j ⁻¹ᵁ V,by rw [← j.preimage_sup,cov],hu.preimage j,hv.preimage j,hw.preimage j,?_⟩
  intro t
  obtain ⟨s,hs⟩ := j.app_surjective (U ⊓ V) hw t
  obtain ⟨a,b,eq⟩ := sp s
  refine ⟨j.app U a,j.app V b,?_⟩
  have res {P Q : X.Opens} (i : P ≤ Q) (v : Γ(X,Q)) :
      j.app P (sectionRes i v) = sectionRes (j.preimage_mono i) (j.app Q v) :=
    ConcreteCategory.congr_hom (j.naturality (homOfLE i).op) v
  exact (congrArg₂ (· + ·) (res (inf_le_left : U ⊓ V ≤ U) a).symm
    (res (inf_le_right : U ⊓ V ≤ V) b).symm).trans
    (((map_add (j.app (U ⊓ V)).hom _ _).symm.trans (congrArg (j.app _) eq)).trans hs)

/-- Every closed subscheme of a surface model with a split two-affine cover
has vanishing H¹ of its structure sheaf, with arbitrary scalar coefficients. -/
theorem closed_subscheme_H1_zero {Y : Scheme.{u}} (j : Y ⟶ X) [IsClosedImmersion j]
    (h : HasSplitAffineCover (⊤ : X.Opens)) (a : A →+* Γ(Y,⊤)) :
    ∀ z : firstCohomology Y A (structureModule Y a), z = 0 :=
  split_cover_H1_zero a (h.preimage_closed j)

variable [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A] [IsNoetherianRing A]

/-- The blowup of the closed point on a rational local surface admits a
two-affine cover on which every overlap function splits. -/
theorem rational_blowup_split_affine_cover (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A) :
    HasSplitAffineCover (⊤ : (affineBlowup (maximalIdeal A)).Opens) := by
  let p := affineBlowupMap (maximalIdeal A)
  have ne : maximalIdeal A ≠ ⊥ := fun h => (by decide : (0 : WithBot ℕ∞) ≠ 2)
    ((ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr h)).symm.trans dim)
  obtain ⟨q,hq,nq⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have := Resolution.affineBlowup_integral (maximalIdeal A) ⟨q,hq⟩ nq
  have : IsProper p := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have : (affineBlowup (maximalIdeal A)).IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from p]
    infer_instance
  have bir := Resolution.affineBlowup_birational (maximalIdeal A) ⟨q,hq⟩ nq
  exact split_affine_cover_of_H1_zero (baseToGlobal p) (rat p bir (normal_rational_surface_blowup k dim rat))
    (two_affines_finite_over_surface_blowup dim (maximalIdeal A) (𝟙 _) (by simpa using bir))

/-- The exceptional divisor and all of its infinitesimal thickenings on
a rational point blowup have vanishing first structure-sheaf cohomology. -/
theorem exceptional_thickening_H1_zero (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A) (n : ℕ) {B : Type u} [CommRing B] :
    let E := (extendedBaseIdeal (affineBlowupMap (maximalIdeal A)) (maximalIdeal A ^ n)).subscheme
    ∀ a : B →+* Γ(E,⊤), ∀ z : firstCohomology E B (structureModule E a), z = 0 := by
  intro E a
  exact closed_subscheme_H1_zero (extendedBaseIdeal _ _).subschemeι (rational_blowup_split_affine_cover k dim rat) a

end Resolution.Lipman
