import research.Resolution.SurfacePointBlowup
import research.Resolution.RegularSurfaceBlowup
import research.Resolution.BlowupStalkBaseChange

/-! Comparing the blowup of a closed point of a scheme with the point
blowup of its local ring, with the same structure map as in Stacks 0AGT. -/
noncomputable section

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing ReesAlgebra TopologicalSpace Scheme.IdealSheafData
universe u

variable {A : Type u} [CommRing A]

private theorem isBlowUp_of_rees_grading_eq (I : Ideal A)
    (G H : ℕ → Submodule A (reesAlgebra I)) [g : GradedRing G] [h : GradedRing H] (eq : G = H)
    (s : A ≃+* G 0) (t : A ≃+* H 0) (same : ∀ a, (s a : reesAlgebra I) = (t a : reesAlgebra I))
    (ok : IsBlowUp (specIdealSheaf I) (Proj.toSpecZero H ≫ Spec.map t.toCommRingCatIso.hom)) :
    IsBlowUp (specIdealSheaf I) (Proj.toSpecZero G ≫ Spec.map s.toCommRingCatIso.hom) := by
  subst H
  have eqInst : g = h := by cases g; cases h; congr 1; apply Subsingleton.elim
  cases eqInst
  have st : s = t := RingEquiv.ext (fun a => Subtype.ext (same a))
  exact st ▸ ok

/-- The morphism used in the colength calculation satisfies the universal
property of the blowup of the corresponding closed subscheme of Spec A. -/
theorem affineBlowupMap_isBlowUp (I : Ideal A) : IsBlowUp (specIdealSheaf I) (affineBlowupMap I) :=
  isBlowUp_of_rees_grading_eq I _ _ (rees_gradings_eq I) (degreeZeroEquiv I)
    (reesAlgebra.gradingZeroEquiv I).symm (fun _ => rfl) (affineBlowUp.isBlowUp I)

variable {X : Scheme.{u}}

/-- At its center the ideal of a reduced closed point has stalk the maximal ideal. -/
theorem point_ideal_stalk (x : X) (closed : IsClosed {x}) :
    (vanishingIdeal (⟨{x},closed⟩ : Closeds X)).stalkIdeal x = maximalIdeal (X.presheaf.stalk x) := by
  obtain ⟨_,⟨U,hu,rfl⟩,hx,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let V : X.affineOpens := ⟨U,hu⟩
  let := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  have loc := V.property.isLocalization_stalk ⟨x,hx⟩
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map_germ _ V hx,point_ideal_on_affine x closed V hx]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal _ _

/-- The local-ring blowup used for the numerical decrease is a pullback of
the global point blowup and has exactly the same stalks over its image. -/
theorem point_blowup_stalk_square (x : X) (closed : IsClosed {x}) :
    let A := X.presheaf.stalk x
    let m := maximalIdeal A
    let J := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    ∃ φ : affineBlowup m ⟶ blowUp J, IsPullback φ (affineBlowupMap m) (blowUpπ J) (X.fromSpecStalk x) ∧
      IsPreimmersion φ ∧ (∀ z, IsIso (φ.stalkMap z)) := by
  let A := X.presheaf.stalk x
  let m := maximalIdeal A
  let J := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
  have := flat_fromSpecStalk x
  have localBlowup : IsBlowUp (J.comap (X.fromSpecStalk x)) (affineBlowupMap m) := by
    rw [comap_fromSpecStalk_eq_specIdealSheaf,point_ideal_stalk x closed]
    exact affineBlowupMap_isBlowUp m
  obtain ⟨φ,H⟩ := (blowUp.isBlowUp J).exists_isPullback_of_flat (X.fromSpecStalk x) localBlowup
  exact ⟨φ,H,isPreimmersion_of_isPullback_fromSpecStalk H,isIso_stalkMap_of_isPullback_fromSpecStalk H⟩

/-- A closed point above the blown-up point on an arbitrary scheme has a
regular local ring of dimension two whenever the center does. -/
theorem global_point_blowup_regular_over_center (x : X) (closed : IsClosed {x})
    [IsRegularLocalRing (X.presheaf.stalk x)] (dim : ringKrullDim (X.presheaf.stalk x) = 2)
    (z : blowUp (vanishingIdeal (⟨{x},closed⟩ : Closeds X))) (hz : IsClosed {z})
    (center : blowUpπ _ z = x) :
    let B := blowUp (vanishingIdeal (⟨{x},closed⟩ : Closeds X))
    IsRegularLocalRing (B.presheaf.stalk z) ∧ ringKrullDim (B.presheaf.stalk z) = 2 := by
  let J := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
  let A := X.presheaf.stalk x
  obtain ⟨φ,H,pre,stalk⟩ := point_blowup_stalk_square x closed
  obtain ⟨w,hw,-⟩ := Scheme.exists_preimage_of_isPullback H z (closedPoint A)
    (center.trans Scheme.fromSpecStalk_closedPoint.symm)
  change φ w = z at hw
  have preimage : φ ⁻¹' ({z} : Set (blowUp J)) = {w} := by
    ext v
    exact ⟨fun h => φ.isEmbedding.injective ((show φ v = z from h).trans hw.symm),fun h => (show v = w from h) ▸ hw⟩
  have cw : IsClosed {w} := preimage ▸ hz.preimage φ.continuous
  obtain ⟨reg,d⟩ := point_blowup_regular_at_closed dim w cw
  let e := (asIso (φ.stalkMap w)).commRingCatIsoToRingEquiv
  have result : IsRegularLocalRing ((blowUp J).presheaf.stalk (φ w)) ∧ ringKrullDim ((blowUp J).presheaf.stalk (φ w)) = 2 :=
    ⟨IsRegularLocalRing.of_ringEquiv e.symm,(ringKrullDim_eq_of_ringEquiv e).trans d⟩
  exact hw ▸ result

end Resolution.Lipman
