import research.Resolution.SurfaceIdealPrincipalization
import research.Resolution.FiniteNormalModels

/-! Domination by point blowups for models admitting a blowup with finite
regular surface support. This is the principalization part of Stacks 0AHI. -/
noncomputable section

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
universe u

/-- Every finite chain of regular surface point blowups is birational
over its starting model. -/
theorem normal_point_blowups_birational {S X Y : Scheme.{u}} {q : X ⟶ S} {h : Y ⟶ S}
    (seq : NormalPointBlowups q h) : Scheme.BirationalOver h q := by
  induction seq with
  | start => exact .refl _
  | @step B p _ _ _ _ x closed _ dim ih =>
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds B)
    obtain ⟨e,eq⟩ := (integral_blowup_of_dense_complement C (point_ideal_dense_complement x closed dim)).2
    apply Scheme.BirationalOver.trans (sY := p) _ ih
    refine ⟨e,?_⟩
    simpa only [Scheme.PartialIso.IsOver,Category.comp_id,Category.assoc,Category.id_comp] using
      congrArg (fun j => j ≫ p) eq

/-- If a blowup with finite regular surface support maps to a proper
birational model over the base, that model is itself dominated by a finite
point-blowup sequence via a proper birational morphism. -/
theorem dominate_model_from_finite_support_blowup {X M : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsIntegral M]
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : M ⟶ X) [IsProper f] (bir : Scheme.BirationalOver f (𝟙 _))
    (I : X.IdealSheafData) [Fintype I.support]
    (closed : ∀ y ∈ I.support, IsClosed ({y} : Set X))
    (reg : ∀ y ∈ I.support, IsRegularLocalRing (X.presheaf.stalk y))
    (dim : ∀ y ∈ I.support, ringKrullDim (X.presheaf.stalk y) = 2)
    (lift : blowUp I ⟶ M) (comm : (lift ≫ f) = blowUpπ I) :
    ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (g : Y ⟶ M),
      IsProper g ∧ Scheme.BirationalOver g (𝟙 _) ∧ NormalPointBlowups (𝟙 X) (g ≫ f) := by
  obtain ⟨Y,h,iy,ph,dh,seq,invI⟩ := principalize_finite_surface_ideal normal I closed reg dim
  obtain ⟨r,fac⟩ := blowUp.exists_lift I h invI
  let g := r ≫ lift
  have eq : (g ≫ f) = h := by unfold g; rw [Category.assoc,comm,fac]
  have proper : IsProper (g ≫ f) := eq ▸ ph
  have birComp : Scheme.BirationalOver (g ≫ f) (𝟙 X) := eq ▸ normal_point_blowups_birational seq
  exact ⟨Y,iy,g,IsProper.of_comp g f,birational_over_of_composite g f bir birComp,eq ▸ seq⟩

end Resolution.Lipman
