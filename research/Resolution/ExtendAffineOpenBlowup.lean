import research.Resolution.IsolatedPointResolution
import research.Resolution.ClosedSupportColength

/-! Extending an affine blowup to a proper birational modification of a
variety when its center stays closed in the variety. -/

noncomputable section
namespace Resolution
open Lipman Lipman.FormalPointChart AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Scheme.IdealSheafData
universe u

private theorem restrict_extended_ideal {U X : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i]
    [QuasiCompact i] (J : U.IdealSheafData) : (J.map i).comap i = J := by
  let f := J.subschemeι
  have square : IsPullback f (𝟙 _) i (f ≫ i) := .of_vert_isIso_mono ⟨by simp⟩
  ext1
  funext V
  rw [ideal_comap_of_isOpenImmersion]
  have eq := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion (f ≫ i) f (𝟙 _) i square V
  simpa only [f,Scheme.IdealSheafData.map,ker_subschemeι] using eq.symm

/-- A blowup in an affine open extends globally if the image of its center
is closed. Regularity outside the affine open is preserved. -/
theorem extend_affine_open_blowup {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {A : Type u} [CommRing A] (i : Spec (.of A) ⟶ X) [IsOpenImmersion i] [QuasiCompact i]
    (J : Ideal A) (closed : IsClosed (i '' PrimeSpectrum.zeroLocus (J : Set A)))
    (outside : ∃ a : Spec (.of A), a ∉ PrimeSpectrum.zeroLocus (J : Set A))
    (reg : ∀ x : X, x ∉ Set.range i → IsRegularLocalRing (X.presheaf.stalk x)) :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ X), IsIntegral Y ∧ IsProper p ∧ Scheme.BirationalOver p (𝟙 X) ∧
      ∃ j : affineBlowUp J ⟶ Y, IsOpenImmersion j ∧ ∀ y, y ∉ Set.range j →
        IsRegularLocalRing (Y.presheaf.stalk y) := by
  let I := (specIdealSheaf J).map i
  have sup : (I.support : Set X) = i '' PrimeSpectrum.zeroLocus (J : Set A) := by
    rw [show I = _ from rfl,support_map,Closeds.coe_closure,Lipman.specIdealSheaf_support,closed.closure_eq]
  let p := blowUpπ I
  have dense : Dense (I.support.compl : Set X) := by
    apply IsOpen.dense I.support.compl.isOpen
    obtain ⟨a,ha⟩ := outside
    refine ⟨i a,?_⟩
    rw [Closeds.coe_compl,sup]
    rintro ⟨b,hb,eq⟩
    exact ha (i.isOpenEmbedding.injective eq ▸ hb)
  obtain ⟨integ,bir⟩ := integral_blowup_of_dense_complement I dense
  have bl : IsBlowUp (I.comap i) (affineBlowUp.π J) := by
    rw [show I = _ from rfl,restrict_extended_ideal]
    exact affineBlowUp.isBlowUp J
  obtain ⟨j,sq⟩ := (blowUp.isBlowUp I).exists_isPullback_of_flat i bl
  have : IsOpenImmersion j := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  refine ⟨_,p,integ,blowUp.isProper_π I,bir,j,this,?_⟩
  intro y hy
  have range : Set.range j = p ⁻¹' Set.range i := by
    rw [← Scheme.Pullback.range_fst]
    exact range_eq_range_of_surjective j _ sq.isoPullback.hom sq.isoPullback_hom_fst
  have away : p y ∉ Set.range i := by rwa [range] at hy
  have off : p y ∈ (I.support.compl : Set X) := by
    rw [Closeds.coe_compl,sup]
    exact fun h => away (Set.image_subset_range _ _ h)
  have := stalkMap_isIso_off_blowup_center I y off
  have := reg _ away
  exact IsRegularLocalRing.of_ringEquiv (asIso (p.stalkMap y)).commRingCatIsoToRingEquiv

end Resolution
