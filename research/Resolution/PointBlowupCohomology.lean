import research.Resolution.SurfacePointBlowup
import research.Resolution.BlowupAwayFromCenter

/-! Birationality and first cohomology for blowups at closed regular surface points. -/
noncomputable section

namespace Resolution.Lipman

open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} [IsIntegral X]

private theorem integral_piece (I : X.IdealSheafData) (U : X.affineOpens)
    (s : affineBlowUp (I.ideal U)) : IsIntegral (affineBlowUp (I.ideal U)) := by
  let j := blowUp.ι I U
  have inside : blowUpπ I (j s) ∈ U.val := (blowUp.opensRange_ι I U).le (show j s ∈ j.opensRange from ⟨s,rfl⟩)
  have : Nonempty U.val := ⟨⟨_,inside⟩⟩
  apply Resolution.integralProj
  intro eq
  exact s.not_irrelevant_le (eq ▸ bot_le)

theorem integral_blowup_of_dense_complement (I : X.IdealSheafData) (hd : Dense (I.support.compl : Set X)) :
    IsIntegral (blowUp I) ∧ Scheme.BirationalOver (blowUpπ I) (𝟙 X) := by
  let p := blowUpπ I
  let O : X.Opens := I.support.compl
  let B := p ⁻¹ᵁ O
  have iso : IsIso (p ∣_ O) := blowUp.isIso_π_restrict_compl_support I
  have : Nonempty O.toScheme := hd.nonempty.to_subtype
  have : IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
  have : IsIntegral B.toScheme := IsIntegral.of_isIso (inv (p ∣_ O))
  have irr : IsIrreducible (B : Set (blowUp I)) := @IsIrreducible.of_subtype _ _ _ (inferInstanceAs (IrreducibleSpace B.toScheme))
  have dense : Dense (B : Set (blowUp I)) := by
    apply dense_iff_inter_open.mpr
    intro W hW ⟨y,hy⟩
    obtain ⟨U,inside⟩ := blowUp.exists_mem_opensRange_ι I y
    let j := blowUp.ι I U
    obtain ⟨s,hs⟩ := Scheme.Hom.mem_opensRange.mp inside
    have := integral_piece I U s
    have u : p y ∈ U.val := (blowUp.opensRange_ι I U).le inside
    obtain ⟨x,hxU,hxO⟩ := dense_iff_inter_open.mp hd U.val U.val.isOpen ⟨p y,u⟩
    obtain ⟨z,hz⟩ := exists_π_eq_of_notMem_support I hxO
    have v : z ∈ j.opensRange := (blowUp.opensRange_ι I U).ge (show p z ∈ U.val from hz ▸ hxU)
    obtain ⟨t,ht⟩ := Scheme.Hom.mem_opensRange.mp v
    have sW : j s ∈ W := hs ▸ hy
    have tB : j t ∈ B := ht ▸ (show p z ∈ O from hz ▸ hxO)
    obtain ⟨r,hrW,hrB⟩ := nonempty_preirreducible_inter (hW.preimage j.continuous)
      (B.isOpen.preimage j.continuous) (show (j ⁻¹' W).Nonempty from ⟨s,sW⟩)
      (show (j ⁻¹' (B : Set (blowUp I))).Nonempty from ⟨t,tB⟩)
    exact ⟨j r,hrW,hrB⟩
  have : IrreducibleSpace (blowUp I) := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set (blowUp I))
    rw [← dense.closure_eq]
    exact irr.closure)
  have : IsReduced (blowUp I) := by
    apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro y
    obtain ⟨U,inside⟩ := blowUp.exists_mem_opensRange_ι I y
    obtain ⟨s,rfl⟩ := Scheme.Hom.mem_opensRange.mp inside
    have := integral_piece I U s
    let e := asIso ((blowUp.ι I U).stalkMap s)
    exact isReduced_of_injective e.hom.hom e.commRingCatIsoToRingEquiv.injective
  refine ⟨isIntegral_of_irreducibleSpace_of_isReduced _,⟨⟨B,dense,O,hd,asIso (p ∣_ O)⟩,?_⟩⟩
  change ((p ∣_ O) ≫ O.ι ≫ 𝟙 X) = (B.ι ≫ p)
  rw [Category.comp_id,morphismRestrict_ι]

theorem point_ideal_dense_complement (x : X) (closed : IsClosed {x})
    (dim : ringKrullDim (X.presheaf.stalk x) = 2) :
    Dense ((vanishingIdeal (⟨{x},closed⟩ : Closeds X)).support.compl : Set X) := by
  have ne : genericPoint X ≠ x := by
    rintro rfl
    change ringKrullDim X.functionField = 2 at dim
    rw [ringKrullDim_eq_zero_of_field] at dim
    contradiction
  apply IsOpen.dense (Opens.isOpen _)
  refine ⟨genericPoint X,?_⟩
  rw [Closeds.coe_compl,coe_support_vanishingIdeal]
  exact ne

/-- Blowing up the reduced point is a proper birational modification and
preserves the first cohomology of the structure sheaf, in every characteristic. -/
theorem regular_point_blowup_cohomology [IsLocallyNoetherian X]
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (x : X) (closed : IsClosed {x}) [IsRegularLocalRing (X.presheaf.stalk x)]
    (dim : ringKrullDim (X.presheaf.stalk x) = 2)
    {A : Type u} [CommRing A] (a : A →+* Γ(X,⊤)) :
    let I := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    let p := blowUpπ I
    IsIntegral (blowUp I) ∧ IsProper p ∧ Scheme.BirationalOver p (𝟙 X) ∧
      Nonempty (firstCohomology X A (structureModule X a) ≃ₗ[A]
        firstCohomology (blowUp I) A (structureModule (blowUp I) (p.appTop.hom.comp a))) := by
  let I := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
  let p := blowUpπ I
  obtain ⟨integral,bir⟩ := integral_blowup_of_dense_complement I (point_ideal_dense_complement x closed dim)
  have proper : IsProper p := blowUp.isProper_π I
  exact ⟨integral,proper,bir,⟨split_cover_H1_equiv p bir normal (regular_point_blowup_local_split x closed dim) a⟩⟩

variable {A : Type u} [CommRing A]

/-- A finite succession of blowups at closed regular two-dimensional points.
Each step starts on a normal integral locally Noetherian scheme. -/
inductive NormalPointBlowups {X₀ : Scheme.{u}} (p₀ : X₀ ⟶ Spec (.of A)) :
    {Y : Scheme.{u}} → (Y ⟶ Spec (.of A)) → Prop
  | start : NormalPointBlowups p₀ p₀
  | step {Y : Scheme.{u}} {p : Y ⟶ Spec (.of A)} (earlier : NormalPointBlowups p₀ p)
      [IsIntegral Y] [IsLocallyNoetherian Y] (normal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
      (y : Y) (closed : IsClosed {y}) [IsRegularLocalRing (Y.presheaf.stalk y)]
      (dim : ringKrullDim (Y.presheaf.stalk y) = 2) :
      NormalPointBlowups p₀ (blowUpπ (vanishingIdeal (⟨{y},closed⟩ : Closeds Y)) ≫ p)

private theorem baseToGlobal_composite {X Y : Scheme.{u}} (g : Y ⟶ X) (p : X ⟶ Spec (.of A)) :
    g.appTop.hom.comp (baseToGlobal p) = baseToGlobal (g ≫ p) := by
  unfold baseToGlobal
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- Finite sequences preserve the entire first cohomology module. -/
theorem H1_equiv_of_normal_point_blowups {X₀ Y : Scheme.{u}}
    {p₀ : X₀ ⟶ Spec (.of A)} {q : Y ⟶ Spec (.of A)} (seq : NormalPointBlowups p₀ q) :
    Nonempty (firstCohomology X₀ A (structureModule X₀ (baseToGlobal p₀)) ≃ₗ[A]
      firstCohomology Y A (structureModule Y (baseToGlobal q))) := by
  induction seq with
  | start => exact ⟨LinearEquiv.refl _ _⟩
  | @step Y p earlier _ _ normal y closed _ dim ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨_,_,_,⟨d⟩⟩ := regular_point_blowup_cohomology normal y closed dim (baseToGlobal p)
    rw [baseToGlobal_composite] at d
    exact ⟨e.trans d⟩

/-- In the regular-surface argument, domination by such a finite point
blowup sequence suffices to make the first cohomology of a normal model vanish. -/
theorem H1_zero_of_domination_by_point_blowups [IsDomain A] {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsIntegral Z] (q : Y ⟶ Spec (.of A)) (h : Z ⟶ Y) [IsProper h]
    (bir : Scheme.BirationalOver h (𝟙 _)) (normal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (seq : NormalPointBlowups (𝟙 (Spec (.of A))) (h ≫ q)) :
    ∀ e : firstCohomology Y A (structureModule Y (baseToGlobal q)), e = 0 := by
  obtain ⟨E⟩ := H1_equiv_of_normal_point_blowups seq
  have trivialZ : Subsingleton (firstCohomology Z A (structureModule Z (baseToGlobal (h ≫ q)))) := by
    refine ⟨fun s t => E.symm.injective ?_⟩
    exact (affine_H1_zero _ _ (E.symm s)).trans (affine_H1_zero _ _ (E.symm t)).symm
  have H := H1_length_le_of_modification h bir normal (baseToGlobal q)
  rw [baseToGlobal_composite,Module.length_eq_zero_iff.mpr trivialZ] at H
  have trivialY := Module.length_eq_zero_iff.mp (le_antisymm H bot_le)
  exact fun e => Subsingleton.elim e 0

/-- The domination assertion of Stacks 0AHI, specialized to a normal
modification of an affine local surface, yields the uniform bound zero. -/
theorem bounded_model_H1_of_point_blowup_domination [IsDomain A]
    (dominate : ∀ {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of A)) [IsProper q],
      Scheme.BirationalOver q (𝟙 _) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
      ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (h : Z ⟶ Y),
        IsProper h ∧ Scheme.BirationalOver h (𝟙 _) ∧ NormalPointBlowups (𝟙 (Spec (.of A))) (h ≫ q)) :
    HasBoundedModelH1 A := by
  refine ⟨0,fun {Y} _ q _ bir normal => ?_⟩
  obtain ⟨Z,iz,h,proper,bh,seq⟩ := dominate q bir normal
  have vanish := H1_zero_of_domination_by_point_blowups q h bh normal seq
  have sub : Subsingleton (firstCohomology Y A (structureModule Y (baseToGlobal q))) :=
    ⟨fun s t => (vanish s).trans (vanish t).symm⟩
  exact (Module.length_eq_zero_iff.mpr sub).le

end Resolution.Lipman
