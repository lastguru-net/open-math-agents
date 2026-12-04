import research.Resolution.NormalBlowupChart
import research.Resolution.LocalRationalSingularities

/-! The blowup of a rational surface singularity is normal (Stacks 54.9.4)
and its local rings again satisfy rational-singularity cohomology. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Scheme.IdealSheafData
universe u

private theorem birational_composite {X Y Z : Scheme.{u}} {r : Z ⟶ Y} {s : Y ⟶ X}
    (br : Scheme.BirationalOver r (𝟙 _)) (bs : Scheme.BirationalOver s (𝟙 _)) :
    Scheme.BirationalOver (r ≫ s) (𝟙 _) := by
  obtain ⟨e,he⟩ := br
  apply Scheme.BirationalOver.trans (sY := s) _ bs
  refine ⟨e,?_⟩
  simpa only [Scheme.PartialIso.IsOver,Category.comp_id,Category.assoc,Category.id_comp] using
    congrArg (fun f => f ≫ s) he

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
include k

omit k [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] in
private theorem maximal_ne_bot_of_dim_two (dim : ringKrullDim A = 2) : maximalIdeal A ≠ ⊥ :=
  fun h => (by decide : (0 : WithBot ℕ∞) ≠ 2)
    ((ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr h)).symm.trans dim)

/-- A point blowup of a two-dimensional rational singularity, essentially of
finite type over a field, has integrally closed local rings everywhere. -/
theorem normal_rational_surface_blowup (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A) :
    ∀ x : affineBlowup (maximalIdeal A), IsIntegrallyClosed ((affineBlowup (maximalIdeal A)).presheaf.stalk x) := by
  let m := maximalIdeal A
  have ne : m ≠ ⊥ := maximal_ne_bot_of_dim_two dim
  obtain ⟨q,hq,nq⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let p := affineBlowupMap m
  have : IsIntegral (affineBlowup m) := Resolution.affineBlowup_integral m ⟨q,hq⟩ nq
  have : IsProper p := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have bp : Scheme.BirationalOver p (𝟙 _) := Resolution.affineBlowup_birational m ⟨q,hq⟩ nq
  obtain ⟨N,iN,n,fn,bn,normal⟩ := finite_normal_refinement k A p
  have bnp := birational_composite bn bp
  have : Surjective n := ⟨Scheme.surjective_of_birationalOver_id n bn⟩
  have inv : (extendedBaseIdeal (n ≫ p) m).IsInvertible := by
    rw [extendedBaseIdeal_eq_comap,Scheme.IdealSheafData.comap_comp]
    exact invertible_comap_of_dominant n (affineBlowupMap_isBlowUp m).admissible
  have cover := two_affines_finite_over_surface_blowup dim m n bnp
  apply normal_stalks_blowup_of_complete_powers
  exact fun e d v hv t h => maximal_pow_mem_of_integral_equation _ bnp inv (rat _ bnp normal) cover normal hq nq e v hv h

omit [IsIntegrallyClosed A] in
/-- Every point on a normal surface model finite over a blowup of a rational
singularity again satisfies the rational-singularity cohomology condition. -/
theorem rational_stalks_finite_over_blowup (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A)
    {X : Scheme.{u}} [IsIntegral X] (J : Ideal A) (ν : X ⟶ affineBlowup J) [IsFinite ν]
    (bir : Scheme.BirationalOver (ν ≫ affineBlowupMap J) (𝟙 _))
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∀ x : X, NormalModelH1Vanishes (X.presheaf.stalk x) := by
  let p := ν ≫ affineBlowupMap J
  have : IsProper (affineBlowupMap J) := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have : IsProper p := inferInstanceAs (IsProper (ν ≫ affineBlowupMap J))
  apply local_H1_zero_of_refinements k p
  intro N iN r pr br nn
  have bcomp : Scheme.BirationalOver (r ≫ p) (𝟙 _) := birational_composite br bir
  have : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian (r ≫ p)
  have : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace (r ≫ p)
  have : IsNoetherian N := {}
  obtain ⟨T,fin,cl,single⟩ := normal_surface_fibers_singleton_off_finite r br normal
    ((birational_model_dimension_le (r ≫ p) bcomp).trans_eq dim)
  have zero {M : Scheme.{u}} [IsIntegral M] (q : M ⟶ Spec (.of A)) [IsProper q]
      (bq : Scheme.BirationalOver q (𝟙 _)) (nm : ∀ y : M, IsIntegrallyClosed (M.presheaf.stalk y)) :
      Module.length A (firstCohomology M A (structureModule M (baseToGlobal q))) = 0 :=
    Module.length_eq_zero_iff.mpr ⟨fun x y => (rat _ bq nm x).trans (rat _ bq nm y).symm⟩
  have top : r.appTop.hom.comp (baseToGlobal p) = baseToGlobal (r ≫ p) := by
    unfold baseToGlobal
    rw [Scheme.Hom.comp_appTop]
    rfl
  apply first_direct_image_zero_of_normal_modification r br normal _ _ _ _ T fin cl single
  · rw [zero p bir normal]; exact WithTop.zero_ne_top
  · rw [top,zero p bir normal,zero _ bcomp nn]
  · exact H2_zero_finite_over_surface_blowup dim J ν bir _

/-- The point blowup of a rational local surface has rational singularities
at every point. This statement combines normality with the cohomology condition. -/
theorem rational_surface_blowup (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A) :
    ∀ x : affineBlowup (maximalIdeal A), IsIntegrallyClosed ((affineBlowup (maximalIdeal A)).presheaf.stalk x) ∧
      NormalModelH1Vanishes ((affineBlowup (maximalIdeal A)).presheaf.stalk x) := by
  let m := maximalIdeal A
  have ne : m ≠ ⊥ := maximal_ne_bot_of_dim_two dim
  obtain ⟨q,hq,nq⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have : IsIntegral (affineBlowup m) := Resolution.affineBlowup_integral m ⟨q,hq⟩ nq
  have bir := Resolution.affineBlowup_birational m ⟨q,hq⟩ nq
  have norm := normal_rational_surface_blowup k dim rat
  have van := rational_stalks_finite_over_blowup k dim rat m (𝟙 _) (by simpa using bir) norm
  exact fun x => ⟨norm x,van x⟩

end Resolution.Lipman

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing Scheme.IdealSheafData TopologicalSpace
universe v

/-- The cohomological condition on a local ring is invariant under a ring
isomorphism. Restriction of coefficients compares the two H¹ groups. -/
theorem NormalModelH1Vanishes.of_equiv {R S : Type v} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (h : NormalModelH1Vanishes R) : NormalModelH1Vanishes S := by
  let := e.toRingHom.toAlgebra
  have : IsLocalHom (algebraMap R S) := IsLocalHom.of_surjective e.toRingHom e.surjective
  let v := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have : IsIso (CommRingCat.ofHom (algebraMap R S)) := e.toCommRingCatIso.isIso_hom
  have : IsIso v := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  intro M im q pq bq nm z
  have bir := birational_composite bq (v.birationalOver (𝟙 _) v (Category.comp_id _))
  have vanish := h (q ≫ v) bir nm
  have eq : baseToGlobal (q ≫ v) = (baseToGlobal q).comp (algebraMap R S) := by
    simpa using model_global_square (q ≫ v) q (𝟙 M) (Category.id_comp _)
  have zero : Module.length R (firstCohomology M R (structureModule M (baseToGlobal (q ≫ v)))) = 0 := Module.length_eq_zero_iff.mpr (show Subsingleton (firstCohomology M R
    (structureModule M (baseToGlobal (q ≫ v)))) from ⟨fun x y => (vanish x).trans (vanish y).symm⟩)
  rw [eq] at zero
  have := Module.length_eq_zero_iff.mp (le_antisymm
    ((H1_structure_length_le_restricted (A := R) (baseToGlobal q)).trans_eq zero) bot_le)
  exact Subsingleton.elim _ _

/-- Blowing up a closed rational surface point in a normal scheme with
rational singularities preserves normality and rationality everywhere. -/
theorem global_rational_surface_point_blowup {X : Scheme.{v}} [IsLocallyNoetherian X]
    (normal : ∀ y : X, IsIntegrallyClosed (X.presheaf.stalk y))
    (rat : ∀ y : X, NormalModelH1Vanishes (X.presheaf.stalk y))
    (x : X) [IsDomain (X.presheaf.stalk x)] (closed : IsClosed ({x} : Set X))
    (dim : ringKrullDim (X.presheaf.stalk x) = 2) (k : Type v) [Field k]
    [Algebra k (X.presheaf.stalk x)] [Algebra.EssFiniteType k (X.presheaf.stalk x)] :
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    ∀ z : blowUp C, IsIntegrallyClosed ((blowUp C).presheaf.stalk z) ∧
      NormalModelH1Vanishes ((blowUp C).presheaf.stalk z) := by
  intro C z
  let p := blowUpπ C
  by_cases above : p z = x
  · have := normal x
    obtain ⟨φ,H,_,st⟩ := point_blowup_stalk_square x closed
    obtain ⟨w,hw,-⟩ := Scheme.exists_preimage_of_isPullback H z (closedPoint (X.presheaf.stalk x))
      (above.trans Scheme.fromSpecStalk_closedPoint.symm)
    change φ w = z at hw
    obtain ⟨norm,van⟩ := rational_surface_blowup k dim (rat x) w
    let e := (asIso (φ.stalkMap w)).commRingCatIsoToRingEquiv.symm
    have h : IsIntegrallyClosed ((blowUp C).presheaf.stalk (φ w)) ∧ NormalModelH1Vanishes ((blowUp C).presheaf.stalk (φ w)) :=
      ⟨IsIntegrallyClosed.of_equiv e,NormalModelH1Vanishes.of_equiv e van⟩
    exact hw ▸ h
  · have away : p z ∉ C.support := by
      change p z ∉ (C.support : Set X)
      rwa [coe_support_vanishingIdeal]
    have := stalkMap_isIso_off_blowup_center C z away
    let e := (asIso (p.stalkMap z)).commRingCatIsoToRingEquiv
    have := normal (p z)
    exact ⟨IsIntegrallyClosed.of_equiv e,NormalModelH1Vanishes.of_equiv e (rat (p z))⟩

end Resolution.Lipman
