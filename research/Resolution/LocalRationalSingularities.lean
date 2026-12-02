import research.Resolution.LocalPrincipalParts
import research.Resolution.PrincipalPartCriterion
import research.Resolution.CofinalLocalModels
import research.Resolution.NormalSurfaceRefinements

/-! Local first-cohomology vanishing on the maximal model in the proof of Stacks 0B4P. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u

/-- Vanishing of the first direct image of the structure sheaf implies first
cohomology vanishes on its base change to the local ring at any point. The
coefficient ring for the local cohomology is arbitrary. -/
theorem H1_zero_on_localized_modification {X N T : Scheme.{u}} [IsIntegral X] [IsIntegral N] [IsIntegral T]
    [NoetherianSpace N] [CompactSpace T] (x : X) {n : N ⟶ X} [IsProper n] (bn : Scheme.BirationalOver n (𝟙 _))
    {j : T ⟶ N} {h : T ⟶ Spec (X.presheaf.stalk x)} (sq : IsPullback j h n (X.fromSpecStalk x))
    {A B : Type u} [CommRing A] [CommRing B] (a : A →+* Γ(N,⊤))
    (van : IsZero (((pushModules n A).rightDerived 1).obj (structureModule N a))) (b : B →+* Γ(T,⊤)) :
    ∀ z : firstCohomology T B (structureModule T b), z = 0 := by
  classical
  obtain ⟨η,hη⟩ := generic_point_in_localized_modification x bn sq
  have dom : IsDominant j := by
    constructor
    apply denseRange_iff_closure_range.mpr
    exact Set.eq_univ_of_univ_subset (fun y _ => closure_mono (Set.singleton_subset_iff.mpr
      (show genericPoint N ∈ Set.range j from ⟨η,hη⟩)) (specializes_iff_mem_closure.mp (genericPoint_specializes y)))
  have stalk := isIso_stalkMap_of_isPullback_fromSpecStalk sq
  have pre := isPreimmersion_of_isPullback_fromSpecStalk sq
  have fieldIso : IsIso (rationalPullback j) :=
    ((N.presheaf.stalkCongr (Inseparable.of_eq (image_generic j).symm)) ≪≫ asIso (j.stalkMap (genericPoint T))).isIso_hom
  let e := (asIso (rationalPullback j)).commRingCatIsoToRingEquiv
  apply H1_zero_of_rational_families b
  intro ι fi ni W nW c cover comp
  have from_open (i : ι) : ∃ V : N.Opens, j ⁻¹ᵁ V = W i := by
    obtain ⟨V,hV,eq⟩ := j.isEmbedding.isInducing.isOpen_iff.mp (W i).isOpen
    exact ⟨⟨V,hV⟩,SetLike.coe_injective eq⟩
  choose V eq using from_open
  let d (i : ι) := e.symm (c i)
  have dc (i l : ι) : rationalPullback j (d i - d l) = c i - c l := e.map_sub .. |>.trans (by simp [d])
  have ne (i : ι) : ∃ t : T, j t ∈ V i := by
    obtain ⟨t,ht⟩ := (nW i).some
    exact ⟨t,show t ∈ j ⁻¹ᵁ V i from (eq i).symm ▸ ht⟩
  have coverV (t : T) : ∃ i, j t ∈ V i := by
    obtain ⟨i,hi⟩ := cover t
    exact ⟨i,show t ∈ j ⁻¹ᵁ V i from (eq i).symm ▸ hi⟩
  have cc (i l : ι) : j ⁻¹ᵁ (V i ⊓ V l) ≤ j ⁻¹ᵁ rationalRegularLocus N (d i - d l) := by
    rw [preimage_rationalRegularLocus j stalk,dc]
    change (j ⁻¹ᵁ V i) ⊓ (j ⁻¹ᵁ V l) ≤ _
    rw [eq,eq]
    exact comp i l
  obtain ⟨v,hv⟩ := lift_local_rational_family x sq a van V d ne coverV cc
  refine ⟨e v,fun i => ?_⟩
  have valid := hv i
  rw [eq,preimage_rationalRegularLocus j stalk] at valid
  have vv : rationalPullback j (v - d i) = e v - c i := (e.map_sub ..).trans (by simp [d])
  rwa [vv] at valid

/-- The cohomological condition defining a rational singularity of a normal
local surface. Every normal proper birational model has vanishing H¹(O). -/
def NormalModelH1Vanishes (A : Type u) [CommRing A] : Prop :=
  ∀ {M : Scheme.{u}} [IsIntegral M] (q : M ⟶ Spec (.of A)) [IsProper q],
    Scheme.BirationalOver q (𝟙 _) → (∀ y : M, IsIntegrallyClosed (M.presheaf.stalk y)) →
      ∀ z : firstCohomology M A (structureModule M (baseToGlobal q)), z = 0

/-- Vanishing of the first derived direct image on normal refinements implies
the rational-singularity cohomology condition at each point. -/
theorem local_H1_zero_of_refinements {A : Type u} [CommRing A]
    (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of A)) [IsProper p]
    (van : ∀ {N : Scheme.{u}} [IsIntegral N] (n : N ⟶ X) [IsProper n], Scheme.BirationalOver n (𝟙 _) →
      (∀ y : N, IsIntegrallyClosed (N.presheaf.stalk y)) →
      IsZero (((pushModules n A).rightDerived 1).obj (structureModule N (n.appTop.hom.comp (baseToGlobal p))))) :
    ∀ x : X, NormalModelH1Vanishes (X.presheaf.stalk x) := by
  intro x M im q pq bq nm z
  have : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing k A
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  obtain ⟨N,iN,n,pn,bn,nN,T,iT,j,h,sq,nT,r,pr,br,eq⟩ := cofinal_localizations_of_normal_models k A p x q bq
  have : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian n
  have : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace n
  have : IsNoetherian N := {}
  have : IsProper h := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq pn
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace h
  obtain ⟨f,inj⟩ := H1_injection_of_modification r br nm (baseToGlobal q)
  apply inj
  exact (H1_zero_on_localized_modification x bn sq _ (van n bn nN) _ (f z)).trans f.map_zero.symm

/-- Under Lipman's boundedness hypothesis, a two-dimensional normal local scheme
essentially of finite type over a field admits a normal modification whose local
rings have vanishing first cohomology on every proper normal birational model.
This is the rational-singularity conclusion in the proof of Stacks 0B4P. -/
theorem exists_model_with_rational_stalks {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : ringKrullDim A = 2) (bound : HasBoundedModelH1 A) :
    ∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of A)), IsProper p ∧
      Scheme.BirationalOver p (𝟙 _) ∧ (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) ∧
      ∀ (x : X) {M : Scheme.{u}} [IsIntegral M] (q : M ⟶ Spec (X.presheaf.stalk x)) [IsProper q],
        Scheme.BirationalOver q (𝟙 _) → (∀ y : M, IsIntegrallyClosed (M.presheaf.stalk y)) →
        ∀ z : firstCohomology M (X.presheaf.stalk x) (structureModule M (baseToGlobal q)), z = 0 := by
  obtain ⟨X,ix,p,pp,bp,norm,van⟩ := exists_model_all_normal_refinements_R1_zero k dim bound
  exact ⟨X,ix,p,pp,bp,norm,local_H1_zero_of_refinements k p van⟩

end Resolution.Lipman
