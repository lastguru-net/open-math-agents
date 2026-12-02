import research.Resolution.DirectImageLifting
import research.Resolution.StalkNeighborhoods
import research.Resolution.RationalRegularity

/-! Spreading compatible rational lifts to a neighborhood and lifting their common
class when the first derived direct image vanishes. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u
variable {X Z T : Scheme.{u}} [IsIntegral Z] [NoetherianSpace Z] {A : Type u} [CommRing A]
    (x : X) {p : Z ⟶ X} {j : T ⟶ Z} {h : T ⟶ Spec (X.presheaf.stalk x)}
    (sq : IsPullback j h p (X.fromSpecStalk x))

omit [IsIntegral Z] [NoetherianSpace Z] in
include sq in
theorem localized_mem_neighborhood (U : X.Opens) (hx : x ∈ U) (t : T) : p (j t) ∈ U :=
  ((range_localized_scheme x sq (j t)).mp (Set.mem_range_self t)).mem_open U.isOpen hx

attribute [local instance] nonemptyOpenInf
include sq in
/-- A single rational function represents finitely many prescribed local principal
parts, compatible above the local base, if the first direct image vanishes. -/
theorem lift_local_rational_family (a : A →+* Γ(Z,⊤))
    (van : IsZero (((pushModules p A).rightDerived 1).obj (structureModule Z a)))
    {ι : Type u} [Finite ι] [Nonempty ι] (V : ι → Z.Opens) (c : ι → Z.functionField)
    (ne : ∀ i, ∃ t : T, j t ∈ V i) (cover : ∀ t : T, ∃ i, j t ∈ V i)
    (agree : ∀ i l, j ⁻¹ᵁ (V i ⊓ V l) ≤ j ⁻¹ᵁ rationalRegularLocus Z (c i - c l)) :
    ∃ v : Z.functionField, ∀ i, j ⁻¹ᵁ V i ≤ j ⁻¹ᵁ rationalRegularLocus Z (v - c i) := by
  classical
  obtain ⟨D,xd,cov⟩ := open_le_near_stalk x sq ⊤ (iSup V)
    (fun t _ => Opens.mem_iSup.mpr (cover t))
  choose E xe compat using fun i l => open_le_near_stalk x sq (V i ⊓ V l)
    (rationalRegularLocus Z (c i - c l)) (agree i l)
  let U := D ⊓ ⨅ k : ι × ι, E k.1 k.2
  have xu : x ∈ U := by
    refine ⟨xd,?_⟩
    change x ∈ (((⨅ k : ι × ι, E k.1 k.2) : X.Opens) : Set X)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr (fun k => xe k.1 k.2)
  let W (i : ι) := V i ⊓ p ⁻¹ᵁ U
  have inc (i : ι) : W i ≤ p ⁻¹ᵁ U := inf_le_right
  have nw (i : ι) : Nonempty (W i) := by
    obtain ⟨t,ht⟩ := ne i
    exact ⟨⟨j t,ht,localized_mem_neighborhood x sq U xu t⟩⟩
  have unionW : iSup W = p ⁻¹ᵁ U := by
    apply le_antisymm (iSup_le inc)
    intro z hz
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (cov (show z ∈ (⊤ : Z.Opens) ⊓ p ⁻¹ᵁ D from ⟨trivial,hz.1⟩))
    exact Opens.mem_iSup.mpr ⟨i,hi,hz⟩
  let s (i : ι) := rationalClass a (W i) (c i)
  have glued : TopCat.Presheaf.IsCompatible (X := TopCat.of Z) (principalParts a).obj W s := by
    intro i l
    change moduleRes _ inf_le_left (rationalClass a (W i) (c i)) = moduleRes _ inf_le_right (rationalClass a (W l) (c l))
    rw [rationalClass_res,rationalClass_res,← sub_eq_zero,← map_sub]
    apply (rationalClass_zero_iff_le_regularLocus a _ _).mpr
    intro z hz
    have le : U ≤ E i l := (inf_le_right (a := D)).trans (iInf_le (fun k : ι × ι => E k.1 k.2) (i,l))
    exact compat i l (show z ∈ (V i ⊓ V l) ⊓ p ⁻¹ᵁ E i l from ⟨⟨hz.1.1,hz.2.1⟩,le hz.1.2⟩)
  let Q := principalParts a
  obtain ⟨b,hb,_⟩ := TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of Z) Q W (p ⁻¹ᵁ U)
    (fun i => homOfLE (inc i)) unionW.ge s glued
  let F := pushModules p A
  have : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} A) p.base).isRightAdjoint
  have := rationalFunctions_mono a
  have ep : Epi (F.map (toPrincipalParts a)) := map_cokernel_epi_of_first_rightDerived_zero F _ van
  have localLift := (TopCat.Presheaf.isLocallySurjective_iff (X := TopCat.of X) (C := ModuleCat.{u} A) _).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of X) (C := ModuleCat.{u} A) _).mpr ep)
  obtain ⟨U',sub,⟨d,hd⟩,hx'⟩ := localLift U b x xu
  have wn (i : ι) : Nonempty (V i ⊓ p ⁻¹ᵁ U' : Z.Opens) := by
    obtain ⟨t,ht⟩ := ne i
    exact ⟨⟨j t,ht,localized_mem_neighborhood x sq U' hx' t⟩⟩
  have : Nonempty (p ⁻¹ᵁ U') := (wn (Classical.arbitrary ι)).map fun t => ⟨t.val,t.property.2⟩
  obtain ⟨v,rfl⟩ := (rationalSection a (p ⁻¹ᵁ U')).surjective d
  change rationalClass a (p ⁻¹ᵁ U') v = moduleRes Q (p.preimage_mono sub) b at hd
  refine ⟨v,fun i t ht => ?_⟩
  let L := V i ⊓ p ⁻¹ᵁ U'
  have : Nonempty L := wn i
  have lw : L ≤ W i := inf_le_inf_left _ (p.preimage_mono sub)
  have eq : rationalClass a L v = rationalClass a L (c i) := by
    rw [← rationalClass_res a (V := L) (U := p ⁻¹ᵁ U') inf_le_right,hd,moduleRes_comp]
    have lifted : moduleRes Q (inc i) b = rationalClass a (W i) (c i) := hb i
    rw [← rationalClass_res a lw,← lifted,moduleRes_comp]
  apply ((rationalClass_zero_iff_le_regularLocus a L _).mp (by rw [map_sub,eq,sub_self]))
  exact ⟨ht,localized_mem_neighborhood x sq U' hx' t⟩

end Resolution.Lipman
