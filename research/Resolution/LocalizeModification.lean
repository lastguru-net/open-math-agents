import research.Resolution.LocalModelBlowup

/-! Restricting a proper birational modification to the spectrum of a local ring. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u

variable {X Z T : Scheme.{u}} [IsIntegral X] [IsIntegral Z] (x : X)
    {p : Z ⟶ X} [IsProper p] (bir : Scheme.BirationalOver p (𝟙 _))
    {j : T ⟶ Z} {h : T ⟶ Spec (X.presheaf.stalk x)}
    (sq : IsPullback j h p (X.fromSpecStalk x))

omit [IsIntegral X] in
include bir sq in
/-- The localized modification contains a point above the generic point of its global source. -/
theorem generic_point_in_localized_modification : ∃ t : T, j t = genericPoint Z := by
  obtain ⟨z,hz⟩ := Scheme.surjective_of_birationalOver_id p bir x
  have spec : p (genericPoint Z) ⤳ x := hz ▸ (genericPoint_specializes z).map p.continuous
  obtain ⟨v,hv⟩ := Scheme.range_fromSpecStalk.ge spec
  obtain ⟨t,ht,_⟩ := Scheme.exists_preimage_of_isPullback sq (genericPoint Z) v hv.symm
  exact ⟨t,ht⟩

include bir sq in
/-- Proper birational modifications stay integral and birational over the local ring at
any point of the target. The horizontal map identifies all source stalks over its image. -/
theorem localize_proper_birational :
    IsIntegral T ∧ IsProper h ∧ Scheme.BirationalOver h (𝟙 _) ∧ ∀ t : T, IsIso (j.stalkMap t) := by
  obtain ⟨t,ht⟩ := generic_point_in_localized_modification x bir sq
  have pre := isPreimmersion_of_isPullback_fromSpecStalk sq
  have stalk := isIso_stalkMap_of_isPullback_fromSpecStalk sq
  have gen : IsGenericPoint t (Set.univ : Set T) := by
    rw [isGenericPoint_iff_specializes]
    intro y
    simp only [Set.mem_univ, iff_true]
    exact j.isEmbedding.isInducing.specializes_iff.mp (ht ▸ genericPoint_specializes (j y))
  have : IrreducibleSpace T := (irreducibleSpace_def _).mpr gen.isIrreducible
  have : IsReduced T := by
    apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro y
    exact isReduced_of_injective (asIso (j.stalkMap y)).inv.hom
      (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv.symm.injective
  have integral := isIntegral_of_irreducibleSpace_of_isReduced T
  have proper : IsProper h := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq (inferInstance : IsProper p)
  obtain ⟨U,du,iu⟩ := exists_dense_isIso_restriction p bir
  let V := X.fromSpecStalk x ⁻¹ᵁ U
  have e : j ⁻¹ᵁ (p ⁻¹ᵁ U) = h ⁻¹ᵁ V := congrArg (fun f => f ⁻¹ᵁ U) sq.w
  have s := Scheme.Hom.isPullback_resLE sq (UT := V) (US := U) le_rfl
    (UX := p ⁻¹ᵁ U) le_rfl (UY := h ⁻¹ᵁ V) (by rw [e, inf_idem])
  simp only [Scheme.Hom.resLE_eq_morphismRestrict] at s
  have iso : IsIso (h ∣_ V) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := MorphismProperty.isomorphisms Scheme) s iu
  obtain ⟨z,hz⟩ := Scheme.surjective_of_birationalOver_id p bir du.nonempty.choose
  have mem : p (genericPoint Z) ∈ U :=
    ((genericPoint_specializes z).map p.continuous).mem_open U.isOpen (hz ▸ du.nonempty.choose_spec)
  have th : t ∈ h ⁻¹ᵁ V := by
    rw [← e]
    change p (j t) ∈ U
    rwa [ht]
  refine ⟨integral,proper,⟨⟨h ⁻¹ᵁ V,(h ⁻¹ᵁ V).isOpen.dense ⟨t,th⟩,V,V.isOpen.dense ⟨h t,th⟩,
    asIso (h ∣_ V)⟩,?_⟩,stalk⟩
  change ((h ∣_ V) ≫ V.ι ≫ 𝟙 _) = ((h ⁻¹ᵁ V).ι ≫ h)
  rw [Category.comp_id,morphismRestrict_ι]

end Resolution.Lipman
