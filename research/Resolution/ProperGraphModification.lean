import research.Resolution.LipmanSurfaceBound

/-! Taking the closure of the graph extends a map to a proper target,
with a proper birational projection that is an isomorphism over the whole
original domain. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u

/-- A map from a nonempty open of a Noetherian integral scheme to a proper
scheme over the same base extends to a modification of the entire source.
The modification is an isomorphism over the given open. -/
theorem exists_proper_graph_modification {X Y S : Scheme.{u}} [IsIntegral X] [NoetherianSpace X]
    (s : X ⟶ S) (q : Y ⟶ S) [IsProper q] (U : X.Opens) [Nonempty U]
    (g : U.toScheme ⟶ Y) (base_eq : (U.ι ≫ s) = g ≫ q) :
    ∃ (G : Scheme.{u}) (_ : IsIntegral G) (p : G ⟶ X) (v : G ⟶ Y) (j : U.toScheme ⟶ G),
      IsProper p ∧ Scheme.BirationalOver p (𝟙 X) ∧ IsIso (p ∣_ U) ∧
      IsOpenImmersion j ∧ (j ≫ p) = U.ι ∧ (j ≫ v) = g ∧ (p ≫ s) = (v ≫ q) := by
  have : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  let h := pullback.lift U.ι g base_eq
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have := Lipman.image_integral_of_integral_source h
  let G := h.image
  let p : G ⟶ X := h.imageι ≫ pullback.fst s q
  let v : G ⟶ Y := h.imageι ≫ pullback.snd s q
  let j := h.toImage
  have : IsProper p := inferInstanceAs (IsProper (h.imageι ≫ pullback.fst s q))
  have jp : (j ≫ p) = U.ι := by rw [show (j ≫ p) = _ from h.toImage_imageι_assoc _, pullback.lift_fst]
  have jv : (j ≫ v) = g := by rw [show (j ≫ v) = _ from h.toImage_imageι_assoc _, pullback.lift_snd]
  have comp : (p ≫ s) = v ≫ q := by simp only [p,v,Category.assoc,pullback.condition]
  let V := p ⁻¹ᵁ U
  let r := p ∣_ U
  let H := isPullback_morphismRestrict p U
  have w : ((𝟙 _) ≫ U.ι) = j ≫ p := (Category.id_comp _).trans jp.symm
  let a := H.lift (𝟙 _) j w
  have ar : (a ≫ r) = 𝟙 _ := H.lift_fst ..
  have av : (a ≫ V.ι) = j := H.lift_snd ..
  have : IsDominant (a ≫ V.ι) := av ▸ inferInstanceAs (IsDominant h.toImage)
  have : IsDominant a := IsDominant.of_comp_of_isOpenImmersion a (g := V.ι)
  have ra : (r ≫ a) = 𝟙 _ := by
    refine ext_of_isDominant_of_isSeparated r ?_ a ?_
    · simp [Category.assoc,ar]
    · simp [← Category.assoc,ar]
  have iso : IsIso r := ⟨a,ra,ar⟩
  have : IsIso a := by rw [show a = inv r from IsIso.eq_inv_of_hom_inv_id ra]; infer_instance
  have oj : IsOpenImmersion j := av ▸ inferInstanceAs (IsOpenImmersion (a ≫ V.ι))
  have : Nonempty V.toScheme := Nonempty.map a (inferInstance : Nonempty U.toScheme)
  have bir : Scheme.BirationalOver p (𝟙 X) := by
    refine ⟨⟨V,V.isOpen.dense (Set.nonempty_coe_sort.mp ‹Nonempty V.toScheme›),U,
      U.isOpen.dense (Set.nonempty_coe_sort.mp ‹Nonempty U›),asIso r⟩,?_⟩
    change ((p ∣_ U) ≫ U.ι ≫ 𝟙 X) = V.ι ≫ p
    rw [Category.comp_id,morphismRestrict_ι]
  exact ⟨G,inferInstance,p,v,j,inferInstance,bir,iso,oj,jp,jv,comp⟩

end Resolution
