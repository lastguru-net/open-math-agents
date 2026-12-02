import research.Resolution.LocalizeModification

/-! Global normal modifications dominate arbitrary modifications of local rings.
The domination is by the actual scheme-theoretic base change. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.IdealSheafData TopologicalSpace
universe u

/-- An integral scheme locally of finite type over an essentially finite type algebra
over a field admits a finite birational normalization. -/
theorem finite_normal_refinement (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    [Algebra.EssFiniteType k A] {B : Scheme.{u}} [IsIntegral B] (s : B ⟶ Spec (.of A))
    [LocallyOfFiniteType s] :
    ∃ (N : Scheme.{u}) (_ : IsIntegral N) (n : N ⟶ B), IsFinite n ∧
      Scheme.BirationalOver n (𝟙 _) ∧ ∀ z : N, IsIntegrallyClosed (N.presheaf.stalk z) := by
  let a := extensionPoint (X := B) B.functionField
  have fin : IsFinite a.fromNormalization := finite_field_normalization B.functionField k s
  refine ⟨a.normalization,inferInstance,a.fromNormalization,fin,?_,normal_field_normalization B.functionField⟩
  apply birational_of_dominant_generic_section a.fromNormalization a.toNormalization
  rw [Scheme.Hom.toNormalization_fromNormalization]
  change (Spec.map _ ≫ B.fromSpecStalk (genericPoint B)) = _
  rw [show Spec.map (CommRingCat.ofHom (algebraMap B.functionField B.functionField)) = 𝟙 _ by
    rw [Spec.map_eq_id]; rfl,Category.id_comp]

private theorem birational_comp {X Y Z : Scheme.{u}} (r : Z ⟶ Y) (s : Y ⟶ X)
    (br : Scheme.BirationalOver r (𝟙 _)) (bs : Scheme.BirationalOver s (𝟙 _)) :
    Scheme.BirationalOver (r ≫ s) (𝟙 _) := by
  obtain ⟨e,he⟩ := br
  apply Scheme.BirationalOver.trans (sY := s) _ bs
  refine ⟨e,?_⟩
  simpa only [Scheme.PartialIso.IsOver,Category.comp_id,Category.assoc,Category.id_comp] using
    congrArg (fun f => f ≫ s) he

/-- Every normal or nonnormal proper birational model of a local ring is dominated by
the localization of a normal proper birational model of the whole scheme. -/
theorem cofinal_localizations_of_normal_models (k A : Type u) [Field k] [CommRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] {X : Scheme.{u}} [IsIntegral X] [QuasiSeparatedSpace X]
    (s : X ⟶ Spec (.of A)) [LocallyOfFiniteType s] (x : X) {M : Scheme.{u}} [IsIntegral M]
    (q : M ⟶ Spec (X.presheaf.stalk x)) [IsProper q] (bq : Scheme.BirationalOver q (𝟙 _)) :
    ∃ (N : Scheme.{u}) (_ : IsIntegral N) (n : N ⟶ X), IsProper n ∧ Scheme.BirationalOver n (𝟙 _) ∧
      (∀ z : N, IsIntegrallyClosed (N.presheaf.stalk z)) ∧
      ∃ (T : Scheme.{u}) (_ : IsIntegral T) (j : T ⟶ N) (h : T ⟶ Spec (X.presheaf.stalk x)),
        IsPullback j h n (X.fromSpecStalk x) ∧ (∀ t : T, IsIntegrallyClosed (T.presheaf.stalk t)) ∧
        ∃ r : T ⟶ M, IsProper r ∧ Scheme.BirationalOver r (𝟙 _) ∧ (r ≫ q) = h := by
  have : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing k A
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨I,B,h,g,ig,pπ,bπ,sq,dom⟩ := global_blowup_for_local_model x q bq
  obtain ⟨N,integral,n,fin,bn,normal⟩ := finite_normal_refinement k A (blowUpπ I ≫ s)
  let f := n ≫ blowUpπ I
  have proper : IsProper f := inferInstanceAs (IsProper (n ≫ blowUpπ I))
  have bf := birational_comp n (blowUpπ I) bn bπ
  let T : Scheme := pullback f (X.fromSpecStalk x)
  let j := pullback.fst f (X.fromSpecStalk x)
  let u := pullback.snd f (X.fromSpecStalk x)
  have sf : IsPullback j u f (X.fromSpecStalk x) := IsPullback.of_hasPullback ..
  obtain ⟨it,pu,bu,stalk⟩ := localize_proper_birational x bf sf
  have nt (z : T) : IsIntegrallyClosed (T.presheaf.stalk z) := by
    have := normal (j z)
    exact IsIntegrallyClosed.of_equiv (asIso (j.stalkMap z)).commRingCatIsoToRingEquiv
  have comm : ((j ≫ n) ≫ blowUpπ I) = (u ≫ X.fromSpecStalk x) := by rw [Category.assoc]; exact sf.w
  let p := sq.lift (j ≫ n) u comm
  have eq : (p ≫ h) = u := sq.lift_snd ..
  have : IsProper (p ≫ h) := eq ▸ pu
  obtain ⟨r,pr,br,er⟩ := dom p (eq ▸ bu) nt
  exact ⟨N,integral,f,proper,bf,normal,_,it,j,u,sf,nt,r,pr,br,er.trans eq⟩

end Resolution.Lipman
