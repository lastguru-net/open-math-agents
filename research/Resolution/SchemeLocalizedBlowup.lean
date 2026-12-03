import research.Resolution.PersistentBlowupChart
import research.Resolution.PointBlowupStalk

/-! The stalk map of a scheme point blowup is the localization of the affine chart
for every parameter which generates the exceptional ideal there. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Scheme.IdealSheafData
universe u v w
variable {A : Type u} [CommRing A]

/-- Changing the target by an isomorphism preserves a localized chart presentation. -/
theorem IsLocalizedBlowupChart.comp_equiv {B : Type v} [CommRing B] {D : Type w} [CommRing D]
    {φ : A →+* B} {I : Ideal A} {t : A} (h : IsLocalizedBlowupChart φ I t) (e : B ≃+* D) :
    IsLocalizedBlowupChart (e.toRingHom.comp φ) I t := by
  obtain ⟨p,hp,c,rfl⟩ := h
  exact ⟨p,hp,c.trans e,rfl⟩

private abbrev affineBlowupBaseGerm (I : Ideal A) (x : affineBlowUp I) :=
  ((affineBlowUp.π I).stalkMap x).hom.comp (specGerm (affineBlowUp.π I x))

/-- The denominator chosen by a principal exceptional ideal gives the required chart
presentation at that point of an affine blowup. -/
theorem affine_blowup_stalk_chart (I : Ideal A) (a : I) (x : affineBlowUp I)
    (gen : I.map (affineBlowupBaseGerm I x) = Ideal.span {affineBlowupBaseGerm I x a}) :
    IsLocalizedBlowupChart (affineBlowupBaseGerm I x) I a := by
  have mem : x ∈ (affineBlowUp.chart I a).opensRange := by
    apply (affineBlowUp.mem_chart_iff I a x).mpr
    change ((specIdealSheaf I).comap (affineBlowUp.π I)).stalkIdeal x = _
    rw [Scheme.IdealSheafData.stalkIdeal_comap, specIdealSheaf, stalkIdeal_ofIdealTop,
      Ideal.map_map, Ideal.map_map]
    exact gen
  obtain ⟨q,rfl⟩ := Scheme.Hom.mem_opensRange.mp mem
  obtain ⟨e, he⟩ := exists_ringEquiv_stalk_chart I a q
  refine ⟨q.asIdeal,q.isPrime,e.symm,RingHom.ext fun r => ?_⟩
  apply (ConcreteCategory.bijective_of_isIso ((affineBlowUp.chart I a).stalkMap q)).injective
  exact (he _).trans (stalkMap_chart_stalkMap_π I a q r).symm

private theorem local_spec_recovers_map {R S : CommRingCat.{u}} [IsLocalRing S]
    (f : R ⟶ S) : (Scheme.stalkClosedPointTo (Spec.map f)).hom.comp
      (specGerm (Spec.map f (closedPoint S))) = f.hom := by
  ext a
  exact (ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo_Spec f)
    ((Scheme.ΓSpecIso R).inv a)).trans (by simp)

/-- For a blowup along any ideal sheaf, a generator of its extended ideal in a stalk
gives a localized chart over the original stalk. -/
theorem blowup_stalk_chart_of_generator {X Y : Scheme.{u}} (J : X.IdealSheafData)
    (π : Y ⟶ X) (blow : IsBlowUp J π) (y : Y) (a : J.stalkIdeal (π y))
    (gen : (J.stalkIdeal (π y)).map (π.stalkMap y).hom = Ideal.span {π.stalkMap y a}) :
    IsLocalizedBlowupChart (π.stalkMap y).hom (J.stalkIdeal (π y)) a := by
  let x := π y
  let B := Y.presheaf.stalk y
  let I := J.stalkIdeal x
  let σ := affineBlowUp.π I
  let f := π.stalkMap y
  have := flat_fromSpecStalk x
  have localBlow : IsBlowUp (J.comap (X.fromSpecStalk x)) σ := by
    rw [comap_fromSpecStalk_eq_specIdealSheaf]
    exact affineBlowUp.isBlowUp _
  obtain ⟨φ,H⟩ := blow.exists_isPullback_of_flat (X.fromSpecStalk x) localBlow
  let g := H.lift (Y.fromSpecStalk y) (Spec.map f) (Scheme.SpecMap_stalkMap_fromSpecStalk π (x := y)).symm
  have hg : CategoryStruct.comp g φ = Y.fromSpecStalk y := H.lift_fst _ _ _
  have hs : CategoryStruct.comp g σ = Spec.map f := H.lift_snd _ _ _
  let z := g (closedPoint B)
  have iso : IsIso (Scheme.stalkClosedPointTo g) := by
    have := isIso_stalkMap_of_isPullback_fromSpecStalk H z
    have aux (h : Spec B ⟶ Y) (eq : h = Y.fromSpecStalk y) : IsIso (Scheme.stalkClosedPointTo h) := by
      subst h
      rw [Scheme.stalkClosedPointTo_fromSpecStalk]
      infer_instance
    have both := aux (CategoryStruct.comp g φ) hg
    rw [Scheme.stalkClosedPointTo_comp] at both
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (φ.stalkMap z) _ inferInstance both
  let e := (asIso (Scheme.stalkClosedPointTo g)).commRingCatIsoToRingEquiv
  have base : e.toRingHom.comp (affineBlowupBaseGerm I z) = f.hom := by
    have aux (h : Spec B ⟶ Spec (X.presheaf.stalk x)) (eq : h = Spec.map f) :
        (Scheme.stalkClosedPointTo h).hom.comp (specGerm (h (closedPoint B))) = f.hom := by
      subst h
      exact local_spec_recovers_map _
    have h := aux (CategoryStruct.comp g σ) hs
    rw [Scheme.stalkClosedPointTo_comp] at h
    exact h
  have gen' : I.map (affineBlowupBaseGerm I z) = Ideal.span {affineBlowupBaseGerm I z a} := by
    have h := congrArg (Ideal.map e.symm.toRingHom) gen
    change (I.map f.hom).map e.symm.toRingHom = (Ideal.span {f.hom a.val}).map e.symm.toRingHom at h
    rw [← base, ← Ideal.map_map, Ideal.map_span, Set.image_singleton] at h
    simpa using h
  rw [← base]
  exact (affine_blowup_stalk_chart I a z gen').comp_equiv e

/-- The stalk map with its target point identified by the given equality. -/
abbrev pointedStalkMap {X Y : Scheme.{u}} (π : Y ⟶ X) {x : X} {y : Y} (h : π y = x) :
    X.presheaf.stalk x →+* Y.presheaf.stalk y :=
  h ▸ (π.stalkMap y).hom

instance {X Y : Scheme.{u}} (π : Y ⟶ X) {x : X} {y : Y} (h : π y = x) :
    IsLocalHom (pointedStalkMap π h) := by
  subst x
  exact π.toLRSHom.prop y

/-- At a point over the closed center, the geometric condition that the extended maximal
ideal is generated by a gives the local point-blowup chart for a. -/
theorem point_blowup_stalk_chart {X Y : Scheme.{u}} (π : Y ⟶ X) {x : X} {y : Y}
    (h : π y = x) (closed : IsClosed {x})
    (blow : IsBlowUp (vanishingIdeal (⟨{x},closed⟩ : Closeds X)) π)
    (a : maximalIdeal (X.presheaf.stalk x))
    (gen : (maximalIdeal (X.presheaf.stalk x)).map (pointedStalkMap π h) =
      Ideal.span {pointedStalkMap π h a}) :
    IsLocalizedBlowupChart (pointedStalkMap π h) (maximalIdeal (X.presheaf.stalk x)) a := by
  subst x
  let J := vanishingIdeal (⟨{π y},closed⟩ : Closeds X)
  have he : J.stalkIdeal (π y) = maximalIdeal (X.presheaf.stalk (π y)) := point_ideal_stalk _ closed
  have hs : pointedStalkMap π (rfl : π y = π y) = (π.stalkMap y).hom := rfl
  rw [hs] at gen ⊢
  let b : J.stalkIdeal (π y) := ⟨a.val, he.symm ▸ a.property⟩
  have key := blowup_stalk_chart_of_generator J π blow y b (by simpa only [he] using gen)
  change IsLocalizedBlowupChart _ (J.stalkIdeal (π y)) a.val at key
  rwa [he] at key

end Resolution.Lipman
