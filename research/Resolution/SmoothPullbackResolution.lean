import research.Resolution.LipmanSurfaceBound
import research.Resolution.Cases.RegularModel
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! A resolution pulls back along a smooth morphism from an integral scheme.
In relative dimension zero this includes étale neighborhoods. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

/-- Smooth base change of a resolution over a perfect field gives a resolution
of every integral smooth scheme over the target. -/
theorem hasResolution_of_smooth_pullback (k : Type u) [Field k] [PerfectField k] {T X : Scheme.{u}}
    (t : T ⟶ X) [Smooth t] [IsIntegral T] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (res : Scheme.HasResolution s) : Scheme.HasResolution (t ≫ s) := by
  obtain ⟨Y,p,_,_,hp,bir⟩ := res
  let B := pullback p t
  let j : B ⟶ Y := pullback.fst p t
  let v : B ⟶ T := pullback.snd p t
  have sq : IsPullback j v p t := IsPullback.of_hasPullback p t
  have : IsProper v := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have : Smooth j := MorphismProperty.of_isPullback (P := @Smooth) sq.flip inferInstance
  have sm : Smooth (v ≫ t ≫ s) := by
    rw [← Category.assoc, ← sq.w, Category.assoc]
    infer_instance
  have : IsRegular B := (Scheme.smooth_iff_isRegular _).mp sm
  obtain ⟨U,du,iu⟩ := Lipman.exists_dense_isIso_restriction p bir
  let V := t ⁻¹ᵁ U
  have : Nonempty X := Nonempty.map t (inferInstance : Nonempty T)
  have dv : Dense (V : Set T) := du.preimage t.isOpenMap
  have eq : j ⁻¹ᵁ (p ⁻¹ᵁ U) = v ⁻¹ᵁ V := congrArg (fun a => a ⁻¹ᵁ U) sq.w
  have nonempty : (p ⁻¹ᵁ U : Set Y).Nonempty :=
    ⟨_,(inv (p ∣_ U) (⟨du.nonempty.choose,du.nonempty.choose_spec⟩ : U)).property⟩
  have dense : Dense (v ⁻¹' (V : Set T)) := by
    change Dense ((v ⁻¹ᵁ V : B.Opens) : Set B)
    rw [← eq]
    exact ((p ⁻¹ᵁ U).isOpen.dense nonempty).preimage j.isOpenMap
  have rsq := Scheme.Hom.isPullback_resLE sq (UT := V) (US := U) le_rfl
    (UX := p ⁻¹ᵁ U) le_rfl (UY := v ⁻¹ᵁ V) (by rw [eq, inf_idem])
  simp only [Scheme.Hom.resLE_eq_morphismRestrict] at rsq
  have : IsIso (v ∣_ V) := MorphismProperty.of_isPullback
    (P := MorphismProperty.isomorphisms Scheme) rsq iu
  exact ⟨B,v,of_regular_model k (t ≫ s) v V dv dense⟩

end Resolution
