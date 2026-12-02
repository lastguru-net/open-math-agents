import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! Computing vanishing of the first right derived functor from a single
pushed-forward injective presentation. -/
noncomputable section
namespace Resolution.Lipman
open CategoryTheory CategoryTheory.Limits

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]

private theorem comp_injective_d {U V : C} (a : U ⟶ V) : a ≫ Injective.d a = 0 := by
  change (a ≫ cokernel.π a ≫ Injective.ι (cokernel a)) =
    (0 : U ⟶ Injective.under (cokernel a))
  rw [cokernel.condition_assoc, zero_comp]

private theorem exact_at_first_injective (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (Z : C) [ep : Epi (F.map (cokernel.π (Injective.ι Z)))] :
    (ShortComplex.mk (F.map (Injective.d (Injective.ι Z))) (F.map (Injective.d (Injective.d (Injective.ι Z))))
      (by rw [← F.map_comp,comp_injective_d,F.map_zero])).Exact := by
  let i := Injective.ι Z
  let q := cokernel.π i
  let u := Injective.ι (cokernel i)
  let v := cokernel.π (q ≫ u)
  let m := Injective.ι (cokernel (q ≫ u))
  have uv : (u ≫ v) = 0 := by rw [← cancel_epi q,← Category.assoc]; simp [v]
  let S := ShortComplex.mk u v uv
  let T := ShortComplex.mk (q ≫ u) v (cokernel.condition _)
  have eT : T.Exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  let a : T ⟶ S := { τ₁ := q, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
  have hS : S.ShortExact := { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mp eT }
  have e := ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp inferInstance S hS).1
  let du := F.map (q ≫ u)
  let dv := F.map (v ≫ m)
  have zv : (du ≫ F.map v) = 0 := by rw [← F.map_comp,cokernel.condition,F.map_zero]
  let K := ShortComplex.mk du (F.map v) zv
  let b : K ⟶ S.map F := {
    τ₁ := F.map q, τ₂ := 𝟙 _, τ₃ := 𝟙 _
    comm₁₂ := by change (F.map q ≫ F.map u) = F.map (q ≫ u) ≫ 𝟙 _; rw [Category.comp_id,F.map_comp]
    comm₂₃ := by change (𝟙 _ ≫ F.map v) = F.map v ≫ 𝟙 _; simp }
  have : Epi b.τ₁ := ep
  have : IsIso b.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono b.τ₃ := inferInstanceAs (Mono (𝟙 _))
  have eK : K.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).mpr e
  have z : (du ≫ dv) = 0 := by change (du ≫ F.map (v ≫ m)) = 0; rw [F.map_comp,← Category.assoc,zv,zero_comp]
  let L := ShortComplex.mk du dv z
  let c : K ⟶ L := {
    τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := F.map m
    comm₁₂ := by change (𝟙 _ ≫ du) = du ≫ 𝟙 _; simp
    comm₂₃ := by change (𝟙 _ ≫ F.map (v ≫ m)) = F.map v ≫ F.map m; rw [Category.id_comp,F.map_comp] }
  have : Epi c.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso c.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono c.τ₃ := inferInstanceAs (Mono (F.map (Injective.ι _)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono c).mp eK

set_option backward.isDefEq.respectTransparency false in
/-- If a left exact additive functor preserves the epimorphism of an
injective presentation of `Z`, its first right derived functor vanishes
on `Z`. -/
theorem first_rightDerived_zero_of_presentation_epi (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (Z : C) [Epi (F.map (cokernel.π (Injective.ι Z)))] : IsZero ((F.rightDerived 1).obj Z) := by
  refine IsZero.of_iso ?_ ((InjectiveResolution.of Z).isoRightDerivedObj F 1)
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),InjectiveResolution.of_def]
  simpa only [HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',InjectiveResolution.ofCocomplex,
    Functor.mapHomologicalComplex_obj_X,Functor.mapHomologicalComplex_obj_d,
    CochainComplex.mk',CochainComplex.mk_X_0,CochainComplex.mk_X_1,CochainComplex.mk_X_2,CochainComplex.mk_d_1_0,CochainComplex.mk_d_2_0] using exact_at_first_injective F Z

end Resolution.Lipman
