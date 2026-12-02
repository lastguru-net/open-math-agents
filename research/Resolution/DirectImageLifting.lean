import research.Resolution.FirstDerivedImage
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Abelian.Refinements

/-! Vanishing of the first right derived functor makes a left exact additive
functor preserve epimorphisms with that kernel. -/

noncomputable section
namespace Resolution.Lipman
open CategoryTheory CategoryTheory.Limits
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]

set_option backward.isDefEq.respectTransparency false in
theorem presentation_epi_of_first_rightDerived_zero (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (Z : C) (van : IsZero ((F.rightDerived 1).obj Z)) : Epi (F.map (cokernel.π (Injective.ι Z))) := by
  let i := Injective.ι Z
  let q := cokernel.π i
  let u := Injective.ι (cokernel i)
  let v := cokernel.π (q ≫ u)
  let m := Injective.ι (cokernel (q ≫ u))
  have h := IsZero.of_iso van ((InjectiveResolution.of Z).isoRightDerivedObj F 1).symm
  erw [← HomologicalComplex.exactAt_iff_isZero_homology] at h
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),InjectiveResolution.of_def] at h
  have eq : ((q ≫ u) ≫ v ≫ m) = 0 := by rw [← Category.assoc,cokernel.condition,zero_comp]
  let L := ShortComplex.mk (F.map (q ≫ u)) (F.map (v ≫ m)) (by rw [← F.map_comp,eq,F.map_zero])
  have exactL : L.Exact := by
    simpa only [HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',InjectiveResolution.ofCocomplex,
      Functor.mapHomologicalComplex_obj_X,Functor.mapHomologicalComplex_obj_d,
      CochainComplex.mk',CochainComplex.mk_X_0,CochainComplex.mk_X_1,CochainComplex.mk_X_2,
      CochainComplex.mk_d_1_0,CochainComplex.mk_d_2_0] using h
  have uv : (u ≫ v) = 0 := by rw [← cancel_epi q,← Category.assoc]; simp [v]
  have zero : (F.map u ≫ L.g) = 0 := by
    change (F.map u ≫ F.map (v ≫ m)) = 0
    rw [← F.map_comp,← Category.assoc,uv,zero_comp,F.map_zero]
  obtain ⟨E,π,eπ,w,hw⟩ := exactL.exact_up_to_refinements (F.map u) zero
  have fac : (w ≫ F.map q) = π := by
    rw [← cancel_mono (F.map u),Category.assoc,← F.map_comp]
    exact hw.symm
  exact epi_of_epi_fac fac

omit [EnoughInjectives C] in
/-- The square of cokernels induced by any map of monomorphisms with the same
source is cartesian. -/
theorem cokernel_square_of_same_kernel {Z M I : C} (f : Z ⟶ M) [Mono f]
    (i : Z ⟶ I) [Mono i] (v : M ⟶ I) (w : (f ≫ v) = i) :
    IsPullback v (cokernel.π f) (cokernel.π i) (cokernel.map f i (𝟙 _) v (by simpa using w)) := by
  let a := cokernel.π f
  let b := cokernel.π i
  let c := cokernel.map f i (𝟙 _) v (by simpa using w)
  have eq : (a ≫ c) = (v ≫ b) := cokernel.π_desc ..
  let t := pullback.lift v a eq.symm
  have tf : (t ≫ pullback.fst b c) = v := pullback.lift_fst ..
  have ts : (t ≫ pullback.snd b c) = a := pullback.lift_snd ..
  let L := ShortComplex.mk f a (cokernel.condition f)
  let K := ShortComplex.mk i b (cokernel.condition i)
  have eL : L.Exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)
  have eK : K.Exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i)
  have : Mono t := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro A d hd
    have zd : (d ≫ a) = 0 := by
      simpa only [Category.assoc,ts,zero_comp] using hd =≫ pullback.snd b c
    have zd' : (d ≫ v) = 0 := by
      simpa only [Category.assoc,tf,zero_comp] using hd =≫ pullback.fst b c
    let k := eL.lift d zd
    have kd : (k ≫ f) = d := eL.lift_f ..
    have kz : k = 0 := by rw [← cancel_mono i,← w,← Category.assoc,kd,zd',zero_comp]
    rw [← kd,kz,zero_comp]
  have : Epi t := by
    rw [epi_iff_surjective_up_to_refinements]
    intro A y
    obtain ⟨E,π,eπ,d,ed⟩ := surjective_up_to_refinements_of_epi a (y ≫ pullback.snd b c)
    let diff := π ≫ y ≫ pullback.fst b c - d ≫ v
    have zd : (diff ≫ b) = 0 := by
      dsimp [diff]
      rw [Preadditive.sub_comp,Category.assoc,Category.assoc,pullback.condition,Category.assoc,← eq,
        ← Category.assoc d,← ed,Category.assoc,Category.assoc,sub_self]
    let z := eK.lift diff zd
    have zf : (z ≫ i) = diff := eK.lift_f ..
    refine ⟨E,π,eπ,d + z ≫ f,?_⟩
    apply pullback.hom_ext
    · simp only [Category.assoc,tf,Preadditive.add_comp,w,zf]
      dsimp [diff]
      abel
    · simp only [Category.assoc,ts,Preadditive.add_comp,show (f ≫ a) = 0 from cokernel.condition _,comp_zero,add_zero]
      exact ed
  have : IsIso t := isIso_of_mono_of_epi t
  exact IsPullback.of_iso_pullback ⟨eq.symm⟩ (asIso t) tf ts

/-- Vanishing in degree one implies the functor sends the cokernel of any embedding
of the given object to an epimorphism. -/
theorem map_cokernel_epi_of_first_rightDerived_zero (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {Z M : C} (f : Z ⟶ M) [Mono f] (van : IsZero ((F.rightDerived 1).obj Z)) :
    Epi (F.map (cokernel.π f)) := by
  let i := Injective.ι Z
  let v := Injective.factorThru i f
  have sq := cokernel_square_of_same_kernel f i v (Injective.comp_factorThru i f)
  have ep := presentation_epi_of_first_rightDerived_zero F Z van
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := MorphismProperty.epimorphisms D) (sq.map F) ep

end Resolution.Lipman
