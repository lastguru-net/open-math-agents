import research.Resolution.MaximalSurfaceCohomology
import research.Resolution.FiniteSupportModuleSheaf
import research.Resolution.FirstDerivedImage

/-! The direct-image obstruction in degree one for an injective
presentation. This is the low-degree exactness argument in Stacks 0AXF. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Opposite
universe u
attribute [local instance] HasExt.standard

variable {A : Type u} [CommRing A]

private theorem surjective_of_equal_cokernel_lengths {U V W : Type*}
    [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    (t : U →ₗ[A] V) (j : V →ₗ[A] W) (inj : Function.Injective j)
    (finite : Module.length A (V ⧸ t.range) ≠ ⊤)
    (eq : Module.length A (V ⧸ t.range) = Module.length A (W ⧸ (j.comp t).range)) :
    Function.Surjective j := by
  have h : (j.comp t).range.comap j = t.range := by
    ext z; exact ⟨fun ⟨v,hv⟩ => ⟨v,inj hv⟩,fun ⟨v,hv⟩ => ⟨v,congrArg j hv⟩⟩
  let q := t.range.mapQ (j.comp t).range j h.ge
  have iq : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot,Submodule.ker_mapQ,h]
    apply le_antisymm _ bot_le
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  intro w
  obtain ⟨z,hz⟩ := surjective_of_finite_length_eq q iq finite eq (Submodule.Quotient.mk w)
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change Submodule.Quotient.mk (j v) = _ at hz
  obtain ⟨a,ha⟩ := (Submodule.Quotient.eq _).mp hz
  exact ⟨v-t a,by rw [map_sub,show j (t a) = j v - w from ha]; abel⟩

variable {X Y : Scheme.{u}}

/-- Degree-zero sections lift across an epimorphism if the kernel
has vanishing first cohomology. -/
private theorem sections_surjective_of_H1_zero {S : ShortComplex (moduleSheaf X A)} (h : S.ShortExact)
    (zero : ∀ z : firstCohomology X A S.X₁, z = 0) : Function.Surjective (S.g.hom.app (op ⊤)) := by
  let J := Opens.grothendieckTopology X
  let T := isTerminalTop (α := X.Opens)
  let e := zeroExtSections.{u,u+1} J T S.X₃
  intro s
  obtain ⟨t,ht⟩ := Ext.covariant_sequence_exact₃ (unitSheaf J A) h (e.symm s) (rfl : 0+1=1) (zero _)
  refine ⟨zeroExtSections J T S.X₂ t,?_⟩
  rw [← zeroExtSections_naturality,ht]
  exact e.apply_symm_apply s

/-- The cokernel sheaf in the first part of a pushed-forward injective
presentation. It measures failure of the direct image to preserve the
surjection from the injective object. -/
abbrev directImageObstruction (f : Y ⟶ X) (M : moduleSheaf Y A) :=
  cokernel ((pushModules f A).map (cokernel.π (Injective.ι M)))

/-- Equal finite first-cohomology lengths on the two spaces and vanishing
second cohomology downstairs force the obstruction's global sections to
vanish. -/
theorem directImageObstruction_sections_zero (f : Y ⟶ X) (M : moduleSheaf Y A)
    (finite : Module.length A (firstCohomology X A ((pushModules f A).obj M)) ≠ ⊤)
    (eq : Module.length A (firstCohomology X A ((pushModules f A).obj M)) =
      Module.length A (firstCohomology Y A M))
    (h2 : ∀ z : Ext.{u+1} (unitSheaf (Opens.grothendieckTopology X) A) ((pushModules f A).obj M) 2, z = 0) :
    Subsingleton ((directImageObstruction f M).obj.obj (op (⊤ : X.Opens))) := by
  let F := pushModules f A
  have : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} A) f.base).isRightAdjoint
  have : F.PreservesInjectiveObjects := pushModules_preserves_injective f
  let i := Injective.ι M
  let q := cokernel.π i
  let S := ShortComplex.mk i q (cokernel.condition i)
  have h : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
  obtain ⟨ex,mono⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp inferInstance S h
  let T := S.map F
  let j := cokernel.desc T.f T.g T.zero
  have : Injective T.X₂ := F.injective_obj_of_injective (X := Injective.under M) inferInstance
  have mj : Mono j := T.exact_iff_mono_cokernel_desc.mp ex
  let D := ShortComplex.mk T.f (cokernel.π T.f) (cokernel.condition T.f)
  have hd : D.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel T.f), mono_f := mono }
  let ev := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} A) ⋙
    (evaluation (X.Opens)ᵒᵖ (ModuleCat.{u} A)).obj (op ⊤)
  let t := ((cokernel.π T.f).hom.app (op ⊤)).hom
  let l := (j.hom.app (op ⊤)).hom
  have inj : Function.Injective l := (ModuleCat.mono_iff_injective (ev.map j)).mp inferInstance
  have comp : l.comp t = (q.hom.app (op ⊤)).hom := by
    ext x
    exact congrArg (fun (v : T.X₂ ⟶ T.X₃) => v.hom.app (op ⊤) x) (cokernel.π_desc T.f T.g T.zero)
  have sur : Function.Surjective l := by
    apply surjective_of_equal_cokernel_lengths t l inj
    · exact (sectionsCokernelH1 hd).length_eq ▸ finite
    · rw [comp]
      exact (sectionsCokernelH1 hd).length_eq.trans (eq.trans (sectionsCokernelH1 h).length_eq.symm)
  let P := unitSheaf (Opens.grothendieckTopology X) A
  have vanish (z : firstCohomology X A (cokernel T.f)) : z = 0 := by
    obtain ⟨w,hw⟩ := Ext.covariant_sequence_exact₃ P hd z (rfl : 1+1=2) (h2 _)
    rw [← hw,Ext.eq_zero_of_injective w,Ext.zero_comp]
  let E := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have he : E.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel j) }
  have allZero (v : (cokernel j).obj.obj (op (⊤ : X.Opens))) : v = 0 := by
    obtain ⟨w,rfl⟩ := sections_surjective_of_H1_zero he vanish v
    obtain ⟨a,ha⟩ := sur w
    rw [← ha]
    exact congrArg (fun (m : cokernel T.f ⟶ cokernel j) => m.hom.app (op ⊤) a) (cokernel.condition j)
  have ij : (cokernel.π T.f ≫ j) = T.g := cokernel.π_desc T.f T.g T.zero
  have ce := cokernelEpiComp (cokernel.π T.f) j
  have iso : cokernel T.g ≅ cokernel j := (cokernelIsoOfEq ij.symm) ≪≫ ce
  let e := ev.mapIso iso
  exact ⟨fun a b => (ConcreteCategory.bijective_of_isIso e.hom).1 ((allZero (e.hom a)).trans (allZero (e.hom b)).symm)⟩

/-- For a finite closed obstruction support, the preceding global
vanishing makes the pushed-forward presentation exact at its right end. -/
theorem directImage_presentation_epi_of_finite_support (f : Y ⟶ X) (M : moduleSheaf Y A)
    (finite : Module.length A (firstCohomology X A ((pushModules f A).obj M)) ≠ ⊤)
    (eq : Module.length A (firstCohomology X A ((pushModules f A).obj M)) =
      Module.length A (firstCohomology Y A M))
    (h2 : ∀ z : Ext.{u+1} (unitSheaf (Opens.grothendieckTopology X) A) ((pushModules f A).obj M) 2, z = 0)
    (T : Set X) (fin : T.Finite) (closed : ∀ x ∈ T, IsClosed ({x} : Set X))
    (away : ∀ x ∉ T, Subsingleton (TopCat.Presheaf.stalk (C := ModuleCat.{u} A) (X := TopCat.of X)
      (directImageObstruction f M).obj x)) : Epi ((pushModules f A).map (cokernel.π (Injective.ι M))) := by
  let D := directImageObstruction f M
  have fl := flasque_of_finite_closed_support D T fin closed away
  have zero := directImageObstruction_sections_zero f M finite eq h2
  apply Preadditive.epi_of_isZero_cokernel
  apply (IsZero.iff_id_eq_zero D).mpr
  ext U s
  apply TopCat.Presheaf.section_ext (X := TopCat.of X) D
  intro x hx
  exact (stalks_subsingleton_of_flasque D fl zero x).elim _ _

/-- The first derived direct image vanishes when its obstruction has finite
closed support, first-cohomology lengths agree, and second cohomology
vanishes downstairs. -/
theorem first_direct_image_zero_of_finite_support (f : Y ⟶ X) (M : moduleSheaf Y A)
    (finite : Module.length A (firstCohomology X A ((pushModules f A).obj M)) ≠ ⊤)
    (eq : Module.length A (firstCohomology X A ((pushModules f A).obj M)) =
      Module.length A (firstCohomology Y A M))
    (h2 : ∀ z : Ext.{u+1} (unitSheaf (Opens.grothendieckTopology X) A) ((pushModules f A).obj M) 2, z = 0)
    (T : Set X) (fin : T.Finite) (closed : ∀ x ∈ T, IsClosed ({x} : Set X))
    (away : ∀ x ∉ T, Subsingleton (TopCat.Presheaf.stalk (C := ModuleCat.{u} A) (X := TopCat.of X)
      (directImageObstruction f M).obj x)) :
    IsZero (((pushModules f A).rightDerived 1).obj M) := by
  have : (pushModules f A).IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} A) f.base).isRightAdjoint
  have := directImage_presentation_epi_of_finite_support f M finite eq h2 T fin closed away
  exact first_rightDerived_zero_of_presentation_epi (pushModules f A) M

end Resolution.Lipman
