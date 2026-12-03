import research.Resolution.LipmanFiniteTransfer
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.RingTheory.LocalRing.Length

/-! Cohomology bounds for upper surface models dominated by finite diagrams. -/

section
/- Forgetting or restricting the scalar ring preserves exact sequences
of sheaves of modules. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u

variable {A B : Type u} [CommRing A] [CommRing B] {X : Scheme.{u}}

private theorem sheafCompose_left_exact {C D : Type*} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) [PreservesLimitsOfSize.{u,u} F] [HasLimitsOfSize.{u,u} C] [HasLimitsOfSize.{u,u} D]
    (J : GrothendieckTopology X.Opens) : PreservesFiniteLimits (sheafCompose J F) := by
  let G := sheafToPresheaf J D
  have : PreservesFiniteLimits (sheafCompose J F ⋙ G) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf J C ⋙ (Functor.whiskeringRight X.Opensᵒᵖ C D).obj F))
  exact preservesFiniteLimits_of_reflects_of_preserves (sheafCompose J F) G

abbrev underlyingAbSheaf (X : Scheme.{u}) (A : Type u) [CommRing A] :
    moduleSheaf X A ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat.{u} A) AddCommGrpCat)

abbrev scalarRestriction (X : Scheme.{u}) (v : A →+* B) : moduleSheaf X B ⥤ moduleSheaf X A :=
  sheafCompose (Opens.grothendieckTopology X) (ModuleCat.restrictScalars v)

private instance underlyingAbSheaf_additive : (underlyingAbSheaf X A).Additive where map_add := rfl
private instance scalarRestriction_additive (v : A →+* B) : (scalarRestriction X v).Additive where map_add := rfl

theorem underlyingAbSheaf_exact {S : ShortComplex (moduleSheaf X A)} (h : S.ShortExact) :
    (S.map (underlyingAbSheaf X A)).ShortExact := by
  let F := underlyingAbSheaf X A
  have H : PreservesFiniteLimits F := sheafCompose_left_exact (forget₂ (ModuleCat.{u} A) AddCommGrpCat) _
  obtain ⟨eq,mono⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp H S h
  refine ShortComplex.ShortExact.mk' eq mono ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of X)
    (C := AddCommGrpCat.{u}) (F.map S.g)).mp ?_)
  apply (TopCat.Presheaf.isLocallySurjective_iff (X := TopCat.of X) (C := AddCommGrpCat.{u}) _).mpr
  exact (TopCat.Presheaf.isLocallySurjective_iff (X := TopCat.of X) (C := ModuleCat.{u} A) _).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of X) (C := ModuleCat.{u} A) S.g).mpr h.epi_g)

theorem scalarRestriction_exact (v : A →+* B) {S : ShortComplex (moduleSheaf X B)} (h : S.ShortExact) :
    (S.map (scalarRestriction X v)).ShortExact := by
  let F := scalarRestriction X v
  have H : PreservesFiniteLimits F := sheafCompose_left_exact (ModuleCat.restrictScalars v) _
  obtain ⟨eq,mono⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp H S h
  refine ShortComplex.ShortExact.mk' eq mono ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of X)
    (C := ModuleCat.{u} A) (F.map S.g)).mp ?_)
  apply (TopCat.Presheaf.isLocallySurjective_iff (X := TopCat.of X) (C := ModuleCat.{u} A) _).mpr
  exact (TopCat.Presheaf.isLocallySurjective_iff (X := TopCat.of X) (C := ModuleCat.{u} B) _).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of X) (C := ModuleCat.{u} B) S.g).mpr h.epi_g)

theorem sections_surjective_of_flasque {S : ShortComplex (moduleSheaf X A)} (h : S.ShortExact)
    (fl : TopCat.Sheaf.IsFlasque S.X₁) (U : X.Opens) : Function.Surjective (S.g.hom.app (op U)) := by
  let F := underlyingAbSheaf X A
  have fl' : TopCat.Sheaf.IsFlasque ((S.map F).X₁) := ⟨fun _ => (AddCommGrpCat.epi_iff_surjective _).mpr
    ((ModuleCat.epi_iff_surjective _).mp (fl.epi _))⟩
  exact (AddCommGrpCat.epi_iff_surjective _).mp
    (TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := U) (underlyingAbSheaf_exact h))

end Resolution.Lipman
end
end

section
/- Every sheaf of modules embeds in the flasque sheaf of arbitrary
pointwise germs. Sections in this sheaf have no compatibility condition. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

def pointModulesPresheaf (E : X → ModuleCat.{u} A) : (TopCat.of X).Presheaf (ModuleCat.{u} A) where
  obj U := ModuleCat.of A ((x : U.unop) → E x.val)
  map {U V} h := ModuleCat.ofHom
    { toFun := fun s x => s (h.unop x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def pointModules (E : X → ModuleCat.{u} A) : moduleSheaf X A where
  obj := pointModulesPresheaf E
  property := (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{u} A)) _).mpr
    (TopCat.Presheaf.toTypes_isSheaf (TopCat.of X) (fun x => (E x : Type u)))

theorem flasque_pointModules (E : X → ModuleCat.{u} A) : TopCat.Sheaf.IsFlasque (pointModules E) := by
  classical
  constructor
  intro U V i
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro s
  refine ⟨fun (x : U.unop) => if h : x.val ∈ V.unop then s ⟨x.val,h⟩ else 0,?_⟩
  funext x
  change (if h : x.val ∈ V.unop then s ⟨x.val,h⟩ else 0) = s x
  simp [x.property]

def allGerms (M : moduleSheaf X A) : M ⟶ pointModules (fun x : X => TopCat.Presheaf.stalk (X := TopCat.of X) M.obj x) where
  hom :=
    { app U := ModuleCat.ofHom
        { toFun := fun s x => TopCat.Presheaf.germ (X := TopCat.of X) M.obj _ x.val x.property s
          map_add' := fun _ _ => funext (fun x => map_add (TopCat.Presheaf.germ (X := TopCat.of X) M.obj _ x.val x.property).hom _ _)
          map_smul' := fun _ _ => funext (fun x => (TopCat.Presheaf.germ (X := TopCat.of X) M.obj _ x.val x.property).hom.map_smul _ _) }
      naturality {U V} j := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro t
        funext x
        exact TopCat.Presheaf.germ_res_apply (X := TopCat.of X) M.obj j.unop x.val x.property t }

theorem mono_allGerms (M : moduleSheaf X A) : Mono (allGerms M) := by
  have (U : X.Opensᵒᵖ) : Mono ((allGerms M).hom.app U) := (ModuleCat.mono_iff_injective _).mpr
    (fun s t h => TopCat.Presheaf.section_ext (X := TopCat.of X) M U.unop s t (fun x hx => congrFun h ⟨x,hx⟩))
  have : Mono (allGerms M).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf _ _).mono_of_mono_map (show Mono (allGerms M).hom from inferInstance)

end Resolution.Lipman
end
end

section
/- Flasque module sheaves are acyclic in degree one, so a flasque
presentation computes H¹ with any constant coefficient ring. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Opposite
universe u

attribute [local instance] HasExt.standard

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

theorem flasque_H1_zero (M : moduleSheaf X A) (fl : TopCat.Sheaf.IsFlasque M) (x : firstCohomology X A M) : x = 0 := by
  let i := Injective.ι M
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have h : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
  let E := sectionsCokernelH1 h
  obtain ⟨y,rfl⟩ := E.surjective x
  obtain ⟨s,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have sur := sections_surjective_of_flasque h fl (⊤ : X.Opens)
  obtain ⟨t,ht⟩ := sur s
  exact (congrArg E ((Submodule.Quotient.mk_eq_zero _).mpr ⟨t,ht⟩)).trans (map_zero E)

/-- When the middle sheaf has vanishing H¹, the cokernel of its map on
global sections computes H¹ of the first sheaf. -/
def cokernel_H1_of_H1_zero {M I Q : moduleSheaf X A} {i : M ⟶ I} {q : I ⟶ Q} {z : (i ≫ q) = 0}
    (h : (ShortComplex.mk i q z).ShortExact) (van : ∀ z : firstCohomology X A I, z = 0) :
    (Q.obj.obj (op (⊤ : X.Opens)) ⧸ LinearMap.range (q.hom.app (op ⊤)).hom) ≃ₗ[A] firstCohomology X A M := by
  let J := Opens.grothendieckTopology X
  let P := unitSheaf J A
  let EQ := zeroExtSections.{u,u+1} J (isTerminalTop (α := X.Opens)) Q
  let v := (Ext.mk₀ q).postcompOfLinear A P (add_zero 0)
  let δ := h.extClass.postcompOfLinear A P (rfl : 0+1=1)
  have he : Function.Exact v δ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₃' _ h 0 1 rfl)
  have sur : Function.Surjective δ := fun y => Ext.covariant_sequence_exact₁ _ h y (van _) rfl
  have ran : Submodule.map EQ.toLinearMap v.range = LinearMap.range (q.hom.app (op ⊤)).hom := by
    ext x
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨_,(zeroExtSections_naturality J isTerminalTop q t).symm⟩
    · rintro ⟨s,rfl⟩
      obtain ⟨t,rfl⟩ := (zeroExtSections.{u,u+1} J isTerminalTop I).surjective s
      exact ⟨v t,⟨t,rfl⟩,zeroExtSections_naturality J isTerminalTop q t⟩
  exact ((Submodule.Quotient.equiv _ _ EQ ran).symm.trans
    (Submodule.quotEquivOfEq _ _ he.linearMap_ker_eq.symm)).trans (δ.quotKerEquivOfSurjective sur)

def flasque_cokernel_H1 {M I Q : moduleSheaf X A} {i : M ⟶ I} {q : I ⟶ Q} {z : (i ≫ q) = 0}
    (h : (ShortComplex.mk i q z).ShortExact) (fl : TopCat.Sheaf.IsFlasque I) :
    (Q.obj.obj (op (⊤ : X.Opens)) ⧸ LinearMap.range (q.hom.app (op ⊤)).hom) ≃ₗ[A] firstCohomology X A M :=
  cokernel_H1_of_H1_zero h (flasque_H1_zero I fl)

end Resolution.Lipman
end
end

section
/- The length of first sheaf cohomology under a local change of coefficient
rings, computed with a common flasque presentation. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Opposite IsLocalRing
universe u

attribute [local instance] HasExt.standard

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {X : Scheme.{u}}

theorem H1_restrict_scalars_length [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
    (M : moduleSheaf X B) :
    Module.length A (firstCohomology X A ((scalarRestriction X (algebraMap A B)).obj M)) =
      Module.length B (firstCohomology X B M) * Module.length (ResidueField A) (ResidueField B) := by
  let F := scalarRestriction X (algebraMap A B)
  let i := allGerms M
  have : Mono i := mono_allGerms M
  let q := cokernel.π i
  let S := ShortComplex.mk i q (cokernel.condition i)
  have h : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
  have fl : TopCat.Sheaf.IsFlasque S.X₂ := flasque_pointModules _
  have flA : TopCat.Sheaf.IsFlasque (F.obj S.X₂) := ⟨fun j => (ModuleCat.epi_iff_surjective _).mpr
    ((ModuleCat.epi_iff_surjective (S.X₂.obj.map j)).mp (fl.epi j))⟩
  let eB := flasque_cokernel_H1 h fl
  let eA := flasque_cokernel_H1 (scalarRestriction_exact (algebraMap A B) h) flA
  let D := S.X₃.obj.obj (op (⊤ : X.Opens))
  let p := (S.g.hom.app (op ⊤)).hom.range
  letI : Module A D := Module.compHom D (algebraMap A B)
  have : IsScalarTower A B D := IsScalarTower.of_compHom A B D
  have eq : (((S.map F).g.hom.app (op ⊤)).hom).range = p.restrictScalars A := by ext x; rfl
  calc
    _ = _ := eA.length_eq.symm
    _ = Module.length A (D ⧸ p.restrictScalars A) := (Submodule.quotEquivOfEq _ _ eq).length_eq
    _ = Module.length A (D ⧸ p) := (Submodule.Quotient.restrictScalarsEquiv A p).length_eq
    _ = _ := (length_restrictScalars A B (D ⧸ p)).trans (congrArg (· * _) eB.length_eq)

theorem restrict_structureModule (b : B →+* Γ(X,⊤)) :
    (scalarRestriction X (algebraMap A B)).obj (structureModule X b) =
      structureModule X (b.comp (algebraMap A B)) := rfl

theorem H1_structure_length_le_restricted [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
    (b : B →+* Γ(X,⊤)) :
    Module.length B (firstCohomology X B (structureModule X b)) ≤
      Module.length A (firstCohomology X A (structureModule X (b.comp (algebraMap A B)))) := by
  rw [← restrict_structureModule, H1_restrict_scalars_length]
  have h : 1 ≤ Module.length (ResidueField A) (ResidueField B) := by
    exact Order.one_le_iff_ne_zero.mpr Module.length_pos.ne'
  simpa only [mul_one] using mul_le_mul_right h (Module.length B (firstCohomology X B (structureModule X b)))

end Resolution.Lipman
end
end

section
/- The transfer bound also applies to every model dominated by an integral
normal model finite over a normal modification of the base. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian IsLocalRing
universe u

attribute [local instance] HasExt.standard

theorem uniform_H1_dominated_diagrams (k A B K L : Type u) [Field k]
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [IsLocalRing A] [IsLocalRing B]
    [IsIntegrallyClosed B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Finite A B]
    [Algebra k B] [Algebra.EssFiniteType k B] (dim : (maximalIdeal B).height = 2)
    [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A L] [Algebra K L]
    [IsFractionRing A K] [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ C : ℕ, ∀ {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
      (p : X ⟶ Spec (.of A)) (q : Y ⟶ Spec (.of B)) [IsProper p] [IsProper q]
      (h : Z ⟶ Y) [IsProper h] (g : Z ⟶ X) [IsFinite g] [IsDominant g],
      (g ≫ p) = ((h ≫ q) ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) →
      Scheme.BirationalOver p (𝟙 _) → Scheme.BirationalOver (h ≫ q) (𝟙 _) → Scheme.BirationalOver h (𝟙 _) →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
      (∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) →
      Module.length A (firstCohomology Y A (structureModule Y ((baseToGlobal q).comp (algebraMap A B)))) ≤
        C + Module.finrank K L • Module.length A (firstCohomology X A (structureModule X (baseToGlobal p))) := by
  obtain ⟨C,H⟩ := uniform_H1_finite_diagrams k A B K L dim
  refine ⟨C,fun {X Y Z} _ _ _ p q _ _ h _ g _ _ sq bp bz bh nx ny nz => ?_⟩
  have cmp := H1_length_le_of_modification h bh ny ((baseToGlobal q).comp (algebraMap A B))
  have eq : h.appTop.hom.comp ((baseToGlobal q).comp (algebraMap A B)) =
      (baseToGlobal (h ≫ q)).comp (algebraMap A B) := by
    unfold baseToGlobal
    rw [Scheme.Hom.comp_appTop]
    rfl
  rw [eq] at cmp
  exact cmp.trans (H p (h ≫ q) g sq bp bz nx nz)

end Resolution.Lipman
end
end

section
/- The transfer bound also applies to every model dominated by an integral
normal model finite over a normal modification of the base. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian IsLocalRing
universe u

attribute [local instance] HasExt.standard

theorem uniform_H1_dominated_models (k A B K L : Type u) [Field k]
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [IsLocalRing A] [IsLocalRing B]
    [IsIntegrallyClosed B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Finite A B]
    [Algebra k B] [Algebra.EssFiniteType k B] (dim : (maximalIdeal B).height = 2)
    [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A L] [Algebra K L]
    [IsFractionRing A K] [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ C : ℕ, ∀ {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
      (p : X ⟶ Spec (.of A)) (q : Y ⟶ Spec (.of B)) [IsProper p] [IsProper q]
      (h : Z ⟶ Y) [IsProper h] (g : Z ⟶ X) [IsFinite g] [IsDominant g],
      (g ≫ p) = ((h ≫ q) ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) →
      Scheme.BirationalOver p (𝟙 _) → Scheme.BirationalOver (h ≫ q) (𝟙 _) → Scheme.BirationalOver h (𝟙 _) →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
      (∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) →
      Module.length B (firstCohomology Y B (structureModule Y (baseToGlobal q))) ≤
        C + Module.finrank K L • Module.length A (firstCohomology X A (structureModule X (baseToGlobal p))) := by
  obtain ⟨C,H⟩ := uniform_H1_dominated_diagrams k A B K L dim
  refine ⟨C,fun {X Y Z} _ _ _ p q _ _ h _ g _ _ sq bp bz bh nx ny nz => ?_⟩
  exact (H1_structure_length_le_restricted (A := A) (baseToGlobal q)).trans
    (H p q h g sq bp bz bh nx ny nz)

/-- A common finite bound on first cohomology over all normal modifications. -/
def HasBoundedModelH1 (D : Type u) [CommRing D] : Prop :=
  ∃ N : ℕ, ∀ {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of D)) [IsProper q],
    Scheme.BirationalOver q (𝟙 _) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
    Module.length D (firstCohomology Y D (structureModule Y (baseToGlobal q))) ≤ N

/-- Each upper modification is dominated by a normal modification finite over
some lower one. This geometric condition is the remaining input for 0AXL. -/
def HasCofinalFiniteModels (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∀ {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of B)) [IsProper q],
    Scheme.BirationalOver q (𝟙 _) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
    ∃ (X Z : Scheme.{u}) (_ : IsIntegral X) (_ : IsIntegral Z)
      (p : X ⟶ Spec (.of A)) (h : Z ⟶ Y) (g : Z ⟶ X),
      IsProper p ∧ IsProper h ∧ IsFinite g ∧ IsDominant g ∧
      (g ≫ p) = ((h ≫ q) ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) ∧
      Scheme.BirationalOver p (𝟙 _) ∧ Scheme.BirationalOver (h ≫ q) (𝟙 _) ∧ Scheme.BirationalOver h (𝟙 _) ∧
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) ∧ (∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))

theorem bounded_model_H1_of_cofinal (k A B K L : Type u) [Field k]
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [IsLocalRing A] [IsLocalRing B]
    [IsIntegrallyClosed B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Finite A B]
    [Algebra k B] [Algebra.EssFiniteType k B] (dim : (maximalIdeal B).height = 2)
    [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A L] [Algebra K L]
    [IsFractionRing A K] [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (cofinal : HasCofinalFiniteModels A B) (bounded : HasBoundedModelH1 A) : HasBoundedModelH1 B := by
  obtain ⟨N,HN⟩ := bounded
  obtain ⟨C,HC⟩ := uniform_H1_dominated_models k A B K L dim
  refine ⟨C + Module.finrank K L * N, fun {Y} _ q _ bq ny => ?_⟩
  obtain ⟨X,Z,ix,iz,p,h,g,pp,ph,fg,dg,sq,bp,bz,bh,nx,nz⟩ := cofinal q bq ny
  have cmp := HC p q h g sq bp bz bh nx ny nz
  apply cmp.trans
  simpa only [Nat.cast_add, Nat.cast_mul, nsmul_eq_mul] using
    add_le_add_right (nsmul_le_nsmul_right (HN p bp nx) (Module.finrank K L)) (C : ℕ∞)

end Resolution.Lipman
end
end
