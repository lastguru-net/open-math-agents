import research.Resolution.LipmanModelComparison

/-! Flasque sheaves of modules over a fixed coefficient ring have no
positive-degree cohomology. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Opposite
universe u
attribute [local instance] HasExt.standard
variable {A : Type u} [CommRing A] {X : Scheme.{u}}

/-- An injective sheaf is a retract of its sheaf of all families of germs. -/
theorem flasque_of_injective (I : moduleSheaf X A) [Injective I] : TopCat.Sheaf.IsFlasque I := by
  let i := allGerms I
  have : Mono i := mono_allGerms I
  let r := Injective.factorThru (𝟙 I) i
  have ir : (i ≫ r) = 𝟙 I := Injective.comp_factorThru _ _
  let G := pointModules (fun x : X => TopCat.Presheaf.stalk (X := TopCat.of X) I.obj x)
  have fl : TopCat.Sheaf.IsFlasque G := flasque_pointModules _
  constructor
  intro U V j
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro s
  obtain ⟨t,ht⟩ := (ModuleCat.epi_iff_surjective _).mp (fl.epi j) (i.hom.app V s)
  refine ⟨r.hom.app U t,?_⟩
  exact (ConcreteCategory.congr_hom (r.hom.naturality j) t).symm.trans
    ((congrArg (r.hom.app V) ht).trans (congrArg (fun (f : I ⟶ I) => f.hom.app V s) ir))

/-- A quotient of a flasque sheaf by a flasque subsheaf is flasque. -/
theorem flasque_of_exact {S : ShortComplex (moduleSheaf X A)} (h : S.ShortExact)
    (fl₁ : TopCat.Sheaf.IsFlasque S.X₁) (fl₂ : TopCat.Sheaf.IsFlasque S.X₂) : TopCat.Sheaf.IsFlasque S.X₃ := by
  constructor
  intro U V j
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro s
  obtain ⟨t,rfl⟩ := sections_surjective_of_flasque h fl₁ V.unop s
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective _).mp (fl₂.epi j) t
  exact ⟨S.g.hom.app U a, (ConcreteCategory.congr_hom (S.g.hom.naturality j) a).symm.trans
    (congrArg (S.g.hom.app V) ha)⟩

/-- Flasque module sheaves are acyclic in every positive degree. -/
theorem flasque_cohomology_zero (n : ℕ) (M : moduleSheaf X A) (fl : TopCat.Sheaf.IsFlasque M)
    (z : Ext.{u+1} (unitSheaf (Opens.grothendieckTopology X) A) M (n+1)) : z = 0 := by
  induction n generalizing M with
  | zero => exact flasque_H1_zero M fl z
  | succ n ih =>
    let i := Injective.ι M
    let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
    have h : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
    have flQ := flasque_of_exact h fl (flasque_of_injective (Injective.under M))
    obtain ⟨w,hw⟩ := Ext.covariant_sequence_exact₁ _ h z (Ext.eq_zero_of_injective _) (rfl : n+1+1 = n+1+1)
    rw [← hw,ih _ flQ w,Ext.zero_comp]

end Resolution.Lipman
