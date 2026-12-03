import research.Resolution.ExceptionalCurveCohomology
import research.Resolution.ExceptionalThickeningMaps

/-! The kernel of restriction between two exceptional thickenings on a
rational point blowup has zero H¹. On consecutive thickenings it is the
sheaf of functions vanishing to the indicated order, modulo the next power. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
  Scheme.IdealSheafData Opposite
universe u

variable {X Y : Scheme.{u}} {A : Type u} [CommRing A]

/-- Restriction to a closed subscheme gives a short exact sequence of
module sheaves with the ideal as its kernel. -/
theorem closed_immersion_restriction_exact (j : Y ⟶ X) [IsClosedImmersion j] (a : A →+* Γ(X,⊤)) :
    let q := modulePullback j (globalCoefficient X a)
    (ShortComplex.mk (kernel.ι q) q (kernel.condition q)).ShortExact := by
  intro q
  have : Epi q := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of X) (C := ModuleCat.{u} A) q).mp
    apply (TopCat.Presheaf.isLocallySurjective_iff (X := TopCat.of X) (C := ModuleCat.{u} A) q.hom).mpr
    intro U s x hx
    obtain ⟨V,aff,hV,i⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    obtain ⟨t,ht⟩ := j.app_surjective V aff (moduleRes _ i s)
    exact ⟨V,i,⟨t,ht⟩,hV⟩
  exact { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel q) }

/-- If functions on the closed subscheme lift globally, then vanishing
of H¹ for the structure sheaf implies vanishing for the ideal sheaf. -/
theorem closed_immersion_kernel_H1_zero (j : Y ⟶ X) [IsClosedImmersion j] (a : A →+* Γ(X,⊤))
    (sur : Function.Surjective j.appTop) (van : ∀ z : firstCohomology X A (structureModule X a), z = 0) :
    ∀ z : firstCohomology X A (kernel (modulePullback j (globalCoefficient X a))), z = 0 := by
  let e := cokernel_H1_of_H1_zero (closed_immersion_restriction_exact j a) van
  intro z
  obtain ⟨v,rfl⟩ := e.surjective z
  obtain ⟨s,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨t,ht⟩ := sur s
  exact (congrArg e ((Submodule.Quotient.mk_eq_zero _).mpr ⟨t,ht⟩)).trans e.map_zero

variable [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A] [IsNoetherianRing A]

/-- For any two levels of the exceptional thickening, the ideal of the smaller
one on the larger one has vanishing H¹. In particular this holds on every
successive layer, even when the exceptional divisor is nonreduced. -/
theorem exceptional_layer_H1_zero (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A) {n m : ℕ} (h : n ≤ m)
    {B : Type u} [CommRing B] :
    let I := maximalIdeal A
    let p := affineBlowupMap I
    let E := (extendedBaseIdeal p (I^m)).subscheme
    let j := inclusion (extendedBaseIdeal_mono p (Ideal.pow_le_pow_right (I := I) h))
    ∀ a : B →+* Γ(E,⊤), ∀ z : firstCohomology E B (kernel (modulePullback j (globalCoefficient E a))), z = 0 := by
  intro I p E j a
  apply closed_immersion_kernel_H1_zero j a _ (exceptional_thickening_H1_zero k dim rat m a)
  obtain ⟨en,hn⟩ := rational_blowup_thickening_sections k dim rat n
  obtain ⟨em,hm⟩ := rational_blowup_thickening_sections k dim rat m
  have comm := thickening_restriction_compat p I h en em hn hm
  intro s
  obtain ⟨t,ht⟩ := Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I := I) h) (en.symm s)
  refine ⟨em t,?_⟩
  exact (DFunLike.congr_fun comm t).trans ((congrArg en ht).trans (en.apply_symm_apply s))

end Resolution.Lipman
