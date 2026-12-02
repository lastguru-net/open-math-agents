import research.Resolution.RationalPointBlowup

/-! On the blowup of a rational surface singularity, functions on the
n-th infinitesimal neighborhood cut out by the maximal ideal are A/mⁿ. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
universe u

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

/-- Vanishing of H¹ gives a split two-affine cover on a separated scheme
as soon as a two-affine cover exists. -/
theorem split_affine_cover_of_H1_zero [IsIntegral X] [X.IsSeparated]
    (a : A →+* Γ(X,⊤)) (van : ∀ z : firstCohomology X A (structureModule X a), z = 0)
    (cover : ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤) :
    HasSplitAffineCover (⊤ : X.Opens) := by
  obtain ⟨U,V,hU,hV,cov⟩ := cover
  refine ⟨U,V,cov,hU,hV,hU.inf hV,fun t => ?_⟩
  by_cases h : Nonempty (U ⊓ V : X.Opens)
  · obtain ⟨x⟩ := h
    let : Nonempty U := ⟨⟨x.val,x.property.1⟩⟩
    let : Nonempty V := ⟨⟨x.val,x.property.2⟩⟩
    obtain ⟨b,c,eq⟩ := split_overlap_of_H1_zero a van U V cov t
    exact ⟨b,-c,by simpa only [map_neg,← sub_eq_add_neg] using eq⟩
  · have bot := (U ⊓ V).not_nonempty_iff_eq_bot.mp (fun mem => h mem.to_subtype)
    have : Subsingleton Γ(X,U ⊓ V) := by rw [bot]; infer_instance
    exact ⟨0,0,Subsingleton.elim _ _⟩

/-- If a base function restricts to zero on a closed subscheme, then it
generates an ideal contained in the ideal sheaf of the subscheme. -/
private theorem extended_kernel_le (p : X ⟶ Spec (.of A)) (J : X.IdealSheafData) :
    extendedBaseIdeal p (RingHom.ker (J.subschemeι.appTop.hom.comp (baseToGlobal p))) ≤ J := by
  intro U
  change (((RingHom.ker _).map (baseToGlobal p)).map (sectionRes le_top)) ≤ J.ideal U
  rw [Ideal.map_map]
  apply Ideal.map_le_iff_le_comap.mpr
  intro t ht
  rw [← J.ker_subschemeι_app U]
  change J.subschemeι.app U.val (sectionRes le_top (baseToGlobal p t)) = 0
  refine (ConcreteCategory.congr_hom (J.subschemeι.naturality (homOfLE (le_top : U.val ≤ ⊤)).op)
    (baseToGlobal p t)).trans ?_
  change sectionRes _ (J.subschemeι.appTop (baseToGlobal p t)) = 0
  exact (congrArg _ (show J.subschemeι.appTop (baseToGlobal p t) = 0 from ht)).trans (map_zero _)

variable [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A] [IsNoetherianRing A] [IsIntegral X]

/-- The canonical map on sections of the thickening is an isomorphism from
A/mⁿ. The multiplication and coefficient map are preserved. -/
theorem sections_exceptional_thickening (p : X ⟶ Spec (.of A)) [IsProper p]
    (bir : Scheme.BirationalOver p (𝟙 _)) (inv : (extendedBaseIdeal p (maximalIdeal A)).IsInvertible)
    (van : ∀ z : firstCohomology X A (structureModule X (baseToGlobal p)), z = 0)
    (cover : ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤) (n : ℕ) :
    let J := extendedBaseIdeal p (maximalIdeal A ^ n)
    ∃ e : A ⧸ (maximalIdeal A)^n ≃+* Γ(J.subscheme,⊤),
      e.toRingHom.comp (Ideal.Quotient.mk _) = J.subschemeι.appTop.hom.comp (baseToGlobal p) := by
  intro J
  let θ := J.subschemeι.appTop.hom.comp (baseToGlobal p)
  have : X.IsSeparated := by rw [Scheme.isSeparated_iff,← terminal.comp_from p]; infer_instance
  have split := split_affine_cover_of_H1_zero _ van cover
  have sur : Function.Surjective θ := (global_ideal_quotient_surjective split _).comp (birational_global_bijective p bir).2
  have kills : (maximalIdeal A)^n ≤ RingHom.ker θ := fun x hx =>
    global_ideal_le_quotient_kernel split _ (Ideal.mem_map_of_mem _ hx)
  have ker := kills.antisymm ((extended_maximal_pow_contracts p bir inv van cover _ n).mp (extended_kernel_le p J))
  refine ⟨(Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective sur),?_⟩
  ext t
  rfl

omit [IsIntegral X] in
/-- On the point blowup itself the thickening has exactly the expected
functions, without a separate hypothesis on the blowup model. In particular
the exceptional divisor (n = 1) has just the residue field as global functions. -/
theorem rational_blowup_thickening_sections (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A) (n : ℕ) :
    let p := affineBlowupMap (maximalIdeal A)
    let J := extendedBaseIdeal p (maximalIdeal A ^ n)
    ∃ e : A ⧸ (maximalIdeal A)^n ≃+* Γ(J.subscheme,⊤),
      e.toRingHom.comp (Ideal.Quotient.mk _) = J.subschemeι.appTop.hom.comp (baseToGlobal p) := by
  intro p J
  have ne : maximalIdeal A ≠ ⊥ := fun h => (by decide : (0 : WithBot ℕ∞) ≠ 2)
    ((ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr h)).symm.trans dim)
  obtain ⟨q,hq,nq⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have := Resolution.affineBlowup_integral (maximalIdeal A) ⟨q,hq⟩ nq
  have : IsProper p := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have bir := Resolution.affineBlowup_birational (maximalIdeal A) ⟨q,hq⟩ nq
  have inv : (extendedBaseIdeal p (maximalIdeal A)).IsInvertible := by
    rw [extendedBaseIdeal_eq_comap]; exact (affineBlowupMap_isBlowUp _).admissible
  have cover := two_affines_finite_over_surface_blowup dim (maximalIdeal A) (𝟙 _) (by simpa using bir)
  exact sections_exceptional_thickening _ bir inv (rat _ bir (normal_rational_surface_blowup k dim rat)) cover n

end Resolution.Lipman
