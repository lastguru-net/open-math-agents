import research.Resolution.RationalExceptionalSections

/-! The global section rings of the exceptional thickenings form the usual
quotient system. In particular their successive kernels are the graded
pieces of the maximal ideal. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing Scheme.IdealSheafData
universe u
variable {A : Type u} [CommRing A] {X : Scheme.{u}} (p : X ⟶ Spec (.of A)) (I : Ideal A)

private theorem quotient_factor_ker {J K : Ideal A} (le : J ≤ K) :
    RingHom.ker (Ideal.Quotient.factor le) = K.map (Ideal.Quotient.mk J) := by
  ext v
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [RingHom.mem_ker,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
  change t ∈ K ↔ t ∈ (K.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J)
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,← RingHom.ker_eq_comap_bot,Ideal.mk_ker,sup_eq_left.mpr le]

/-- The ring identifications for individual thickenings commute with all
restriction maps. -/
theorem thickening_restriction_compat {n m : ℕ} (h : n ≤ m)
    (en : A ⧸ I^n ≃+* Γ((extendedBaseIdeal p (I^n)).subscheme,⊤))
    (em : A ⧸ I^m ≃+* Γ((extendedBaseIdeal p (I^m)).subscheme,⊤))
    (hn : en.toRingHom.comp (Ideal.Quotient.mk _) =
      (extendedBaseIdeal p (I^n)).subschemeι.appTop.hom.comp (baseToGlobal p))
    (hm : em.toRingHom.comp (Ideal.Quotient.mk _) =
      (extendedBaseIdeal p (I^m)).subschemeι.appTop.hom.comp (baseToGlobal p)) :
    let le := Ideal.pow_le_pow_right (I := I) h
    let j := inclusion (extendedBaseIdeal_mono p le)
    j.appTop.hom.comp em.toRingHom = en.toRingHom.comp (Ideal.Quotient.factor le) := by
  intro le j
  apply RingHom.ext
  intro v
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective v
  have a := DFunLike.congr_fun hm t
  have b := DFunLike.congr_fun hn t
  change em _ = _ at a
  change en _ = _ at b
  change j.appTop (em (Ideal.Quotient.mk _ t)) = en (Ideal.Quotient.mk _ t)
  rw [a,b]
  have eqj := congrArg Scheme.Hom.appTop (inclusion_subschemeι (extendedBaseIdeal_mono p le))
  rw [Scheme.Hom.comp_appTop] at eqj
  exact ConcreteCategory.congr_hom eqj (baseToGlobal p t)

/-- Via the section isomorphism at level n+1, the ideal of functions vanishing
at level n is precisely the image of Iⁿ in A/Iⁿ⁺¹. -/
theorem thickening_successive_kernel (n : ℕ)
    (e : ∀ d, A ⧸ I^d ≃+* Γ((extendedBaseIdeal p (I^d)).subscheme,⊤))
    (eq : ∀ d, (e d).toRingHom.comp (Ideal.Quotient.mk _) =
      (extendedBaseIdeal p (I^d)).subschemeι.appTop.hom.comp (baseToGlobal p)) :
    let le := Ideal.pow_le_pow_right (I := I) (Nat.le_succ n)
    let j := inclusion (extendedBaseIdeal_mono p le)
    (RingHom.ker j.appTop.hom).comap (e (n+1)).toRingHom = (I^n).map (Ideal.Quotient.mk (I^(n+1))) := by
  intro le j
  have comm := thickening_restriction_compat p I (Nat.le_succ n) (e n) (e (n+1)) (eq n) (eq (n+1))
  change j.appTop.hom.comp (e (n+1)).toRingHom = _ at comm
  rw [RingHom.comap_ker,comm,← RingHom.comap_ker,(RingHom.injective_iff_ker_eq_bot (e n).toRingHom).mp (e n).injective,
    ← RingHom.ker_eq_comap_bot,quotient_factor_ker]

/-- The full system of infinitesimal neighborhoods of the exceptional curve
of a rational point blowup has graded pieces mⁿ/mⁿ⁺¹. -/
theorem rational_exceptional_graded_sections [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A] (dim : ringKrullDim A = 2)
    (rat : NormalModelH1Vanishes A) :
    let m := maximalIdeal A
    let π := affineBlowupMap m
    let J (d : ℕ) := extendedBaseIdeal π (m^d)
    ∃ (e : ∀ d, A ⧸ m^d ≃+* Γ((J d).subscheme,⊤)),
      (∀ d, (e d).toRingHom.comp (Ideal.Quotient.mk _) = (J d).subschemeι.appTop.hom.comp (baseToGlobal π)) ∧
      ∀ n, let j := inclusion (extendedBaseIdeal_mono π (Ideal.pow_le_pow_right (I := m) (Nat.le_succ n)))
        (RingHom.ker j.appTop.hom).comap (e (n+1)).toRingHom = (m^n).map (Ideal.Quotient.mk (m^(n+1))) := by
  intro m π J
  choose e eq using rational_blowup_thickening_sections k dim rat
  exact ⟨e,eq,fun n => thickening_successive_kernel π m n e eq⟩

end Resolution.Lipman
