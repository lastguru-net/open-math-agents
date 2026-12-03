import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Comparison of completions using their finite quotients. The inverse-limit
construction is adapted from resolutionorg/singularity, commit
3c7e33e5a727e311d688db5f81cd597d1ace4754, Algebra/LocalPolynomialCompletion. -/

noncomputable section
namespace Resolution.Lipman
variable {S A : Type*} [CommRing S] [CommRing A]

private theorem factor_eval (I : Ideal S) {m n : ℕ} (hle : m ≤ n)
    (x : AdicCompletion I S) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective I S x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have h := AdicCompletion.AdicCauchySequence.mk_eq_mk hle f
  rw [Submodule.Quotient.eq] at h
  simpa [smul_eq_mul, Ideal.mul_top] using h

/-- A map giving isomorphisms on the finite quotients induces a completion
isomorphism compatible with the original ring map. -/
theorem completion_equiv_of_quotients (I : Ideal S) (J : Ideal A) (f : S →+* A)
    (e : ∀ n : ℕ, (S ⧸ I ^ n) ≃+* (A ⧸ J ^ n))
    (mk : ∀ n x, e n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x)) :
    ∃ E : AdicCompletion I S ≃+* AdicCompletion J A,
      ∀ x, E (AdicCompletion.of I S x) = AdicCompletion.of J A (f x) := by
  have he {m n : ℕ} (hle : m ≤ n) (x : S ⧸ I^n) :
      Ideal.Quotient.factorPow J hle (e n x) = e m (Ideal.Quotient.factorPow I hle x) := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [mk]
    exact (mk m x).symm
  have he' : ∀ {m n : ℕ} (hle : m ≤ n) (y : A ⧸ J ^ n),
      Ideal.Quotient.factorPow I hle ((e n).symm y) =
        (e m).symm (Ideal.Quotient.factorPow J hle y) := by
    intro m n hle y
    apply (e m).injective
    rw [← he hle, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  let F : AdicCompletion I S →+* AdicCompletion J A :=
    AdicCompletion.liftRingHom J
      (fun n ↦ (e n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom)
      (fun hle ↦ by
        ext x
        simp [he hle, factor_eval])
  let G : AdicCompletion J A →+* AdicCompletion I S :=
    AdicCompletion.liftRingHom I
      (fun n ↦ (e n).symm.toRingHom.comp (AdicCompletion.evalₐ J n).toRingHom)
      (fun hle ↦ by
        ext y
        simp [he' hle, factor_eval])
  have hF : ∀ (n : ℕ) (x : AdicCompletion I S),
      AdicCompletion.evalₐ J n (F x) = e n (AdicCompletion.evalₐ I n x) :=
    fun n x ↦ AdicCompletion.evalₐ_liftRingHom J _ _ n x
  have hG : ∀ (n : ℕ) (y : AdicCompletion J A),
      AdicCompletion.evalₐ I n (G y) = (e n).symm (AdicCompletion.evalₐ J n y) :=
    fun n y ↦ AdicCompletion.evalₐ_liftRingHom I _ _ n y
  refine ⟨RingEquiv.ofRingHom F G ?_ ?_, ?_⟩
  · ext y : 1
    refine AdicCompletion.ext_evalₐ (fun n ↦ ?_)
    rw [RingHom.comp_apply, hF, hG, RingEquiv.apply_symm_apply, RingHom.id_apply]
  · ext x : 1
    refine AdicCompletion.ext_evalₐ (fun n ↦ ?_)
    rw [RingHom.comp_apply, hG, hF, RingEquiv.symm_apply_apply, RingHom.id_apply]

  · intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    change AdicCompletion.evalₐ J n (F _) = _
    rw [hF, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, mk]

/-- A ring map which reaches every residue class and detects ideal membership
induces the canonical isomorphism of quotient rings. -/
noncomputable def quotientEquivOfApproximation (I : Ideal S) (J : Ideal A) (f : S →+* A)
    (detect : ∀ x, f x ∈ J ↔ x ∈ I) (approx : ∀ y, ∃ x, y - f x ∈ J) :
    (S ⧸ I) ≃+* (A ⧸ J) := by
  let g := Ideal.quotientMap J f (I := I) fun x hx => (detect x).mpr hx
  apply RingEquiv.ofBijective g
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((detect x).mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  · intro z
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x,hx⟩ := approx y
    exact ⟨Ideal.Quotient.mk _ x, (Ideal.Quotient.eq.mpr hx).symm⟩

/-- It suffices that the map detects membership in each power and reaches each
residue class. -/
theorem completion_equiv_of_approximation (I : Ideal S) (J : Ideal A) (f : S →+* A)
    (detect : ∀ n x, f x ∈ J^n ↔ x ∈ I^n) (approx : ∀ n y, ∃ x, y - f x ∈ J^n) :
    ∃ E : AdicCompletion I S ≃+* AdicCompletion J A,
      ∀ x, E (AdicCompletion.of I S x) = AdicCompletion.of J A (f x) :=
  completion_equiv_of_quotients I J f
    (fun n => quotientEquivOfApproximation _ _ f (detect n) (approx n)) (fun _ _ => rfl)

/-- Localizing at the maximal ideal before completion preserves the completed
ring and the images of its coefficients. -/
theorem completion_equiv_at_maximal (I : Ideal S) [I.IsMaximal] :
    let L := Localization.AtPrime I
    ∃ E : AdicCompletion I S ≃+* AdicCompletion (IsLocalRing.maximalIdeal L) L,
      ∀ x, E (AdicCompletion.of I S x) = AdicCompletion.of _ L (algebraMap S L x) :=
  completion_equiv_of_quotients _ _ _ (fun n =>
    (IsLocalization.AtPrime.equivQuotMaximalIdealPow I (Localization.AtPrime I) n).toRingEquiv)
    (fun n x => IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk I _ n x)

end Resolution.Lipman
