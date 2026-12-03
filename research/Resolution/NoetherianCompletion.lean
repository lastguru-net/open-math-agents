/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Tactic.Ring

/-! Noetherianity of completions. The proof is from
resolutionorg/singularity, commit 3c7e33e5a727e311d688db5f81cd597d1ace4754,
Singularity/Algebra/CompletionCores. -/

namespace Resolution.Lipman
section CompletionNoetherian

variable {R : Type*} [CommRing R] (I : Ideal R) {r : ℕ} (a : Fin r → R)

/-- The ideal `(X_1, ..., X_r)` of `R[X_1, ..., X_r]` maps into `I` under `X_i ↦ a_i`. -/
theorem map_idealOfVars_le (ha : ∀ i, a i ∈ I) :
    (MvPolynomial.idealOfVars (Fin r) R).map (MvPolynomial.aeval a) ≤ I := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  simpa using ha i

theorem map_idealOfVars_eq (ha : Ideal.span (Set.range a) = I) :
    (MvPolynomial.idealOfVars (Fin r) R).map (MvPolynomial.aeval a) = I := by
  rw [Ideal.map_span, ← ha, ← Set.range_comp]
  congr 1
  ext x
  simp

/-- The map `R[X]/(X)^n → R/I^n` with `X_i ↦ a_i`. -/
noncomputable def polyQuotPowMap (ha : ∀ i, a i ∈ I) (n : ℕ) :
    MvPolynomial (Fin r) R ⧸ MvPolynomial.idealOfVars (Fin r) R ^ n →+* R ⧸ I ^ n :=
  Ideal.quotientMap (I ^ n) (MvPolynomial.aeval a).toRingHom (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono (map_idealOfVars_le I a ha) n)

/-- The ring map `(R[X])^ → R̂` from the `(X)`-adic completion of `R[X_1, ..., X_r]` to the
`I`-adic completion of `R`, given by `X_i ↦ a_i`. -/
noncomputable def adicCompletionPolyMap (ha : ∀ i, a i ∈ I) :
    AdicCompletion (MvPolynomial.idealOfVars (Fin r) R) (MvPolynomial (Fin r) R) →+*
      AdicCompletion I R :=
  AdicCompletion.liftRingHom I
    (fun n => (polyQuotPowMap I a ha n).comp
      (AdicCompletion.evalₐ (MvPolynomial.idealOfVars (Fin r) R) n).toRingHom)
    (fun {m n} hle => by
      ext x
      obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ x
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AdicCompletion.evalₐ_mk]
      rw [← AdicCompletion.Ideal.mk_eq_mk _ hle s]
      rfl)

theorem evalₐ_adicCompletionPolyMap (ha : ∀ i, a i ∈ I) (n : ℕ)
    (s : AdicCompletion.AdicCauchySequence (MvPolynomial.idealOfVars (Fin r) R)
      (MvPolynomial (Fin r) R)) :
    AdicCompletion.evalₐ I n (adicCompletionPolyMap I a ha (AdicCompletion.mk _ _ s)) =
      Ideal.Quotient.mk (I ^ n) (MvPolynomial.aeval a (s.val n)) := by
  simp only [adicCompletionPolyMap, AlgHom.toRingHom_eq_coe]
  rfl

theorem adicCompletionPolyMap_surjective (ha : Ideal.span (Set.range a) = I) :
    Function.Surjective (adicCompletionPolyMap I a
      (fun i => ha ▸ Ideal.subset_span ⟨i, rfl⟩)) := by
  intro x
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I R x
  set J := MvPolynomial.idealOfVars (Fin r) R
  set ψ := MvPolynomial.aeval (R := R) a
  have hψ : Function.Surjective ψ := fun y => ⟨MvPolynomial.C y, by simp [ψ]⟩
  have hdiff : ∀ n, ∃ t, t ∈ J ^ n ∧ ψ t = c.val (n + 1) - c.val n := by
    intro n
    have key : ∀ y ∈ I ^ n, ∃ t, t ∈ J ^ n ∧ ψ t = y := by
      intro y hy
      rw [← map_idealOfVars_eq I a ha, ← Ideal.map_pow] at hy
      exact (Ideal.mem_map_iff_of_surjective ψ hψ).1 hy
    apply key
    have := AdicCompletion.Ideal.mk_eq_mk I (Nat.le_succ n) c
    rw [Ideal.Quotient.eq] at this
    exact this
  choose d hdJ hdψ using hdiff
  let s : ℕ → MvPolynomial (Fin r) R :=
    fun n => MvPolynomial.C (c.val 0) + ∑ i ∈ Finset.range n, d i
  have hs : ∀ n, ψ (s n) = c.val n := by
    intro n
    have hC : ψ (MvPolynomial.C (c.val 0)) = c.val 0 := MvPolynomial.aeval_C a _
    simp only [s, map_add, map_sum, hdψ, Finset.sum_range_sub (fun i => c.val i), hC]
    ring
  let t : AdicCompletion.AdicCauchySequence J (MvPolynomial (Fin r) R) :=
    AdicCompletion.AdicCauchySequence.mk J _ s (fun n => by
      rw [SModEq.sub_mem]
      have : s n - s (n + 1) = -d n := by simp [s, Finset.sum_range_succ]
      rw [this, neg_mem_iff, smul_eq_mul, Ideal.mul_top]
      exact hdJ n)
  refine ⟨AdicCompletion.mk _ _ t, AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [evalₐ_adicCompletionPolyMap, AdicCompletion.evalₐ_mk]
  exact congrArg _ (hs n)

/-- Volume 1, Theorem 4.2.9 of the handbook, the second claim: if `a_1, ..., a_r` generate `I`,
then the `I`-adic completion of `R` is a quotient of `R[[X_1, ..., X_r]]`. -/
theorem exists_surjective_mvPowerSeries_adicCompletion (ha : Ideal.span (Set.range a) = I) :
    ∃ φ : MvPowerSeries (Fin r) R →+* AdicCompletion I R, Function.Surjective φ :=
  ⟨(adicCompletionPolyMap I a (fun i => ha ▸ Ideal.subset_span ⟨i, rfl⟩)).comp
      (MvPowerSeries.toAdicCompletionAlgEquiv (Fin r) R).toRingEquiv.toRingHom,
    (adicCompletionPolyMap_surjective I a ha).comp
      (MvPowerSeries.toAdicCompletionAlgEquiv (Fin r) R).surjective⟩

/-- Volume 1, Theorem 4.2.9 of the handbook: the `I`-adic completion of a Noetherian ring is
Noetherian. -/
theorem isNoetherianRing_adicCompletion [IsNoetherianRing R] :
    IsNoetherianRing (AdicCompletion I R) := by
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  let a : Fin s.card → R := fun i => (s.equivFin.symm i : R)
  have ha : Ideal.span (Set.range a) = I := by
    rw [← hs]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe, a]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (s.equivFin.symm i).2,
      fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩
  obtain ⟨φ, hφ⟩ := exists_surjective_mvPowerSeries_adicCompletion I a ha
  exact isNoetherianRing_of_surjective _ _ φ hφ

end CompletionNoetherian

end Resolution.Lipman
