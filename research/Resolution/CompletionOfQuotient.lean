/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Completion commutes with quotients of Noetherian rings. Adapted from
resolutionorg/singularity, commit 3c7e33e5a727e311d688db5f81cd597d1ace4754,
Singularity/Algebra/GRingPermanence and Singularity/Algebra/GRingQuotient. -/

open IsLocalRing TensorProduct
universe u
namespace Resolution.Lipman
section AdicCompletionMap

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Let `f : R → S` be a ring homomorphism, and let `I`, `J` be ideals with `f(I) ⊆ J`. The maps `R̂ → R / I ^ n → S / J ^ n` are compatible with the transition maps. -/
theorem adicCompletionRingHom_compat (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (hf : I.map f ≤ J) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp
        ((Ideal.quotientMap (I := I ^ n) (J ^ n) f (Ideal.map_le_iff_le_comap.1
          (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n))).comp
          (AdicCompletion.evalₐ I n).toRingHom) =
      (Ideal.quotientMap (I := I ^ m) (J ^ m) f (Ideal.map_le_iff_le_comap.1
        (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf m))).comp
        (AdicCompletion.evalₐ I m).toRingHom := by
  ext x
  obtain ⟨r, rfl⟩ := AdicCompletion.mk_surjective I R x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk]
  rw [Ideal.Quotient.eq, ← map_sub]
  have hr := Ideal.Quotient.eq.1 (AdicCompletion.Ideal.mk_eq_mk I hle r)
  have hIJ : (I ^ m).map f ≤ J ^ m := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hf m
  exact hIJ (Ideal.mem_map_of_mem f hr)

/-- Let `f : R → S` be a ring homomorphism, and let `I`, `J` be ideals with `f(I) ⊆ J`. This is the induced ring homomorphism from the `I`-adic completion of `R` to the `J`-adic completion of `S`. -/
noncomputable def adicCompletionRingHom (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (hf : I.map f ≤ J) : AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J
    (fun n => (Ideal.quotientMap (I := I ^ n) (J ^ n) f (Ideal.map_le_iff_le_comap.1
      (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n))).comp
        (AdicCompletion.evalₐ I n).toRingHom)
    (adicCompletionRingHom_compat I J f hf)

theorem evalₐ_adicCompletionRingHom (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (hf : I.map f ≤ J) (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (adicCompletionRingHom I J f hf x) =
      Ideal.quotientMap (I := I ^ n) (J ^ n) f (Ideal.map_le_iff_le_comap.1
        (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n))
        (AdicCompletion.evalₐ I n x) := by
  unfold adicCompletionRingHom
  exact AdicCompletion.evalₐ_liftRingHom J _ (adicCompletionRingHom_compat I J f hf) n x

/-- The map of completions commutes with the maps from `R` and `S`. -/
theorem adicCompletionRingHom_algebraMap (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (hf : I.map f ≤ J) (r : R) :
    adicCompletionRingHom I J f hf (algebraMap R (AdicCompletion I R) r) =
      algebraMap S (AdicCompletion J S) (f r) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalₐ_adicCompletionRingHom, AlgHom.commutes, AlgHom.commutes,
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk]

end AdicCompletionMap

section Completion

variable {R : Type u} [CommRing R] (I J : Ideal R)

/-- In the completion `R̂` of `R`, the map `R̂ ⊗_R R → R̂` sends `r ⊗ s` to the product of `r` and the image of `s`. The scalar multiplication of `R̂` on its module completion `R̂` is the multiplication of the ring `R̂`. -/
theorem ofTensorProduct_tmul_eq_mul (r : AdicCompletion I R) (s : R) :
    AdicCompletion.ofTensorProduct I R (r ⊗ₜ s) = r * AdicCompletion.of I R s := by
  rw [AdicCompletion.ofTensorProduct_tmul]
  refine AdicCompletion.ext fun n => ?_
  rw [AdicCompletion.smul_eval, AdicCompletion.val_mul]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (r.val n)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((AdicCompletion.of I R s).val n)
  rw [← ha, ← hb]
  rfl

variable [IsNoetherianRing R]

/-- Let `R` be a Noetherian ring and let `I`, `J` be ideals of `R`. The map from the `I`-adic completion of `R` to the `I (R ⧸ J)`-adic completion of `R ⧸ J` is surjective. The map is surjective modulo `I`, and the completion of `R` is complete. -/
theorem adicCompletionRingHom_quotient_surjective :
    Function.Surjective (adicCompletionRingHom I (I.map (Ideal.Quotient.mk J))
      (Ideal.Quotient.mk J) le_rfl) := by
  have hfg : I.FG := IsNoetherian.noetherian I
  have hfg' : (I.map (Ideal.Quotient.mk J)).FG := hfg.map _
  have hmap : (I.map (algebraMap R (AdicCompletion I R))).map
      (adicCompletionRingHom I (I.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J) le_rfl) =
      (I.map (Ideal.Quotient.mk J)).map (algebraMap (R ⧸ J)
        (AdicCompletion (I.map (Ideal.Quotient.mk J)) (R ⧸ J))) := by
    have hcomp : (adicCompletionRingHom I (I.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J)
        le_rfl).comp (algebraMap R (AdicCompletion I R)) = (algebraMap (R ⧸ J)
          (AdicCompletion (I.map (Ideal.Quotient.mk J)) (R ⧸ J))).comp (Ideal.Quotient.mk J) :=
      RingHom.ext fun r => adicCompletionRingHom_algebraMap I _ _ le_rfl r
    rw [Ideal.map_map, Ideal.map_map, hcomp]
  have : IsAdicComplete (I.map (algebraMap R (AdicCompletion I R))) (AdicCompletion I R) :=
    AdicCompletion.isAdicComplete_self I hfg
  have h2 := AdicCompletion.isAdicComplete_self (I.map (Ideal.Quotient.mk J)) hfg'
  have : IsHausdorff ((I.map (algebraMap R (AdicCompletion I R))).map
      (adicCompletionRingHom I (I.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J) le_rfl))
      (AdicCompletion (I.map (Ideal.Quotient.mk J)) (R ⧸ J)) := by
    rw [hmap]
    infer_instance
  refine surjective_of_mk_map_comp_surjective (I := I.map (algebraMap R (AdicCompletion I R))) _
    fun y => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalOneₐ (I.map (Ideal.Quotient.mk J)) y)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨algebraMap R (AdicCompletion I R) r, ?_⟩
  rw [RingHom.comp_apply, adicCompletionRingHom_algebraMap, Ideal.Quotient.eq, hmap,
    ← AdicCompletion.ker_evalOneₐ_eq_map _ hfg', RingHom.mem_ker, map_sub]
  show AdicCompletion.evalOneₐ (I.map (Ideal.Quotient.mk J)) (algebraMap (R ⧸ J) _
      (Ideal.Quotient.mk J r)) - AdicCompletion.evalOneₐ (I.map (Ideal.Quotient.mk J)) y = 0
  rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq, hc, sub_self]

/-- Let `R` be a Noetherian ring and let `I`, `J` be ideals of `R`. The kernel of the map from the `I`-adic completion `R̂` of `R` to the completion of `R ⧸ J` is `J R̂`. The completion is exact on finite modules, and the completion of `J` is the image of `R̂ ⊗ J`. -/
theorem ker_adicCompletionRingHom_quotient :
    RingHom.ker (adicCompletionRingHom I (I.map (Ideal.Quotient.mk J))
      (Ideal.Quotient.mk J) le_rfl) = J.map (algebraMap R (AdicCompletion I R)) := by
  refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun j hj => ?_)
  · obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
    have h0 : AdicCompletion.map I J.mkQ (AdicCompletion.mk I R a) = 0 := by
      ext n
      have h1 := congrArg (AdicCompletion.evalₐ (I.map (Ideal.Quotient.mk J)) n)
        (RingHom.mem_ker.1 hx)
      rw [evalₐ_adicCompletionRingHom, map_zero, AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk,
        Ideal.Quotient.eq_zero_iff_mem, ← Ideal.map_pow] at h1
      obtain ⟨z, hz, hz'⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
      have h3 : J.mkQ (a.val n) ∈ (I ^ n • ⊤ : Submodule R (R ⧸ J)) := by
        have h4 : J.mkQ (a.val n) = z • J.mkQ 1 := by
          rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
          exact hz'.symm
        rw [h4]
        exact Submodule.smul_mem_smul hz Submodule.mem_top
      rw [AdicCompletion.map_val_apply, AdicCompletion.mk_apply_coe, Submodule.mkQ_apply,
        LinearMap.reduceModIdeal_apply, AdicCompletion.val_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 h3
    obtain ⟨y, hy⟩ := (AdicCompletion.map_exact (I := I) (Submodule.injective_subtype J)
      (LinearMap.exact_subtype_mkQ J) (Submodule.mkQ_surjective J) _).1 h0
    obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I J y
    have h5 := LinearMap.congr_fun (AdicCompletion.ofTensorProduct_naturality I J.subtype) t
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h5
    rw [← hy, h5]
    clear hy h5
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul r j =>
      rw [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
        ofTensorProduct_tmul_eq_mul]
      exact Ideal.mul_mem_left _ r (Ideal.mem_map_of_mem (algebraMap R (AdicCompletion I R)) j.2)
    | add s t hs ht => rw [map_add, map_add]; exact add_mem hs ht
  · rw [Ideal.mem_comap, RingHom.mem_ker, adicCompletionRingHom_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem.2 hj, map_zero]

/-- Let `R` be a Noetherian ring and let `I`, `J` be ideals of `R`. Let `R̂` be the `I`-adic completion of `R`. Then `R̂ ⧸ J R̂` is isomorphic to the `I (R ⧸ J)`-adic completion of `R ⧸ J` as a ring. -/
noncomputable def adicCompletionQuotientRingEquiv :
    (AdicCompletion I R ⧸ J.map (algebraMap R (AdicCompletion I R))) ≃+*
      AdicCompletion (I.map (Ideal.Quotient.mk J)) (R ⧸ J) :=
  (Ideal.quotEquivOfEq (ker_adicCompletionRingHom_quotient I J).symm).trans
    (RingHom.quotientKerEquivOfSurjective (adicCompletionRingHom_quotient_surjective I J))

theorem adicCompletionQuotientRingEquiv_mk (x : AdicCompletion I R) :
    adicCompletionQuotientRingEquiv I J (Ideal.Quotient.mk _ x) =
      adicCompletionRingHom I (I.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J) le_rfl x :=
  rfl

/-- The isomorphism `R̂ ⧸ J R̂ ≃ (R ⧸ J)^` commutes with the maps from `R`. -/
theorem adicCompletionQuotientRingEquiv_algebraMap (r : R) :
    adicCompletionQuotientRingEquiv I J
        (Ideal.Quotient.mk _ (algebraMap R (AdicCompletion I R) r)) =
      algebraMap (R ⧸ J) (AdicCompletion (I.map (Ideal.Quotient.mk J)) (R ⧸ J))
        (Ideal.Quotient.mk J r) :=
  adicCompletionRingHom_algebraMap I _ _ le_rfl r

end Completion

end Resolution.Lipman
