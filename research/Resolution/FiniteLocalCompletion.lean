import research.Resolution.CompletionOverClosedFiber
import research.Resolution.NoetherianCompletion
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-! Completing a finite local algebra along an ideal above the closed
point is base change to the completed base whenever the ideal powers are
cofinal with powers of the extended maximal ideal. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
open scoped TensorProduct
universe u

private theorem complete_finite_module (B M : Type*) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [AddCommGroup M] [Module B M] [Module.Finite B M] [IsAdicComplete (maximalIdeal B) B] :
    IsAdicComplete (maximalIdeal B) M := by
  let I := maximalIdeal B
  let : IsHausdorff I M := IsHausdorff.of_isLocalRing _ _ (maximalIdeal.isMaximal B).ne_top
  apply AdicCompletion.of_bijective_iff.mp
  refine ⟨AdicCompletion.of_injective I M,?_⟩
  intro z
  obtain ⟨t,rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M z
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | tmul b m =>
    obtain ⟨r,rfl⟩ := AdicCompletion.of_surjective I B b
    refine ⟨r • m,?_⟩
    rw [map_smul,AdicCompletion.ofTensorProduct_tmul]
    exact (IsScalarTower.algebraMap_smul (AdicCompletion I B) r _).symm
  | add s t hs ht =>
    obtain ⟨v,hv⟩ := hs
    obtain ⟨w,hw⟩ := ht
    exact ⟨v+w,by rw [map_add,map_add,hv,hw]⟩

private theorem complete_of_cofinal_powers {T : Type*} [CommRing T] (I J : Ideal T)
    (le : I ≤ J) (c : ℕ) (pos : 0 < c) (cofinal : J^c ≤ I) [IsAdicComplete I T] :
    IsAdicComplete J T := by
  have lower (n : ℕ) : J^(c*n) ≤ I^n := by rw [pow_mul]; exact Ideal.pow_right_mono cofinal n
  have lower' (n : ℕ) : (J^(c*n) • ⊤ : Submodule T T) ≤ I^n • ⊤ := Submodule.smul_mono (lower n) le_rfl
  have upper (n : ℕ) : (I^n • ⊤ : Submodule T T) ≤ J^n • ⊤ := Submodule.smul_mono (Ideal.pow_right_mono le n) le_rfl
  refine { haus' := ?_, prec' := ?_ }
  · intro x h
    exact IsHausdorff.haus' (I := I) x (fun n => (h (c*n)).mono (lower' n))
  · intro f h
    let g (i : ℕ) := f (c*i)
    obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I := I) g (fun {m n} hmn =>
      (h (Nat.mul_le_mul_left c hmn)).mono (lower' m))
    refine ⟨x,fun n => ?_⟩
    exact (h (Nat.le_mul_of_pos_left n pos)).trans ((hx n).mono (upper n))

/-- The tensor product of a finite local algebra with the completed base
is its completion, with the canonical images of all algebra elements. -/
theorem finite_local_completion_tensor (A S : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing S] [Algebra A S] [Module.Finite A S] (J : Ideal S)
    (above : (maximalIdeal A).map (algebraMap A S) ≤ J)
    (cofinal : ∃ c : ℕ, 0 < c ∧ J^c ≤ (maximalIdeal A).map (algebraMap A S)) :
    let B := AdicCompletion (maximalIdeal A) A
    ∃ E : AdicCompletion J S ≃+* S ⊗[A] B,
      (∀ s : S, E (AdicCompletion.of J S s) = algebraMap S _ s) ∧
      ∀ (g : B →+* AdicCompletion J S),
        (∀ a, g (algebraMap A B a) = algebraMap S _ (algebraMap A S a)) →
        ∀ b, E (g b) = (Algebra.TensorProduct.includeRight : B →ₐ[A] S ⊗[A] B) b := by
  let m := maximalIdeal A
  let B := AdicCompletion m A
  let T := S ⊗[A] B
  let j := algebraMap S T
  let θ := (Algebra.TensorProduct.includeRight : B →ₐ[A] T).toRingHom
  let := θ.toAlgebra
  have bc : (algebraMap B (B ⊗[A] S)).Finite := RingHom.finite_algebraMap.mpr inferInstance
  let swap := (Algebra.TensorProduct.comm A B S).toRingEquiv
  have identity : swap.toRingHom.comp (algebraMap B (B ⊗[A] S)) = θ := RingHom.ext fun b => by
    change (Algebra.TensorProduct.comm A B S) (b ⊗ₜ[A] 1) = _
    rw [Algebra.TensorProduct.comm_tmul]
    rfl
  have fin : θ.Finite := identity ▸ (RingHom.Finite.of_surjective _ swap.surjective).comp bc
  have : Module.Finite B T := fin
  let := isNoetherianRing_adicCompletion m
  have : IsAdicComplete (maximalIdeal B) T := complete_finite_module B T
  let I := (maximalIdeal B).map θ
  have : IsAdicComplete I T := (IsAdicComplete.map_algebraMap_iff _ _).mpr ‹IsAdicComplete (maximalIdeal B) T›
  have square : θ.comp (algebraMap A B) = j.comp (algebraMap A S) := by
    ext a
    exact (Algebra.TensorProduct.includeRight.commutes a).trans (IsScalarTower.algebraMap_apply A S T a)
  have same : I = (m.map (algebraMap A S)).map j := by
    change (maximalIdeal B).map θ = _
    rw [AdicCompletion.maximalIdeal_eq_map,Ideal.map_map,Ideal.map_map,square]
  obtain ⟨c,pos,hc⟩ := cofinal
  have : IsAdicComplete (J.map j) T := complete_of_cofinal_powers I _ (same ▸ Ideal.map_mono above)
    c pos (by rw [← Ideal.map_pow,same]; exact Ideal.map_mono hc)
  let E := (AdicCompletion.ofAlgEquiv (J.map j)).symm.toRingEquiv
  obtain ⟨H,coeff⟩ := completion_over_closed_fiber A S J above
  let e := H.trans E
  have he (s : S) : e (AdicCompletion.of J S s) = j s := by
    change E (H _) = _
    rw [coeff]
    exact (AdicCompletion.ofAlgEquiv (J.map j)).symm_apply_apply _
  refine ⟨e,he,?_⟩
  intro g hg
  have compat : (e.toRingHom.comp g).comp (algebraMap A B) = θ.comp (algebraMap A B) := by
    rw [square]
    ext a
    change e (g (algebraMap A B a)) = j (algebraMap A S a)
    rw [hg]
    exact he _
  exact DFunLike.congr_fun (ringHom_ext_from_completion A (J.map j) _ θ compat
    (by rw [square,← Ideal.map_map]; exact Ideal.map_mono above))

end Resolution.Lipman
