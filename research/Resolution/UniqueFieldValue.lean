import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! Descent for a unique field-valued coordinate, without requiring
the extension containing the coordinate to be algebraic. -/

noncomputable section
namespace Resolution
open TensorProduct
open scoped TensorProduct
universe u v

private theorem scalar_of_tensor_equal {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    (x : K) (eq : x ⊗ₜ[k] (1:K) = (1:K) ⊗ₜ[k] x) : x ∈ (algebraMap k K).range := by
  let i := Algebra.linearMap k K
  obtain ⟨l,li⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (algebraMap k K).injective)
  have one : l 1 = 1 := by simpa [i] using LinearMap.congr_fun li 1
  let μ := (TensorProduct.lid k K).toLinearMap.comp (l.rTensor K)
  have h := congrArg μ eq
  change l x • (1:K) = l 1 • x at h
  rw [one,one_smul,Algebra.smul_def,mul_one] at h
  exact ⟨l x,h⟩

/-- If a coordinate has the same value under every pair of embeddings
over a perfect field, it already belongs to that field. Equality on
residue fields makes its tensor difference nilpotent. Frobenius then
gives descent of an actual scalar. -/
theorem scalar_of_unique_embeddings {k : Type u} {K : Type v} [Field k] [Field K]
    [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] (x : K)
    (agree : ∀ (L : Type v) [Field L] (f g : K →+* L),
      f.comp (algebraMap k K) = g.comp (algebraMap k K) → f x = g x) :
    x ∈ (algebraMap k K).range := by
  let T := K ⊗[k] K
  let l := (Algebra.TensorProduct.includeLeft : K →ₐ[k] T).toRingHom
  let r := (Algebra.TensorProduct.includeRight : K →ₐ[k] T).toRingHom
  have base : l.comp (algebraMap k K) = r.comp (algebraMap k K) := RingHom.ext fun a =>
    Algebra.TensorProduct.tmul_one_eq_one_tmul a
  have nil : IsNilpotent (l x-r x) := by
    apply nilpotent_iff_mem_prime.mpr
    intro J prime
    let β := algebraMap T J.ResidueField
    apply (Ideal.algebraMap_residueField_eq_zero (I := J)).mp
    rw [map_sub,sub_eq_zero]
    apply agree J.ResidueField (β.comp l) (β.comp r)
    rw [RingHom.comp_assoc,RingHom.comp_assoc,base]
  obtain ⟨n,hn⟩ := nil
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : Nontrivial T := (Algebra.TensorProduct.lmul' (S := K) k).toRingHom.domain_nontrivial
  have : CharP T p := charP_of_injective_algebraMap (algebraMap k T).injective p
  have zero := pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt (n := n)).le hn
  rw [sub_pow_char_pow,sub_eq_zero,← map_pow,← map_pow] at zero
  obtain ⟨c,hc⟩ := scalar_of_tensor_equal (k := k) (x^(p^n)) zero
  obtain ⟨b,hb⟩ := (iterateFrobeniusEquiv k p n).surjective c
  refine ⟨b,?_⟩
  apply (iterateFrobenius_inj K p n)
  change (algebraMap k K b)^(p^n) = x^(p^n)
  rwa [← map_pow,← iterateFrobeniusEquiv_def,hb]

/-- Two extensions of a field embed into one common field over the base,
without algebraicity or finite-generation hypotheses. -/
theorem common_field_embeddings {k : Type u} {K L : Type v} [Field k] [Field K] [Field L]
    (φ : k →+* K) (π : k →+* L) :
    ∃ (E : Type v) (_ : Field E) (f : K →+* E) (g : L →+* E), f.comp φ = g.comp π := by
  let : Algebra k K := φ.toAlgebra
  let : Algebra k L := π.toAlgebra
  let T := K ⊗[k] L
  have : Nontrivial T := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left k K L π.injective
  obtain ⟨J,prime⟩ := Ideal.exists_maximal (α := T)
  let q := algebraMap T J.ResidueField
  let f := q.comp (Algebra.TensorProduct.includeLeft : K →ₐ[k] T).toRingHom
  let g := q.comp (Algebra.TensorProduct.includeRight : L →ₐ[k] T).toRingHom
  exact ⟨J.ResidueField,inferInstance,f,g,RingHom.ext (fun a => congrArg q (Algebra.TensorProduct.tmul_one_eq_one_tmul a))⟩

end Resolution
