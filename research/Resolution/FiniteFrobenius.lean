import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.RingHom.Finite

/-! Finiteness of Frobenius on algebras essentially of finite type over a
perfect field. Inverting additional elements introduces no new generators
over the subring of p-th powers. -/

noncomputable section
namespace Resolution.Lipman
universe u v

/-- All local rings essentially of finite type over a perfect field of
positive characteristic are finite over their Frobenius endomorphism. -/
theorem finite_frobenius_of_essFiniteType (k : Type u) (A : Type v) [Field k] [PerfectField k] [CommRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP A p] :
    (frobenius A p).Finite := by
  obtain ⟨s,hs⟩ := (Algebra.essFiniteType_iff k A).mp (inferInstance : Algebra.EssFiniteType k A)
  let F := frobenius A p
  let := F.toAlgebra
  apply RingHom.IsIntegral.to_finite
  · intro a
    change IsIntegral A a
    exact IsIntegral.of_pow (Fact.out : p.Prime).pos (isIntegral_algebraMap (x := a))
  · let D := Algebra.adjoin A (s : Set A)
    have powers (a : A) : a^p ∈ D := D.algebraMap_mem a
    have coeff (c : k) : algebraMap k A c ∈ D := by
      obtain ⟨v,rfl⟩ := (PerfectRing.bijective_frobenius (R := k) (p := p)).surjective c
      simpa only [frobenius_def,map_pow] using powers (algebraMap k A v)
    have contain {a : A} (ha : a ∈ Algebra.adjoin k (s : Set A)) : a ∈ D := by
      induction ha using Algebra.adjoin_induction with
      | mem a h => exact Algebra.subset_adjoin h
      | algebraMap c => exact coeff c
      | add a b _ _ h g => exact D.add_mem h g
      | mul a b _ _ h g => exact D.mul_mem h g
    refine ⟨⟨s,top_unique (fun a _ => ?_)⟩⟩
    obtain ⟨t,ht,⟨v,rfl⟩,prod⟩ := hs a
    have h := D.mul_mem (D.mul_mem (contain prod) (D.pow_mem (contain ht) (p-1))) (powers (↑v⁻¹ : A))
    have eq : a*(v : A)*(v : A)^(p-1)*(↑v⁻¹ : A)^p = a := by
      calc
        _ = a * (((v : A)^(p-1)*(v : A))*(↑v⁻¹ : A)^p) := by ring
        _ = a := by rw [← pow_succ,Nat.sub_add_cancel (Fact.out : p.Prime).one_le,← mul_pow]; simp
    exact eq ▸ h

end Resolution.Lipman
