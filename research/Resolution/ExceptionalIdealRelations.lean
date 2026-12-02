import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Operations

/-! Relations between generators of a projective ideal, with the power of the
ideal in the coefficients tracked as in Stacks 54.9.3. -/

noncomputable section
namespace Resolution.Lipman
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
open BigOperators

/-- Every linear functional on an ideal lowers its power filtration by at most one. -/
theorem linearForm_mem_pow (I : Ideal R) (l : I →ₗ[R] R) (n : ℕ) (x : I) (hx : x.val ∈ I^(n+1)) :
    l x ∈ I^n := by
  rw [pow_succ] at hx
  let P (a : R) := ∃ h : a ∈ I, l ⟨a,h⟩ ∈ I^n
  have H : P x.val := by
    apply Submodule.mul_induction_on (C := P) hx
    · intro a ha b hb
      refine ⟨I.mul_mem_left a hb,?_⟩
      change l (a • (⟨b,hb⟩ : I)) ∈ I^n
      rw [map_smul,smul_eq_mul]
      exact (I^n).mul_mem_right _ ha
    · rintro a b ⟨ha,la⟩ ⟨hb,lb⟩
      refine ⟨I.add_mem ha hb,?_⟩
      change l ((⟨a,ha⟩ : I) + ⟨b,hb⟩) ∈ I^n
      rw [map_add]
      exact (I^n).add_mem la lb
  exact H.choose_spec

/-- The relations among finite generators of a projective ideal with entries in
its (n+1)st power are sums of Koszul relations with coefficients in its nth power. -/
theorem relations_of_projective_ideal (I : Ideal R) [Module.Projective R I] (x : ι → I)
    (gen : Ideal.span (Set.range (fun i => (x i : R))) = I) (n : ℕ) (d : ι → R)
    (inPow : ∀ i, d i ∈ I^(n+1)) (rel : ∑ i, (x i : R) * d i = 0) :
    ∃ z : ι → ι → R, (∀ i j, z i j ∈ I^n) ∧ ∀ i, d i = ∑ j, (z i j - z j i) * x j := by
  classical
  let m := Fintype.linearCombination R x
  have onto : Function.Surjective m := by
    intro a
    have mem : (a : R) ∈ Ideal.span (Set.range fun i => (x i : R)) := by rw [gen]; exact a.property
    obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp mem
    refine ⟨v,Subtype.ext ?_⟩
    simpa [m,Fintype.linearCombination_apply,smul_eq_mul] using hv
  obtain ⟨s,hs⟩ := Module.projective_lifting_property m LinearMap.id onto
  let t (i : ι) : I := ⟨d i,(Ideal.pow_le_self (Nat.succ_ne_zero n)) (inPow i)⟩
  let z (i j : ι) := s (t i) j
  refine ⟨z,fun i j => linearForm_mem_pow I ((LinearMap.proj j).comp s) n (t i) (inPow i),?_⟩
  intro i
  have first : ∑ j, z i j * (x j : R) = d i := by
    have e := congrArg Subtype.val (LinearMap.congr_fun hs (t i))
    simpa [m,Fintype.linearCombination_apply,z,t,smul_eq_mul] using e
  have zero : ∑ j, (x j : R) • t j = 0 := by
    apply Subtype.ext
    simpa [t,smul_eq_mul] using rel
  have second : ∑ j, z j i * (x j : R) = 0 := by
    have e := congrArg (fun y : I => s y i) zero
    simpa [z,Finset.sum_apply,mul_comm] using e
  simp_rw [sub_mul,Finset.sum_sub_distrib,first,second,sub_zero]

end Resolution.Lipman
