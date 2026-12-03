/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
import research.Resolution.CompletionQuotients
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.TensorProduct.Maps

/-! Completing at a residue point after a finite separable extension of the
coefficient field. The approximation by powers of the maximal ideal is from
resolutionorg/hironaka, commit 29f3df958d023a944de44adcca91a18e5dabec88,
Hironaka/Algebra/Local/CompletionEtale. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
open scoped TensorProduct
section Approximation
variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (φ : R →+* S) [IsLocalHom φ]

omit [IsLocalHom φ] in
/-- `𝔪_S^n = 𝔪_R^n S` when `𝔪_S = 𝔪_R S`. -/
private theorem map_maximalIdeal_pow_of_map_maximalIdeal
    (hm : (maximalIdeal R).map φ = maximalIdeal S) (n : ℕ) :
    (maximalIdeal R ^ n).map φ = maximalIdeal S ^ n := by
  rw [Ideal.map_pow, hm]

/-- Trivial residue field extension: every element of `S` is congruent to an element of `φ(R)`
modulo `𝔪_S`. -/
private theorem exists_sub_mem_maximalIdeal_of_surjective
    (hres : Function.Surjective (ResidueField.map φ)) (s : S) :
    ∃ r, s - φ r ∈ maximalIdeal S := by
  obtain ⟨x, hx⟩ := hres (residue S s)
  obtain ⟨r, rfl⟩ := residue_surjective x
  rw [ResidueField.map_residue] at hx
  exact ⟨r, Ideal.Quotient.eq.mp hx.symm⟩

/-- The graded step of the surjectivity of the level maps: an element of `𝔪_S^n = 𝔪_R^n S` is
congruent modulo `𝔪_S^(n+1)` to the image of an element of `𝔪_R^n`. -/
private theorem exists_mem_sub_mem_maximalIdeal_pow_succ
    (hm : (maximalIdeal R).map φ = maximalIdeal S)
    (hres : Function.Surjective (ResidueField.map φ)) (n : ℕ) {m : S}
    (hmem : m ∈ maximalIdeal S ^ n) :
    ∃ r ∈ maximalIdeal R ^ n, m - φ r ∈ maximalIdeal S ^ (n + 1) := by
  rw [← map_maximalIdeal_pow_of_map_maximalIdeal φ hm n] at hmem
  refine Submodule.span_induction (p := fun m _ => ∃ r ∈ maximalIdeal R ^ n,
    m - φ r ∈ maximalIdeal S ^ (n + 1)) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simp⟩
  · exact ⟨0, Ideal.zero_mem _, by simp⟩
  · rintro x y _ _ ⟨r, hr, hx⟩ ⟨r', hr', hy⟩
    refine ⟨r + r', Ideal.add_mem _ hr hr', ?_⟩
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hx hy
  · rintro s x hxs ⟨r, hr, hx⟩
    have hxm : x ∈ maximalIdeal S ^ n := by
      rw [← map_maximalIdeal_pow_of_map_maximalIdeal φ hm n]
      exact hxs
    obtain ⟨t, ht⟩ := exists_sub_mem_maximalIdeal_of_surjective φ hres s
    refine ⟨t * r, Ideal.mul_mem_left _ t hr, ?_⟩
    have h1 : (s - φ t) * x ∈ maximalIdeal S ^ (n + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul ht hxm
    have h2 : φ t * (x - φ r) ∈ maximalIdeal S ^ (n + 1) := Ideal.mul_mem_left _ _ hx
    have : s • x - φ (t * r) = (s - φ t) * x + φ t * (x - φ r) := by
      rw [smul_eq_mul, map_mul]; ring
    rw [this]
    exact Ideal.add_mem _ h1 h2

/-- `S = φ(R) + 𝔪_S^n` for every `n`. -/
private theorem exists_sub_mem_maximalIdeal_pow (hm : (maximalIdeal R).map φ = maximalIdeal S)
    (hres : Function.Surjective (ResidueField.map φ)) (n : ℕ) (s : S) :
    ∃ r, s - φ r ∈ maximalIdeal S ^ n := by
  induction n generalizing s with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih s
    obtain ⟨r', -, hr'⟩ := exists_mem_sub_mem_maximalIdeal_pow_succ φ hm hres n hr
    exact ⟨r + r', by rwa [map_add, ← sub_sub]⟩

end Approximation

/-- A flat local map inducing an isomorphism of residue fields and extending
the maximal ideal to the maximal ideal induces an isomorphism of completions. -/
theorem completion_equiv_of_flat_residue {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [Module.Flat A B] [IsLocalHom (algebraMap A B)]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (res : Function.Surjective (ResidueField.map (algebraMap A B))) :
    ∃ E : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B,
      ∀ a, E (AdicCompletion.of _ A a) = AdicCompletion.of _ B (algebraMap A B a) := by
  let : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  apply completion_equiv_of_approximation _ _ (algebraMap A B) _ (exists_sub_mem_maximalIdeal_pow _ hm res)
  intro n x
  rw [← map_maximalIdeal_pow_of_map_maximalIdeal _ hm]
  change x ∈ ((maximalIdeal A ^ n).map (algebraMap A B)).comap (algebraMap A B) ↔ _
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat]

/-- The completed stalks at a closed point and a residue-valued lift of that
point to an essentially étale algebra are isomorphic. -/
theorem completion_at_residue_point (A T : Type*) [CommRing A] [CommRing T] [Algebra A T]
    [Module.Flat A T] [Algebra.EssFiniteType A T] [Algebra.FormallyUnramified A T]
    (p : Ideal A) [p.IsMaximal] (v : T →ₐ[A] p.ResidueField) :
    let q := RingHom.ker v.toRingHom
    ∃ hq : q.IsMaximal, letI := hq.isPrime
      q.comap (algebraMap A T) = p ∧
      ∃ E : AdicCompletion (R := Localization.AtPrime p) (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) ≃+*
        AdicCompletion (R := Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q),
        ∀ a : A, E (AdicCompletion.of _ _ (algebraMap A (Localization.AtPrime p) a)) =
          AdicCompletion.of _ _ (algebraMap T (Localization.AtPrime q) (algebraMap A T a)) := by
  let q := RingHom.ker v.toRingHom
  have onto : Function.Surjective v := by
    intro b
    obtain ⟨a,rfl⟩ := p.algebraMap_residueField_surjective b
    exact ⟨algebraMap A T a,v.commutes a⟩
  let hq : q.IsMaximal := RingHom.ker_isMaximal_of_surjective v onto
  let : q.IsPrime := hq.isPrime
  have under : q.comap (algebraMap A T) = p := by
    ext a
    change v (algebraMap A T a) = 0 ↔ _
    rw [v.commutes,Ideal.algebraMap_residueField_eq_zero]
  let : q.LiesOver p := ⟨under.symm⟩
  let R := Localization.AtPrime p
  let S := Localization.AtPrime q
  let : Algebra R S := Localization.AtPrime.algebraOfLiesOver p q
  let j := algebraMap R S
  have same : Function.Surjective (ResidueField.map j) := by
    intro b
    obtain ⟨x,hx⟩ := q.algebraMap_residueField_surjective b
    obtain ⟨a,ha⟩ := p.algebraMap_residueField_surjective (v x)
    refine ⟨residue R (algebraMap A R a),?_⟩
    rw [ResidueField.map_residue,← hx]
    have comp : residue S (j (algebraMap A R a)) = algebraMap T q.ResidueField (algebraMap A T a) := by
      change residue S (algebraMap R S (algebraMap A R a)) = _
      rw [← IsScalarTower.algebraMap_apply A R S,IsScalarTower.algebraMap_apply A T S]
      rfl
    rw [comp,← sub_eq_zero,← map_sub,Ideal.algebraMap_residueField_eq_zero]
    apply RingHom.mem_ker.mpr
    change v (algebraMap A T a - x) = 0
    rw [map_sub,v.commutes,ha,sub_self]
  let : Algebra.EssFiniteType R S := Algebra.EssFiniteType.of_comp A R S
  let : Algebra.FormallyUnramified R S := Algebra.FormallyUnramified.of_restrictScalars A R S
  obtain ⟨E,hE⟩ := completion_equiv_of_flat_residue (A := R) (B := S)
    (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)) same
  refine ⟨hq,under,E,fun a => ?_⟩
  rw [hE,← IsScalarTower.algebraMap_apply A R S,IsScalarTower.algebraMap_apply A T S]

/-- After extending scalars to the finite separable residue field of a
closed point, the rational point defined by residue evaluation has the
same completed stalk as the original one. -/
theorem completion_after_residue_field_extension (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    (p : Ideal A) [p.IsMaximal] [FiniteDimensional k p.ResidueField] [Algebra.IsSeparable k p.ResidueField] :
    let K := p.ResidueField
    let T := A ⊗[k] K
    ∃ (v : T →ₐ[A] K), (∀ (a : A) (b : K), v (a ⊗ₜ[k] b) = algebraMap A K a * b) ∧
      ∃ hp : (RingHom.ker v.toRingHom).IsMaximal, letI := hp.isPrime
        (RingHom.ker v.toRingHom).comap (algebraMap A T) = p ∧
        ∃ E : AdicCompletion (R := Localization.AtPrime p) (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) ≃+*
          AdicCompletion (R := Localization.AtPrime (RingHom.ker v.toRingHom))
            (maximalIdeal (Localization.AtPrime (RingHom.ker v.toRingHom))) (Localization.AtPrime (RingHom.ker v.toRingHom)),
          ∀ a : A, E (AdicCompletion.of _ _ (algebraMap A (Localization.AtPrime p) a)) =
            AdicCompletion.of _ _ (algebraMap T (Localization.AtPrime _) (algebraMap A T a)) := by
  let K := p.ResidueField
  let T := A ⊗[k] K
  let v : T →ₐ[A] K := Algebra.TensorProduct.lift (Algebra.ofId A K) (AlgHom.id k K) (fun _ _ => Commute.all _ _)
  let : Algebra.FormallyUnramified k K := Algebra.FormallyUnramified.of_isSeparable k K
  exact ⟨v,fun _ _ => rfl,completion_at_residue_point A T p v⟩

end Resolution.Lipman
