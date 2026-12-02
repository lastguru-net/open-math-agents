import research.Resolution.RegularLocalNormality
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! Removing the principal factor of an ideal in a two-dimensional
regular local ring. Only the closed point can support the remaining ideal. -/
noncomputable section
namespace Resolution.Lipman
open IsLocalRing Ideal
universe u
variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

/-- A nonmaximal prime of a two-dimensional regular local ring is principal.
Reduce modulo a parameter outside the prime; the resulting ring is a PID.
A lifted generator suffices by Nakayama's lemma. -/
theorem nonmaximal_surface_prime_principal (dim : ringKrullDim A = 2) (P : Ideal A)
    [prime : P.IsPrime] (nonmax : P ≠ maximalIdeal A) : P.IsPrincipal := by
  let m := maximalIdeal A
  have sq : m ^ 2 < m := maximalIdeal_sq_lt_of_ringKrullDim_ne_zero (by rw [dim]; decide)
  have pm : P < m := lt_of_le_of_ne (le_maximalIdeal prime.ne_top) nonmax
  have avoid : ¬ (m : Set A) ⊆ (m ^ 2 : Ideal A) ∪ (P : Set A) := fun h =>
    (Ideal.subset_union.mp h).elim sq.not_ge pm.not_ge
  obtain ⟨t,tm,out⟩ := Set.not_subset.mp avoid
  let D := Ideal.span {t}
  let B := A ⧸ D
  let f := Ideal.Quotient.mk D
  have tp : t ∉ P := fun h => out (Or.inr h)
  obtain ⟨reg,eqdim⟩ := Singularity.Algebra.quotient_span_singleton tm (fun h => out (Or.inl h))
  have : IsRegularLocalRing B := reg
  have : IsDomain B := Singularity.Algebra.isDomain_of_isRegularLocalRing B
  have : IsIntegrallyClosed B := Singularity.Algebra.isIntegrallyClosed_of_isRegularLocalRing B
  obtain ⟨n,hn⟩ := Singularity.Algebra.exists_ringKrullDim_eq_natCast B
  change ringKrullDim B + 1 = ringKrullDim A at eqdim
  rw [hn,dim] at eqdim
  have hn' : n + 1 = 2 := by exact_mod_cast eqdim
  have d1 : ringKrullDim B = 1 := by rw [hn,show n = 1 by omega]; rfl
  have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr d1.le
  have : Ring.DimensionLEOne B := ⟨fun {J} hJ hp =>
    (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹Ring.KrullDimLE 1 B›) J hJ hp⟩
  have : IsDedekindRing B := {}
  obtain ⟨b,gen⟩ := Submodule.IsPrincipal.principal (P.map f)
  have bmem : b ∈ P.map f := gen ▸ Ideal.mem_span_singleton_self b
  obtain ⟨a,ap,fa⟩ := (Ideal.mem_map_iff_of_surjective f Ideal.Quotient.mk_surjective).mp bmem
  let J := Ideal.span {a}
  refine ⟨a,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem P).mpr ap)⟩
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := D) (IsNoetherian.noetherian P)
    (((Ideal.span_singleton_le_iff_mem m).mpr tm).trans (maximalIdeal_le_jacobson _))
  intro z zp
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (gen ▸ Ideal.mem_map_of_mem f zp)
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective v
  have eq : f z = f (a*r) := by rw [map_mul,fa,show f r = v from hr]; exact hv
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
  have prod : t * w ∈ P := hw ▸ P.sub_mem zp (P.mul_mem_right r ap)
  have wp := (prime.mem_or_mem prod).resolve_left tp
  have ar : a*r ∈ J := Ideal.mem_span_singleton.mpr ⟨r,rfl⟩
  have diff : z-a*r ∈ D*P := Ideal.mem_span_singleton_mul.mpr ⟨w,wp,hw.symm⟩
  exact (sub_add_cancel z (a*r)) ▸ (J ⊔ D*P).add_mem (Ideal.mem_sup_right diff) (Ideal.mem_sup_left ar)

/-- Write a nonzero ideal as a nonzero principal ideal times an ideal
containing a power of the maximal ideal. This includes the unit residual. -/
theorem factor_ideal_on_regular_local_surface (dim : ringKrullDim A = 2) (I : Ideal A) :
    I ≠ ⊥ → ∃ (a : A) (K : Ideal A) (n : ℕ), a ≠ 0 ∧ maximalIdeal A ^ n ≤ K ∧ I = Ideal.span {a} * K := by
  classical
  have := Singularity.Algebra.isDomain_of_isRegularLocalRing A
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    intro nz
    by_cases rad : maximalIdeal A ≤ Ideal.radical I
    · obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (IsNoetherian.noetherian _)
      exact ⟨1,I,n,one_ne_zero,hn,by simp⟩
    · have ex : ∃ P : Ideal A, I ≤ P ∧ P.IsPrime ∧ P ≠ maximalIdeal A := by
        by_contra! bad
        apply rad
        rw [Ideal.radical_eq_sInf]
        exact le_sInf (fun P ⟨inc,pr⟩ => (bad P inc pr).ge)
      obtain ⟨P,inc,prime,ne⟩ := ex
      have := nonmaximal_surface_prime_principal dim P ne
      obtain ⟨t,ht⟩ := Submodule.IsPrincipal.principal P
      let D := Ideal.span {t}
      let J := I.colon {t}
      have memJ (z : A) : z ∈ J ↔ t*z ∈ I := by simp [J,Submodule.mem_colon,smul_eq_mul,mul_comm]
      have fac : I = D * J := by
        apply le_antisymm
        · apply Ideal.le_span_singleton_mul_iff.mpr
          intro z hz
          obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (ht ▸ inc hz)
          exact ⟨w,(memJ w).mpr (hw ▸ hz),hw.symm⟩
        · exact Ideal.span_singleton_mul_le_iff.mpr (fun z hz => (memJ z).mp hz)
      have tn : t ≠ 0 := fun h => nz (le_bot_iff.mp (by simpa [h] using (show I ≤ Ideal.span {t} from inc.trans ht.le)))
      have dj : D ≤ (⊥ : Ideal A).jacobson := (show D = P from ht.symm).le.trans
        ((le_maximalIdeal prime.ne_top).trans (maximalIdeal_le_jacobson _))
      have lt : I < J := lt_of_le_of_ne (fac ▸ Ideal.mul_le_right) (by
        intro eq
        have le : I ≤ D • I := by change I ≤ D * I; rw [eq] at fac ⊢; exact fac.le
        exact nz (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot D I (IsNoetherian.noetherian I) le dj))
      have jn : J ≠ ⊥ := fun h => nz (le_bot_iff.mp (h ▸ lt.le))
      obtain ⟨b,K,n,bn,bound,remfactor⟩ := ih J lt jn
      refine ⟨t*b,K,n,mul_ne_zero tn bn,bound,?_⟩
      rw [fac,remfactor,← mul_assoc,Ideal.span_singleton_mul_span_singleton]

end Resolution.Lipman
