import research.Resolution.ProductHypersurface
import research.Resolution.AffineConicSingularCenter
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-! Regularity of xy = f over a regular domain with regular divisor f = 0. -/

noncomputable section
namespace Resolution.ProductHypersurface
open IsLocalRing
open scoped Polynomial
universe u

private theorem regular_localization {R : Type u} [CommRing R] [IsRegularRing R] (M : Submonoid R) :
    IsRegularRing (Localization M) := by
  have := IsLocalization.isNoetherianRing M (Localization M) (inferInstance : IsNoetherianRing R)
  apply isRegularRing_iff.mpr
  intro P hp
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M P).toRingEquiv

/-- Every local ring along a regular effective Cartier divisor is regular. -/
theorem regular_at_cartier_divisor {A : Type u} [CommRing A] [IsNoetherianRing A]
    (t : A) (regular : t ∈ nonZeroDivisors A) [IsRegularRing (A ⧸ Ideal.span {t})]
    (P : Ideal A) [P.IsPrime] (inside : t ∈ P) : IsRegularLocalRing (Localization.AtPrime P) := by
  let Q := P.map (Ideal.Quotient.mk (Ideal.span {t}))
  have le := (Ideal.span_singleton_le_iff_mem P).mpr inside
  have : Q.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime le
  have eq := Ideal.comap_map_mk le
  have E (p : Ideal A) [p.IsPrime] (hp : p = Q.comap (Ideal.Quotient.mk _)) :
      (Localization.AtPrime p ⧸ Ideal.span {algebraMap A (Localization.AtPrime p) t}) ≃+* Localization.AtPrime Q := by
    subst p
    exact Lipman.hypersurfaceLocalEquiv t Q
  let L := Localization.AtPrime P
  have : IsRegularLocalRing (L ⧸ Ideal.span {algebraMap A L t}) := IsRegularLocalRing.of_ringEquiv (E P eq.symm).symm
  apply Lipman.regular_local_of_cartier_quotient (x := algebraMap A L t)
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L]
    exact Ideal.mem_map_of_mem _ inside
  · exact IsLocalization.nonZeroDivisors_le_comap P.primeCompl L regular

/-- If the principal open and its complementary Cartier divisor are
regular, all the local rings of a Noetherian domain are regular. -/
theorem regular_of_divisor_and_complement {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (t : A) (nt : t ≠ 0) [IsRegularRing (A ⧸ Ideal.span {t})] [IsRegularRing (Localization.Away t)] :
    IsRegularRing A := by
  apply isRegularRing_iff.mpr
  intro P prime
  by_cases inside : t ∈ P
  · exact regular_at_cartier_divisor t (mem_nonZeroDivisors_of_ne_zero nt) P inside
  · let S := Localization.Away t
    let M := Submonoid.powers t
    let Q := P.map (algebraMap A S)
    have disj : Disjoint (M : Set A) (P : Set A) := (Ideal.disjoint_powers_iff_notMem_of_isPrime t).mpr inside
    have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S P prime disj
    have eq := IsLocalization.under_map_of_isPrime_disjoint M S prime disj
    have H (p : Ideal A) [p.IsPrime] (hp : p = Q.comap (algebraMap A S)) : IsRegularLocalRing (Localization.AtPrime p) := by
      subst p
      exact IsRegularLocalRing.of_ringEquiv (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M Q).toRingEquiv.symm
    exact H P eq.symm

/-- The suspension xy = f is regular whenever the base and f = 0 are regular. -/
theorem isRegularRing {R : Type u} [CommRing R] [IsDomain R] [IsRegularRing R] (f : R)
    (nf : f ≠ 0) [IsRegularRing (R ⧸ Ideal.span {f})] : IsRegularRing (Ring f) := by
  have := isDomain f nf
  have := regular_localization (Submonoid.powers (Polynomial.X : R[X]))
  have := IsRegularRing.of_ringEquiv (puncturedEquiv f).symm
  have : IsRegularRing (Ring f ⧸ Ideal.span {x f}) := IsRegularRing.of_ringEquiv (R := (R ⧸ Ideal.span {f})[X]) (divisorEquiv f).symm
  exact regular_of_divisor_and_complement (x f) (nonZeroDivisors.ne_zero (x_regular f nf))

end Resolution.ProductHypersurface
