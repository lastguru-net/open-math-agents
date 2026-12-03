import research.Resolution.FrobeniusFreeLocus
import research.Resolution.FiniteFrobenius
import research.Resolution.NormalSurfaceCompletion
import research.Resolution.RationalDoublePointResolution

/-! Analytic normality of normal surface local rings with finite Frobenius.
Consequently the algebraic rational double point resolution theorem over a
perfect field of positive characteristic requires no analytic hypothesis. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
universe u

private theorem charP_target (R S : Type*) [CommRing R] [CommRing S] [Nontrivial S]
    (f : R →+* S) (p : ℕ) [Fact p.Prime] [CharP R p] : CharP S p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by rw [← map_natCast f, CharP.cast_eq_zero, map_zero])

/-- Every two-dimensional normal Noetherian local domain of prime
characteristic with finite Frobenius has a normal domain completion. -/
theorem normal_surface_completion_of_finite_frobenius (A : Type u) [CommRing A] [IsLocalRing A]
    [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (fin : (frobenius A p).Finite) (dim : ringKrullDim A = 2) :
    let B := AdicCompletion (maximalIdeal A) A
    IsDomain B ∧ IsIntegrallyClosed B := by
  let m := maximalIdeal A
  let B := AdicCompletion m A
  let i := algebraMap A B
  let F := frobenius A p
  let := isNoetherianRing_adicCompletion m
  have : CharP B p := charP_target A B i p
  have above : m.map F ≤ m := (Ideal.map_le_iff_le_comap).mpr fun a ha =>
    m.pow_mem_of_mem ha _ (Fact.out : p.Prime).pos
  have rad : m ≤ (m.map F).radical := fun a ha => ⟨p,Ideal.mem_map_of_mem F ha⟩
  obtain ⟨c,hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (IsNoetherian.noetherian m)
  have cofinal : ∃ n : ℕ, 0 < n ∧ m^n ≤ m.map F :=
    ⟨c+1,Nat.succ_pos _,(Ideal.pow_le_pow_right (Nat.le_succ c)).trans hc⟩
  apply normal_surface_completion_of_punctured_normality A dim
  dsimp only
  intro P hP nclosed
  let x : PrimeSpectrum B := ⟨P,hP⟩
  let q := PrimeSpectrum.comap i x
  have proper : q.asIdeal ≠ m := by
    intro eq
    apply nclosed
    apply le_antisymm (le_maximalIdeal hP.ne_top)
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.map_le_iff_le_comap.mpr eq.ge
  have : IsPrincipalIdealRing (Localization.AtPrime q.asIdeal) :=
    normal_surface_punctured_pid dim q.asIdeal proper
  have source : q ∈ ringHomFreeLocus F := mem_ringHomFreeLocus_of_pid F fin (frobenius_inj A p) q
  have target : x ∈ ringHomFreeLocus (frobenius B p) := completion_mem_ringHomFreeLocus F fin m above
    cofinal (frobenius B p) (fun a => (map_pow i a p).symm) x source
  have : CharP (Localization.AtPrime P) p := charP_target B _ (algebraMap B _) p
  have flat := flat_frobenius_at_of_mem_freeLocus B p x target
  have dom : IsDomain (Localization.AtPrime P) := Singularity.Algebra.isDomain_of_flat_frobenius flat
  exact ⟨dom,Singularity.Algebra.isIntegrallyClosed_of_flat_frobenius flat⟩

/-- Rational surface local rings essentially of finite type over a perfect
field of prime characteristic are analytically normal. -/
theorem rationalSurfaceAnalyticNormality_charP (k : Type u) [Field k] [PerfectField k] (p : ℕ)
    [Fact p.Prime] [CharP k p] : RationalSurfaceAnalyticNormality k := by
  intro A _ _ _ _ _ _ _ dim _
  have : CharP A p := charP_target k A (algebraMap k A) p
  exact normal_surface_completion_of_finite_frobenius A p (finite_frobenius_of_essFiniteType k A p) dim

end Resolution.Lipman

namespace Resolution
open AlgebraicGeometry CategoryTheory
universe u

/-- A variety over a perfect field of positive characteristic whose singular
local rings are algebraic rational surface double points admits a resolution. -/
theorem hasResolution_of_algebraic_rational_double_points_charP (k : Type u) [Field k] [PerfectField k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (models : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → IsAlgebraicRationalDoublePoint (X.presheaf.stalk x)) :
    Scheme.HasResolution s :=
  hasResolution_of_algebraic_rational_double_points k (Lipman.rationalSurfaceAnalyticNormality_charP k p) s models

end Resolution
