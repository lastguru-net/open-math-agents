import Mathlib.RingTheory.Ideal.UFD
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! Removing the divisorial part of a nonzero ideal in a factorial affine surface. -/
noncomputable section
namespace Resolution.Lipman
open Ideal
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [IsNoetherianRing A]

/-- The gcd of a finite generating set removes precisely the principal
factor needed for the residual ideal to avoid every height-one prime. -/
theorem factor_ideal_avoiding_height_one (I : Ideal A) (nonzero : I ≠ ⊥) :
    ∃ (a : A) (K : Ideal A), a ≠ 0 ∧ K ≠ ⊥ ∧ I = span {a} * K ∧
      ∀ P : Ideal A, P.IsPrime → K ≤ P → 2 ≤ P.height := by
  classical
  let : NormalizedGCDMonoid A := Classical.arbitrary _
  obtain ⟨T,hT⟩ := IsNoetherian.noetherian I
  let a := T.gcd id
  let K := I.colon {a}
  have memK (z : A) : z ∈ K ↔ a*z ∈ I := by simp [K,Submodule.mem_colon,smul_eq_mul,mul_comm]
  have divides : I ≤ span {a} := hT ▸ (span_le.mpr fun z hz => mem_span_singleton.mpr (Finset.gcd_dvd hz))
  have an : a ≠ 0 := fun z => nonzero (le_bot_iff.mp (by simpa [z] using divides))
  have fac : I = span {a} * K := by
    apply le_antisymm
    · apply le_span_singleton_mul_iff.mpr
      intro z hz
      obtain ⟨w,hw⟩ := mem_span_singleton.mp (divides hz)
      exact ⟨w,(memK w).mpr (hw ▸ hz),hw.symm⟩
    · exact span_singleton_mul_le_iff.mpr (fun z hz => (memK z).mp hz)
  have kn : K ≠ ⊥ := fun h => nonzero (by simpa [h] using fac)
  refine ⟨a,K,an,kn,fac,fun P prime inc => ?_⟩
  have pn : P ≠ ⊥ := fun e => kn (le_bot_iff.mp (e ▸ inc))
  have pos : 1 ≤ P.height := Order.one_le_iff_ne_zero.mpr (P.height_eq_zero_iff_eq_bot.not.mpr pn)
  by_contra! low
  have one : P.height = 1 := le_antisymm ((ENat.lt_natCast_add_one_iff (n := 1)).mp low) pos
  obtain ⟨t,gen⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one one).principal
  have all : a*t ∣ a := by
    apply Finset.dvd_gcd
    intro z hz
    obtain ⟨b,hb⟩ : a ∣ z := Finset.gcd_dvd hz
    have inside : z ∈ I := hT ▸ subset_span hz
    have bK := (memK b).mpr (hb ▸ inside)
    obtain ⟨e,he⟩ := mem_span_singleton.mp (gen ▸ inc bK)
    exact ⟨e,by change z = a*t*e; rw [hb,he,mul_assoc]⟩
  obtain ⟨b,hb⟩ := all
  have inv : IsUnit t := isUnit_iff_exists_inv.mpr ⟨b,mul_left_cancel₀ an (show a*(t*b)=a*1 by simpa [mul_assoc] using hb.symm)⟩
  exact prime.ne_top (gen.trans (span_singleton_eq_top.mpr inv))

omit [IsDomain A] [UniqueFactorizationMonoid A] in
/-- A residual ideal with no prime of height below two on an affine
surface is supported at finitely many closed points of height two. -/
theorem finite_support_of_surface_residual (dim : ringKrullDim A ≤ 2) (K : Ideal A)
    (deep : ∀ P : Ideal A, P.IsPrime → K ≤ P → 2 ≤ P.height) :
    (PrimeSpectrum.zeroLocus (K : Set A)).Finite ∧ ∀ x ∈ PrimeSpectrum.zeroLocus (K : Set A),
      x.asIdeal.IsMaximal ∧ x.asIdeal.height = 2 := by
  have bound (P : Ideal A) [P.IsPrime] : P.height ≤ 2 :=
    WithBot.coe_le_coe.mp (P.height_le_ringKrullDim_of_isPrime.trans dim)
  have maximal (P : Ideal A) [pr : P.IsPrime] (inc : K ≤ P) : P.IsMaximal := by
    obtain ⟨M,hm,le⟩ := exists_le_maximal P pr.ne_top
    have := hm.isPrime
    have eq : P = M := by
      by_contra ne
      have bad := (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne le ne)).trans (bound M)
      have good : (2 : ℕ∞)+1 ≤ P.height+1 := add_le_add_left (deep P pr inc) 1
      exact (by decide : ¬ (2 : ℕ∞)+1 ≤ 2) (good.trans bad)
    exact eq ▸ hm
  constructor
  · have inj : Function.Injective (PrimeSpectrum.asIdeal (R := A)) := fun _ _ e => PrimeSpectrum.ext e
    apply ((K.finite_minimalPrimes_of_isNoetherianRing _).preimage inj.injOn).subset
    intro x hx
    obtain ⟨Q,hq,le⟩ := Ideal.exists_minimalPrimes_le (show K ≤ x.asIdeal from hx)
    have := hq.isPrime
    have mq := maximal Q hq.le
    change x.asIdeal ∈ K.minimalPrimes
    exact (mq.eq_of_le x.isPrime.ne_top le) ▸ hq
  · exact fun x hx => ⟨maximal x.asIdeal hx,le_antisymm (bound x.asIdeal) (deep _ x.isPrime hx)⟩

end Resolution.Lipman
