import research.Resolution.FiniteLocalCompletion
import research.Resolution.NormalityOfFlatFrobenius
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.Height
import Mathlib.LinearAlgebra.FreeModule.PID

/-! The free locus of a finite ring map pulls back under completion.
For Frobenius, freeness at a prime implies flatness of the Frobenius of
the local ring, since inverting denominators also inverts their p-th powers. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
open scoped TensorProduct
universe u

/-- The free locus in the source spectrum of a ring homomorphism. -/
def ringHomFreeLocus {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Set (PrimeSpectrum R) :=
  let := f.toAlgebra
  Module.freeLocus R S

/-- Over a principal localization, a finite injective map of domains is locally free. -/
theorem mem_ringHomFreeLocus_of_pid {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    (f : R →+* S) (fin : f.Finite) (inj : Function.Injective f) (q : PrimeSpectrum R)
    [IsPrincipalIdealRing (Localization.AtPrime q.asIdeal)] : q ∈ ringHomFreeLocus f := by
  let := f.toAlgebra
  have : Module.Finite R S := fin
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  change Module.Free (Localization.AtPrime q.asIdeal) (LocalizedModule q.asIdeal.primeCompl S)
  infer_instance

/-- A nonclosed point of a two-dimensional normal local domain has a principal local ring. -/
theorem normal_surface_punctured_pid {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsDomain A] [IsIntegrallyClosed A] (dim : ringKrullDim A = 2)
    (q : Ideal A) [q.IsPrime] (hq : q ≠ maximalIdeal A) : IsPrincipalIdealRing (Localization.AtPrime q) := by
  let L := Localization.AtPrime q
  by_cases hf : IsField L
  · let := hf.toField
    exact inferInstanceAs (IsPrincipalIdealRing L)
  have height : (maximalIdeal A).height = 2 :=
    WithBot.coe_inj.mp ((maximalIdeal_height_eq_ringKrullDim (R := A)).trans dim)
  have qheight : q.height ≤ 1 := (ENat.add_le_add_iff_right (k := 1) ENat.one_ne_top).mp
    ((Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne (le_maximalIdeal (Ideal.IsPrime.ne_top ‹q.IsPrime›)) hq)).trans_eq height)
  have : Ring.KrullDimLE 1 L := Ring.krullDimLE_iff.mpr (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q L]; exact WithBot.coe_le_coe.mpr qheight)
  have : IsIntegrallyClosed L := isIntegrallyClosed_of_isLocalization L q.primeCompl q.primeCompl_le_nonZeroDivisors
  have : Ring.DimensionLEOne L := ⟨fun {I} hI hp =>
    (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹Ring.KrullDimLE 1 L›) I hI hp⟩
  have : IsDedekindRing L := {}
  have : IsDiscreteValuationRing L := ((IsDiscreteValuationRing.TFAE L hf).out 2 0).mp
    (inferInstance : IsDedekindDomain L)
  exact inferInstanceAs (IsPrincipalIdealRing L)

/-- Freeness of a finite local algebra at a point survives completion above that point. -/
theorem completion_mem_ringHomFreeLocus {A S : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing S] (f : A →+* S) (fin : f.Finite) (J : Ideal S)
    (above : (maximalIdeal A).map f ≤ J) (cofinal : ∃ c : ℕ, 0 < c ∧ J^c ≤ (maximalIdeal A).map f)
    (g : AdicCompletion (maximalIdeal A) A →+* AdicCompletion J S)
    (comm : ∀ a, g (algebraMap A _ a) = algebraMap S _ (f a))
    (P : PrimeSpectrum (AdicCompletion (maximalIdeal A) A))
    (free : PrimeSpectrum.comap (algebraMap A _) P ∈ ringHomFreeLocus f) : P ∈ ringHomFreeLocus g := by
  let := f.toAlgebra
  have : Module.Finite A S := fin
  let B := AdicCompletion (maximalIdeal A) A
  let C := AdicCompletion J S
  obtain ⟨E,_,hg⟩ := finite_local_completion_tensor A S J above cofinal
  let e := E.trans (Algebra.TensorProduct.comm A S B).toRingEquiv
  let := g.toAlgebra
  let l : C ≃ₗ[B] B ⊗[A] S :=
    { e.toAddEquiv with
      map_smul' := by
        intro b x
        change e (b • x) = b • e x
        rw [Algebra.smul_def,Algebra.smul_def]
        change e (g b * x) = algebraMap B _ b * e x
        rw [map_mul]
        congr 1
        change (Algebra.TensorProduct.comm A S B) (E (g b)) = _
        rw [hg g comm]
        change (Algebra.TensorProduct.comm A S B) ((1 : S) ⊗ₜ[A] b) = b ⊗ₜ[A] (1 : S)
        rw [Algebra.TensorProduct.comm_tmul] }
  change P ∈ Module.freeLocus B C
  rw [Module.freeLocus_congr l]
  exact Module.comap_freeLocus_le (M := S) free

/-- Compute local freeness using compatible localizations of the source and target. -/
private theorem flat_of_free_at_localization {R S R' S' : Type*} [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra S S'] (f : R →+* S) (g : R' →+* S')
    (P : PrimeSpectrum R) [IsLocalization.AtPrime R' P.asIdeal]
    (loc : IsLocalization (P.asIdeal.primeCompl.map f) S')
    (comm : g.comp (algebraMap R R') = (algebraMap S S').comp f) (free : P ∈ ringHomFreeLocus f) : g.Flat := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := ((algebraMap S S').comp f).toAlgebra
  have : IsScalarTower R S S' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R' S' := IsScalarTower.of_algebraMap_eq' comm.symm
  have : IsLocalization (Algebra.algebraMapSubmonoid S P.asIdeal.primeCompl) S' := loc
  have : Module.Free R' S' := (Module.mem_freeLocus_of_isLocalization P R' S'
    (IsScalarTower.toAlgHom R S S').toLinearMap).mp free
  exact inferInstanceAs (Module.Flat R' S')

/-- Frobenius is flat on the local ring wherever its finite module is locally free. -/
theorem flat_frobenius_at_of_mem_freeLocus (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (P : PrimeSpectrum R) [CharP (Localization.AtPrime P.asIdeal) p]
    (free : P ∈ ringHomFreeLocus (frobenius R p)) : (frobenius (Localization.AtPrime P.asIdeal) p).Flat := by
  let D := P.asIdeal.primeCompl
  let F := frobenius R p
  have loc : IsLocalization (D.map F) (Localization.AtPrime P.asIdeal) := by
    apply (IsLocalization.iff_of_le_of_exists_dvd (D.map F) D ?_ ?_).mpr
    · infer_instance
    · rintro _ ⟨s,hs,rfl⟩
      exact D.pow_mem hs p
    · intro s hs
      exact ⟨s^p,⟨s,hs,rfl⟩,dvd_pow_self _ (Fact.out : p.Prime).ne_zero⟩
  exact flat_of_free_at_localization F _ P loc (RingHom.ext fun x => (map_pow _ x p).symm) free

end Resolution.Lipman
