import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Descend normality from a faithfully flat domain or from a normal
completed local ring. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing

/-- If a faithfully flat extension is a normal domain, normality descends.
A fraction integral over the base acquires a numerator divisible by its
denominator upstairs, and faithful flatness contracts this principal ideal. -/
theorem normal_of_faithfully_flat_domain (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [IsDomain B] [IsIntegrallyClosed B] : IsDomain A ∧ IsIntegrallyClosed A := by
  let i := algebraMap A B
  have inj := FaithfulSMul.algebraMap_injective A B
  let : IsDomain A := inj.isDomain _
  refine ⟨inferInstance,(isIntegrallyClosed_iff (FractionRing A)).mpr ?_⟩
  intro x hx
  let K := FractionRing A
  let L := FractionRing B
  have mono : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A B L]
    exact (IsFractionRing.injective B L).comp inj
  let f : K →ₐ[A] L := IsFractionRing.liftAlgHom (g := Algebra.ofId A L) mono
  obtain ⟨c,hc⟩ := (isIntegrallyClosed_iff L).mp (inferInstance : IsIntegrallyClosed B)
    (IsIntegral.tower_top (A := B) (hx.map f))
  obtain ⟨a,b,hb,rep⟩ := IsFractionRing.div_surjective A x
  have nb : algebraMap A K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have mul : x * algebraMap A K b = algebraMap A K a := (eq_div_iff nb).mp rep.symm
  have upstairs : i a = i b * c := by
    apply IsFractionRing.injective B L
    have hi := congrArg f mul
    rw [map_mul,f.commutes,f.commutes,← hc] at hi
    simpa only [i,map_mul,← IsScalarTower.algebraMap_apply,mul_comm] using hi.symm
  let J : Ideal A := Ideal.span {b}
  have inJB : i a ∈ J.map i := by
    rw [show J = _ from rfl,Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
    exact ⟨c,upstairs⟩
  have inJ := (J.comap_map_eq_self_of_faithfullyFlat (B := B)) ▸
    (show a ∈ (J.map i).comap i from inJB)
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp inJ
  refine ⟨d,(mul_right_cancel₀ nb) ?_⟩
  rw [mul,hd,map_mul,mul_comm]

/-- For a Noetherian local ring an analytically normal domain is a normal
domain before completion as well. -/
theorem normal_of_completed_local_ring (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsDomain (AdicCompletion (maximalIdeal R) R)] [IsIntegrallyClosed (AdicCompletion (maximalIdeal R) R)] :
    IsDomain R ∧ IsIntegrallyClosed R := by
  let B := AdicCompletion (maximalIdeal R) R
  let : Module.FaithfullyFlat R B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact normal_of_faithfully_flat_domain R B

end Resolution.Lipman
