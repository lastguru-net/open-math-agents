import research.Resolution.CompletionOfQuotient
import research.Resolution.FiniteFrobenius
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! A prime polynomial ideal over a perfect field of positive characteristic
extends to a radical ideal in the power series ring at the origin. -/
noncomputable section
namespace Resolution
open MvPowerSeries
universe u v

/-- An injective finite ring map remains injective after completing in
ideals with cofinal powers. -/
theorem injective_finite_completed_map {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R]
    (f : R →+* S) (fin : f.Finite) (inj : Function.Injective f) (I : Ideal R) (J : Ideal S)
    (above : I.map f ≤ J) (c : ℕ) (cofinal : J^c ≤ I.map f) :
    Function.Injective (Lipman.adicCompletionRingHom I J f above) := by
  let := f.toAlgebra
  let : Module.Finite R S := fin
  let g := Algebra.linearMap R S
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := AdicCompletion.mk_surjective I R x
  apply AdicCompletion.map_injective I (f := g) inj
  rw [map_zero,AdicCompletion.map_mk]
  apply AdicCompletion.mk_zero_of
  refine ⟨0,fun n _ => ⟨(c+1)*n,by nlinarith,n,le_rfl,?_⟩⟩
  let N := (c+1)*n
  have eq := congrArg (AdicCompletion.evalₐ J N) hx
  rw [Lipman.evalₐ_adicCompletionRingHom,AdicCompletion.evalₐ_mk,Ideal.quotientMap_mk,map_zero] at eq
  have small : f (a N) ∈ J^N := Ideal.Quotient.eq_zero_iff_mem.mp eq
  have bound : J^N ≤ (I^n).map f := by
    rw [Ideal.map_pow,show N=(c+1)*n from rfl,pow_mul]
    exact Ideal.pow_right_mono ((Ideal.pow_le_pow_right (Nat.le_succ c)).trans cofinal) n
  change f (a N)∈(I^n • ⊤ : Submodule R S)
  rw [Ideal.smul_top_eq_map]
  exact bound small

/-- Completion in any ideal preserves reducedness for an F-finite
Noetherian ring of characteristic p. -/
theorem reduced_completion_of_finite_frobenius (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] (fin : (frobenius R p).Finite) (I : Ideal R) :
    IsReduced (AdicCompletion I R) := by
  let F := frobenius R p
  have above : I.map F ≤ I := Ideal.map_le_iff_le_comap.mpr (fun x hx =>
    I.pow_mem_of_mem hx p (Fact.out : p.Prime).pos)
  have rad : I ≤ (I.map F).radical := fun x hx => ⟨p,Ideal.mem_map_of_mem F hx⟩
  obtain ⟨c,cofinal⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (IsNoetherian.noetherian I)
  have inject := injective_finite_completed_map F fin (frobenius_inj R p) I I above c cofinal
  apply (isReduced_iff_pow_one_lt p (Fact.out : p.Prime).one_lt).mpr
  intro x zero
  apply inject
  rw [map_zero]
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [Lipman.evalₐ_adicCompletionRingHom,map_zero]
  have z := congrArg (AdicCompletion.evalₐ I n) zero
  rw [map_pow,map_zero] at z
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← ha,Ideal.quotientMap_mk]
  simpa only [F,frobenius_def,map_pow,ha] using z

/-- Even when the algebraic germ splits into several formal branches,
extension of its prime ideal to the completed polynomial ring is reduced. -/
theorem polynomial_prime_formally_radical {σ : Type v} {k : Type u} [Field k] [PerfectField k] [Fintype σ]
    (p : ℕ) [Fact p.Prime] [CharP k p] (J : Ideal (MvPolynomial σ k)) [J.IsPrime] :
    (J.map (algebraMap (MvPolynomial σ k) (MvPowerSeries σ k))).IsRadical := by
  let R := MvPolynomial σ k
  let S := MvPowerSeries σ k
  let m := MvPolynomial.idealOfVars σ k
  let E := MvPowerSeries.toAdicCompletionAlgEquiv σ k
  have im : (J.map (algebraMap R S)).map E.toRingHom=J.map (algebraMap R (AdicCompletion m R)) := by
    rw [Ideal.map_map]
    exact congrArg J.map (RingHom.ext fun x => E.commutes x)
  let A := R ⧸ J
  let : CharP A p := charP_of_injective_ringHom (algebraMap k A).injective p
  let C := AdicCompletion (m.map (Ideal.Quotient.mk J)) A
  let : IsReduced C := reduced_completion_of_finite_frobenius A p (Lipman.finite_frobenius_of_essFiniteType k A p) _
  let eq := (Ideal.quotientEquiv _ _ E.toRingEquiv im.symm).trans (Lipman.adicCompletionQuotientRingEquiv m J)
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr (isReduced_of_injective eq eq.injective)

end Resolution
