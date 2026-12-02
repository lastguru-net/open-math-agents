import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Adjoin.FG

/-! A finite-type extension of Noetherian domains that is algebraic at the
generic point cannot increase Krull dimension. -/

noncomputable section
namespace Resolution.Lipman
open Polynomial
open scoped nonZeroDivisors

/-- Adjoining one algebraic element realizes the subalgebra as a quotient of
a polynomial ring by an ideal containing a nonzero polynomial. -/
private theorem adjoin_algebraic_dimension_le {R B : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing B] [Algebra R B] (x : B) (alg : IsAlgebraic R x) :
    ringKrullDim (Algebra.adjoin R {x}) ≤ ringKrullDim R := by
  obtain ⟨p,np,vanish⟩ := alg
  let f := (aeval (R := R) x).rangeRestrict.toRingHom
  have sur : Function.Surjective f := (aeval (R := R) x).rangeRestrict_surjective
  let J := Ideal.span ({p} : Set R[X])
  have sub : J ≤ RingHom.ker f := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show p ∈ RingHom.ker f from Subtype.ext vanish))
  let g := Ideal.Quotient.lift J f (fun r hr => sub hr)
  have dim := ringKrullDim_le_of_surjective g (Ideal.Quotient.lift_surjective_of_surjective J _ sur)
  have bound := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero np)
  rw [Polynomial.ringKrullDim_of_isNoetherianRing] at bound
  let e := Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval R x)
  apply (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).le.trans
  exact ENat.WithBot.add_le_add_one_right_iff.mp ((add_le_add dim (le_refl 1)).trans bound)

/-- The dimension inequality for a finitely generated domain algebraic over
a Noetherian base domain. No equicharacteristic or catenarity is needed. -/
theorem finite_type_algebraic_dimension_le (R B : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing B] [IsDomain B] [Algebra R B] [Algebra.FiniteType R B]
    (inj : Function.Injective (algebraMap R B)) (alg : ∀ x : B, IsAlgebraic R x) :
    ringKrullDim B ≤ ringKrullDim R := by
  classical
  have finite (S : Finset B) : ringKrullDim (Algebra.adjoin R (S : Set B)) ≤ ringKrullDim R := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty,Algebra.adjoin_empty]
      exact (ringKrullDim_eq_of_ringEquiv (Algebra.botEquivOfInjective inj).toRingEquiv).le
    | insert x S hx ih =>
      let T := Algebra.adjoin R (S : Set B)
      have : IsNoetherianRing T := isNoetherianRing_of_fg (Subalgebra.fg_adjoin_finset _)
      have inT : Function.Injective (algebraMap R T) := fun _ _ e => inj (congrArg Subtype.val e)
      have bound := adjoin_algebraic_dimension_le (R := T) x ((alg x).extendScalars inT)
      rw [Finset.coe_insert,show insert x (S : Set B) = (S : Set B) ∪ {x} by ext; simp,
        Algebra.adjoin_union_eq_adjoin_adjoin]
      exact bound.trans ih
  obtain ⟨S,hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra R B).FG)
  have eq := finite S
  rw [hs] at eq
  exact (ringKrullDim_eq_of_ringEquiv Subalgebra.topEquiv.toRingEquiv).symm.le.trans eq

end Resolution.Lipman
