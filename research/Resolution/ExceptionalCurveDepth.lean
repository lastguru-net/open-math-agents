import research.Resolution.ExceptionalFiberDimension
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.KrullDimension.Regular

/-! The depth-one condition for exceptional Cartier curves on normal surfaces.
Every one-dimensional local ring of the divisor has a nonzerodivisor in its
maximal ideal, including for nonreduced divisors. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing Scheme.IdealSheafData
universe u

private theorem regular_element_of_principal_quotient {R T : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsNoetherianRing R] [IsLocalRing R] [CommRing T] [IsNoetherianRing T] [IsLocalRing T]
    (f : R →+* T) [IsLocalHom f] (sur : Function.Surjective f) (r : R) (reg : r ∈ nonZeroDivisors R)
    (ker : RingHom.ker f = Ideal.span {r}) (dim : ringKrullDim T = 1) :
    ∃ t ∈ maximalIdeal T, t ∈ nonZeroDivisors T := by
  let e := (Ideal.quotEquivOfEq ker.symm).trans (RingHom.quotientKerEquivOfSurjective sur)
  have fr : f r = 0 := (show r ∈ RingHom.ker f from ker ▸ Ideal.mem_span_singleton_self r)
  have mr : r ∈ maximalIdeal R := by
    rw [← maximalIdeal_comap f,Ideal.mem_comap,fr]
    exact (maximalIdeal T).zero_mem
  have two : (maximalIdeal R).height = 2 := by
    have H := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors reg mr
    rw [ringKrullDim_eq_of_ringEquiv e,dim,← maximalIdeal_height_eq_ringKrullDim] at H
    exact WithBot.coe_injective (show (((maximalIdeal R).height : ℕ∞) : WithBot ℕ∞) = ↑(2 : ℕ∞) from H.symm)
  by_contra miss
  have dis : Disjoint (maximalIdeal T : Set T) (nonZeroDivisors T : Set T) :=
    Set.disjoint_left.mpr fun ⦃t⦄ ht nz => miss ⟨t,ht,nz⟩
  obtain ⟨b,hb,nb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.bot_lt_annihilator_of_disjoint_nonZeroDivisors dis).ne'
  obtain ⟨s,rfl⟩ := sur b
  have all (t : R) (ht : t ∈ maximalIdeal R) : r ∣ s*t := by
    apply Ideal.mem_span_singleton.mp
    rw [← ker,RingHom.mem_ker,map_mul]
    have ft : f t ∈ maximalIdeal T := (show t ∈ (maximalIdeal T).comap f from (maximalIdeal_comap f).symm ▸ ht)
    exact (Submodule.mem_annihilator.mp hb) (f t) ft
  have eq := principal_saturated_at_closedPoint two (nonZeroDivisors.ne_zero reg) mr all
  exact nb (show s ∈ RingHom.ker f from ker ▸ Ideal.mem_span_singleton.mpr eq)

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- At each one-dimensional stalk of an effective Cartier divisor on a
normal locally Noetherian integral scheme the maximal ideal contains a
nonzerodivisor. In dimension one this is the Cohen-Macaulay condition. -/
theorem cartier_curve_stalk_regular_element (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (J : X.IdealSheafData) (inv : J.IsInvertible) (z : J.subscheme)
    (dim : ringKrullDim (J.subscheme.presheaf.stalk z) = 1) :
    ∃ t ∈ maximalIdeal (J.subscheme.presheaf.stalk z), t ∈ nonZeroDivisors (J.subscheme.presheaf.stalk z) := by
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  have : IsIntegrallyClosed (X.presheaf.stalk (J.subschemeι z)) := normal _
  obtain ⟨r,reg,gen⟩ := inv.exists_mem_nonZeroDivisors_stalkIdeal_eq_span (J.subschemeι z)
  exact regular_element_of_principal_quotient (J.subschemeι.stalkMap z).hom (J.subschemeι.stalkMap_surjective z)
    r reg ((ker_stalkMap_subschemeι J z).trans gen) dim

end Resolution.Lipman
