import research.Resolution.QuadraticSingularLocus
import research.Resolution.RegularLocalNormality
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-! Regularity lifts from a Cartier divisor. Applied to a conic chart of an
exceptional divisor, this limits the singular points of the ambient surface. -/

noncomputable section
namespace Resolution.Lipman
open Ideal IsLocalRing MvPolynomial
universe u v
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Lifting generators of the maximal ideal from a principal quotient costs at most one generator. -/
private theorem embedding_dimension_le_quotient_add_one {x : R} (hx : x ∈ maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    (maximalIdeal R).spanFinrank ≤ (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by
  classical
  let I := Ideal.span {x}
  let B := R ⧸ I
  let q := Ideal.Quotient.mk I
  choose lift hlift using (Ideal.Quotient.mk_surjective (I := I))
  let s := (maximalIdeal B).generators
  have fg := (maximalIdeal B).fg_of_isNoetherianRing
  have hs : s.Finite := Submodule.FG.finite_generators fg
  have hspan : Ideal.span s = maximalIdeal B := (maximalIdeal B).span_generators
  have image : (Ideal.span (lift '' s)).map q = maximalIdeal B := by
    rw [Ideal.map_span, Set.image_image]
    simpa [q, hlift] using hspan
  have in_max : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr hx
  have hgen : maximalIdeal R = Ideal.span (insert x (lift '' s)) := by
    calc
      maximalIdeal R = ((maximalIdeal R).map q).comap q := (Ideal.comap_map_mk in_max).symm
      _ = (maximalIdeal B).comap q := by
        rw [← Singularity.Algebra.maximalIdeal_quotient_eq_map]
      _ = ((Ideal.span (lift '' s)).map q).comap q := congrArg (Ideal.comap q) image.symm
      _ = Ideal.span (insert x (lift '' s)) := by rw [Ideal.comap_map_quotientMk, Ideal.span_insert]
  rw [hgen]
  apply (Submodule.spanFinrank_span_le_ncard_of_finite ((hs.image lift).insert x)).trans
  exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ((Set.ncard_image_le hs).trans_eq (Submodule.FG.generators_ncard fg)) 1)

/-- A Noetherian local ring is regular if a Cartier divisor through the closed point is regular. -/
theorem regular_local_of_cartier_quotient {x : R} (hx : x ∈ maximalIdeal R)
    (regular : x ∈ nonZeroDivisors R) [IsRegularLocalRing (R ⧸ Ideal.span {x})] :
    IsRegularLocalRing R := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors regular hx,
    ← IsRegularLocalRing.spanFinrank_maximalIdeal]
  exact_mod_cast embedding_dimension_le_quotient_add_one hx

variable {k : Type v} [Field k] [PerfectField k]

/-- At a singular point of a surface whose Cartier divisor is given locally by a nondouble conic,
the corresponding prime in the affine plane equals the unique rational singular center. -/
theorem singular_center_of_conic_cartier_quotient {a b c d e f : k}
    (nd : ¬ ∃ j g h i : k, planeConic a b c d e f = C j*(C g+C h*X 0+C i*X 1)^2)
    (P : Ideal (MvPolynomial (Fin 2) k)) [P.IsPrime] (onConic : planeConic a b c d e f ∈ P)
    {t : R} (through : t ∈ maximalIdeal R) (cartier : t ∈ nonZeroDivisors R)
    (chart : R ⧸ Ideal.span {t} ≃+* (Localization.AtPrime P ⧸
      Ideal.span {algebraMap _ (Localization.AtPrime P) (planeConic a b c d e f)}))
    (singular : ¬ IsRegularLocalRing R) :
    conicSingularIdeal a b c d e f = P ∧ ∃ pt : Fin 2 → k, P = RingHom.ker (eval pt) := by
  apply conic_unique_rational_center_of_local_order_two nd P
  by_contra firstOrder
  have mem : algebraMap _ (Localization.AtPrime P) (planeConic a b c d e f) ∈
      maximalIdeal (Localization.AtPrime P) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
    exact Ideal.mem_map_of_mem _ onConic
  have target : IsRegularLocalRing (Localization.AtPrime P ⧸
      Ideal.span {algebraMap _ (Localization.AtPrime P) (planeConic a b c d e f)}) :=
    (Singularity.Algebra.quotient_span_singleton mem firstOrder).1
  have source : IsRegularLocalRing (R ⧸ Ideal.span {t}) :=
    IsRegularLocalRing.of_ringEquiv
      (R := Localization.AtPrime P ⧸
        Ideal.span {algebraMap _ (Localization.AtPrime P) (planeConic a b c d e f)}) chart.symm
  exact singular (regular_local_of_cartier_quotient through cartier)

end Resolution.Lipman
