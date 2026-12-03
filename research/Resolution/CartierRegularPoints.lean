import research.Resolution.ConicSurfaceLocalRing
import research.Resolution.ResidualColength

/-! Regularity of a scheme along the regular points of an effective Cartier divisor. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial Scheme.IdealSheafData
universe u v
variable {X : Scheme.{u}}

private theorem cartier_stalk_presentation (J : X.IdealSheafData) (inv : J.IsInvertible)
    (z : J.subscheme) :
    ∃ r ∈ maximalIdeal (X.presheaf.stalk (J.subschemeι z)),
      r ∈ nonZeroDivisors (X.presheaf.stalk (J.subschemeι z)) ∧
        Nonempty ((X.presheaf.stalk (J.subschemeι z) ⧸ Ideal.span {r}) ≃+* J.subscheme.presheaf.stalk z) := by
  obtain ⟨r, reg, gen⟩ := inv.exists_mem_nonZeroDivisors_stalkIdeal_eq_span (J.subschemeι z)
  have ker := (ker_stalkMap_subschemeι J z).trans gen
  have zero : J.subschemeι.stalkMap z r = 0 :=
    (show r ∈ RingHom.ker (J.subschemeι.stalkMap z).hom from ker ▸ Ideal.mem_span_singleton_self r)
  have mem : r ∈ maximalIdeal (X.presheaf.stalk (J.subschemeι z)) := by
    rw [← maximalIdeal_comap (J.subschemeι.stalkMap z).hom, Ideal.mem_comap]
    exact zero ▸ (maximalIdeal _).zero_mem
  exact ⟨r, mem, reg, ⟨(Ideal.quotEquivOfEq gen.symm).trans (J.stalkQuotientEquiv z)⟩⟩

variable [IsLocallyNoetherian X]

/-- At every regular point of an effective Cartier divisor the ambient scheme is regular. -/
theorem regular_stalk_of_regular_cartier_divisor (J : X.IdealSheafData) (inv : J.IsInvertible)
    (z : J.subscheme) [IsRegularLocalRing (J.subscheme.presheaf.stalk z)] :
    IsRegularLocalRing (X.presheaf.stalk (J.subschemeι z)) := by
  obtain ⟨r, mem, reg, ⟨e⟩⟩ := cartier_stalk_presentation J inv z
  have : IsRegularLocalRing (X.presheaf.stalk (J.subschemeι z) ⧸ Ideal.span {r}) :=
    IsRegularLocalRing.of_ringEquiv (R := J.subscheme.presheaf.stalk z) e.symm
  exact regular_local_of_cartier_quotient mem reg

/-- On a Cartier divisor with a nondouble conic chart, a singular ambient stalk must lie
at the rational point cut out by the conic's two derivatives and its equation. -/
theorem singular_center_on_cartier_conic {k : Type v} [Field k] [PerfectField k] {a b c d e f : k}
    (nd : ¬ ∃ j g h i : k, planeConic a b c d e f = C j * (C g + C h * MvPolynomial.X 0 + C i * MvPolynomial.X 1)^2)
    (J : X.IdealSheafData) (inv : J.IsInvertible) (z : J.subscheme)
    (P : Ideal (MvPolynomial (Fin 2) k)) [P.IsPrime] (onConic : planeConic a b c d e f ∈ P)
    (chart : J.subscheme.presheaf.stalk z ≃+* (Localization.AtPrime P ⧸
      Ideal.span {algebraMap _ (Localization.AtPrime P) (planeConic a b c d e f)}))
    (singular : ¬ IsRegularLocalRing (X.presheaf.stalk (J.subschemeι z))) :
    conicSingularIdeal a b c d e f = P ∧ ∃ pt : Fin 2 → k, P = RingHom.ker (eval pt) := by
  obtain ⟨r, mem, reg, ⟨e⟩⟩ := cartier_stalk_presentation J inv z
  exact singular_center_of_conic_cartier_quotient nd P onConic mem reg (e.trans chart) singular

end Resolution.Lipman
