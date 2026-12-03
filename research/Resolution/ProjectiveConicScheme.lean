import research.Resolution.ConicFieldDescent
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Localization.FractionRing

/-! The Jacobian locus of a nondouble plane conic in the projective spectrum.
Every homogeneous prime in this locus is the ideal of the same rational point. -/

noncomputable section
namespace Resolution.Lipman
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u v
variable {k : Type u} [Field k] {L : Type v} [Field L]

private theorem homogeneous_eval_scaled {n : ℕ} {F : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous n) (ρ : k →+* L) (t : L) (w : Fin 3 → k) :
    eval₂Hom ρ (fun i => t * ρ (w i)) F = t^n * ρ (eval w F) := by
  classical
  rw [coe_eval₂Hom, eval₂_eq', eval_eq', map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have degree : ∑ i, d i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hF (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow]
  rw [← degree]
  ring

namespace TernaryConicCoefficients
variable (q : TernaryConicCoefficients k)

/-- The homogeneous polynomial defining the projective conic. -/
def equation : MvPolynomial (Fin 3) k :=
  C q.xx*X 0^2 + C q.xy*X 0*X 1 + C q.xz*X 0*X 2 +
    C q.yy*X 1^2 + C q.yz*X 1*X 2 + C q.zz*X 2^2

private def gradient : Fin 3 → MvPolynomial (Fin 3) k :=
  ![C (2*q.xx)*X 0 + C q.xy*X 1 + C q.xz*X 2,
    C q.xy*X 0 + C (2*q.yy)*X 1 + C q.yz*X 2,
    C q.xz*X 0 + C q.yz*X 1 + C (2*q.zz)*X 2]

private theorem pderiv_equation (i : Fin 3) : pderiv i q.equation = q.gradient i := by
  fin_cases i <;> simp [equation, gradient, pderiv_X, map_ofNat] <;> ring

/-- The projective conic and its three homogeneous partial derivatives. -/
def jacobianIdeal : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span (insert q.equation (Set.range fun i => pderiv i q.equation))

private theorem image_vector_mem_radical (φ : MvPolynomial (Fin 3) k →+* L)
    (sing : q.jacobianIdeal ≤ RingHom.ker φ) :
    (fun i => φ (X i)) ∈ (q.map (φ.comp C)).form.radical := by
  have zero : φ q.equation = 0 := sing (Ideal.subset_span (Set.mem_insert _ _))
  have deriv (i : Fin 3) : φ (q.gradient i) = 0 := by
    rw [← pderiv_equation]
    exact sing (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
  have d0 := deriv 0
  have d1 := deriv 1
  have d2 := deriv 2
  simp [equation] at zero
  simp [gradient, map_ofNat] at d0 d1 d2
  apply QuadraticMap.mem_radical_iff'.mpr
  constructor
  · simp only [form, map, ternaryConic_apply, RingHom.comp_apply]
    linear_combination zero
  · intro w
    simp only [form, map, ternaryConic_apply, RingHom.comp_apply, Pi.add_apply]
    linear_combination zero + w 0*d0 + w 1*d1 + w 2*d2

/-- A projective prime of the singular locus is determined on every homogeneous
polynomial by evaluation at a nonzero singular vector over the ground field. -/
theorem projective_singular_prime_is_rational [PerfectField k] (nd : ¬q.IsDoubleLine)
    (p : ProjectiveSpectrum (homogeneousSubmodule (Fin 3) k))
    (sing : q.jacobianIdeal ≤ p.asHomogeneousIdeal.toIdeal) :
    ∃ (w : Fin 3 → k), w ≠ 0 ∧ w ∈ q.form.radical ∧
      ∀ (n : ℕ) (F : MvPolynomial (Fin 3) k), F.IsHomogeneous n →
        (F ∈ p.asHomogeneousIdeal ↔ eval w F = 0) := by
  let P := p.asHomogeneousIdeal.toIdeal
  let B := MvPolynomial (Fin 3) k ⧸ P
  let K := FractionRing B
  let φ := (algebraMap B K).comp (Ideal.Quotient.mk P)
  let ρ := φ.comp (C : k →+* MvPolynomial (Fin 3) k)
  let v : Fin 3 → K := fun i => φ (X i)
  have ker : RingHom.ker φ = P := by
    rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective B K), Ideal.mk_ker]
  have evalφ : eval₂Hom ρ v = φ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [ρ, v]
  have nv : v ≠ 0 := by
    intro all
    apply p.not_irrelevant_le
    change (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin 3) k)).toIdeal ≤ P
    rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
    intro F hF
    simp only [Set.mem_iUnion] at hF
    obtain ⟨n, pos, hom⟩ := hF
    rw [← ker]
    change φ F = 0
    rw [← evalφ, all]
    have eq := homogeneous_eval_scaled (show F.IsHomogeneous n from hom) ρ 0 (0 : Fin 3 → k)
    simpa [zero_pow pos.ne', Pi.zero_def] using eq
  have rad := q.image_vector_mem_radical φ (ker.symm ▸ sing)
  obtain ⟨w, t, hw, ht, coords⟩ := q.projective_singular_vector_descends nd ρ v nv rad
  have nw : w ≠ 0 := by
    rintro rfl
    apply nv
    ext i
    simpa using coords i
  refine ⟨w, nw, hw, fun n F hom => ?_⟩
  change F ∈ P ↔ _
  rw [← ker, RingHom.mem_ker, ← evalφ, funext coords, homogeneous_eval_scaled hom]
  simp [ht]

/-- The projective singular locus of a nondouble conic has at most one point. -/
theorem subsingleton_projective_jacobian [PerfectField k] (nd : ¬q.IsDoubleLine) :
    Subsingleton {p : ProjectiveSpectrum (homogeneousSubmodule (Fin 3) k) //
      q.jacobianIdeal ≤ p.asHomogeneousIdeal.toIdeal} := by
  constructor
  rintro ⟨p,hp⟩ ⟨r,hr⟩
  obtain ⟨w,nw,hw,van⟩ := q.projective_singular_prime_is_rational nd p hp
  obtain ⟨z,nz,hz,van'⟩ := q.projective_singular_prime_is_rational nd r hr
  have line := projective_conic_singular_points_eq q.form (by simp) nd nw nz hw hz
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff k w z nw nz).mp line
  apply Subtype.ext
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro n F hom
  rw [van n F hom, van' n F hom, ← hc]
  have eq := homogeneous_eval_scaled (show F.IsHomogeneous n from hom) (RingHom.id k) (c : k) z
  change eval (fun i => (c : k)*z i) F = 0 ↔ eval z F = 0
  change eval (fun i => (c : k)*z i) F = (c : k)^n * eval z F at eq
  rw [eq]
  simp

end TernaryConicCoefficients
end Resolution.Lipman
