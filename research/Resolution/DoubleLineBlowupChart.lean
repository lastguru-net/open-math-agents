import research.Resolution.ConicFieldDescent
import research.Resolution.DoubleLineCubic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! The double-line chart of a surface double point (Stacks, Section 54.12).
On the exceptional line a second double line can occur only at a repeated root
of the restricted cubic. The calculation uses no division by two. -/

noncomputable section
namespace Resolution.Lipman
open Polynomial
variable {k : Type*} [Field k]

/-- The strict transform in the x-chart, with exceptional locus x = z = 0. -/
def doubleLineChart (h : k[X]) (b c : MvPolynomial (Fin 3) k) : MvPolynomial (Fin 3) k :=
  let x := MvPolynomial.X (R := k) (0 : Fin 3)
  let y := MvPolynomial.X (R := k) (1 : Fin 3)
  let z := MvPolynomial.X (R := k) (2 : Fin 3)
  z^2 + x * (aeval y h + z*b + x*c)

/-- Restrict to a line through (0,r,0) in the z = 0 plane. -/
def doubleLineRay (r i j : k) : MvPolynomial (Fin 3) k →ₐ[k] k[X] :=
  MvPolynomial.aeval ![C i * X, C r + C j * X, 0]

private theorem ray_chart (r i j : k) (h : k[X]) (b c : MvPolynomial (Fin 3) k) :
    doubleLineRay r i j (doubleLineChart h b c) =
      (C i * X) * (h.comp (C r + C j * X) + (C i * X) * doubleLineRay r i j c) := by
  simp [doubleLineChart, ← aeval_algHom_apply, doubleLineRay, comp_eq_aeval]

private theorem ray_constant (r i j : k) (c : MvPolynomial (Fin 3) k) :
    (doubleLineRay r i j c).coeff 0 = MvPolynomial.aeval ![0,r,0] c := by
  rw [coeff_zero_eq_eval_zero, ← coe_aeval_eq_eval]
  change ((aeval (0 : k)).comp (doubleLineRay r i j)) c = _
  congr 1
  apply MvPolynomial.algHom_ext
  intro t
  fin_cases t <;> simp [doubleLineRay]

/-- If a quadratic form is a scalar times a square, translation by an isotropic
vector preserves it. This also applies in characteristic two. -/
theorem TernaryConicCoefficients.doubleLine_add_of_zero (q : TernaryConicCoefficients k)
    (d : q.IsDoubleLine) {u : Fin 3 → k} (zero : q.form u = 0) (v : Fin 3 → k) :
    q.form (v + u) = q.form v := by
  obtain ⟨a,l,eq⟩ := d
  rw [eq] at zero
  rcases mul_eq_zero.mp zero with ha | hu
  · simp [eq,ha]
  · simp [eq,show l u = 0 by simpa using hu]

/-- A singular point on the exceptional line whose quadratic tangent is still a
double line is a multiple root of the restricted cubic. Only the linear and
quadratic terms on the z = 0 plane are needed. -/
theorem doubleLineChart_multiple_root (h : k[X]) (b c : MvPolynomial (Fin 3) k)
    (r : k) (q : TernaryConicCoefficients k) (d : q.IsDoubleLine)
    (singular : (doubleLineRay r 1 0 (doubleLineChart h b c)).coeff 1 = 0)
    (tangent : ∀ i j, (doubleLineRay r i j (doubleLineChart h b c)).coeff 2 = q.form ![i,j,0]) :
    h.eval r = 0 ∧ h.derivative.eval r = 0 := by
  have axis := tangent 0 1
  have horiz := tangent 1 0
  have diag := tangent 1 1
  simp [ray_chart] at axis
  have same := q.doubleLine_add_of_zero d axis.symm (![1,0,0] : Fin 3 → k)
  have vs : (![1,0,0] : Fin 3 → k) + ![0,1,0] = ![1,1,0] := by
    ext t
    fin_cases t <;> simp
  rw [vs] at same
  rw [← horiz, ← diag] at same
  simp only [ray_chart, C_1, C_0, zero_mul, one_mul, add_zero, coeff_X_mul, coeff_add,
    coeff_X_mul_zero, comp_C, coeff_C_zero] at singular same
  constructor
  · simpa using singular
  · rw [add_comm (C r) X, ← taylor_apply, taylor_coeff_one] at same
    simpa [ray_constant] using same

/-- Normality forces a nonzero restriction to the reduced exceptional line. Otherwise
the strict-transform equation makes z/x integral, whereas z survives modulo x. -/
theorem normal_doubleLine_restriction {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (x z h b c : A) (nx : x ≠ 0) (thick : ¬ x ∣ z)
    (eq : z^2 + x*(h + z*b + x*c) = 0) : h ∉ Ideal.span ({x,z} : Set A) := by
  intro mem
  obtain ⟨u,v, huv⟩ := Ideal.mem_span_pair.mp mem
  let f := algebraMap A (FractionRing A)
  have inj := IsFractionRing.injective A (FractionRing A)
  have nfx : f x ≠ 0 := (map_ne_zero_iff f inj).mpr nx
  have relation : z^2 + (b+v)*z*x + (c+u)*x^2 = 0 := by
    rw [← huv] at eq
    linear_combination eq
  have root : IsIntegral A (f z / f x) := by
    refine ⟨X^2 + (C (b+v)*X + C (c+u)), monic_X_pow_add ?_, ?_⟩
    · compute_degree
      norm_num
    · simp only [eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C]
      change (f z / f x)^2 + (f (b+v) * (f z / f x) + f (c+u)) = 0
      field_simp [nfx]
      have e := congrArg f relation
      simp only [map_add, map_mul, map_pow, map_zero] at e ⊢
      linear_combination e
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral root
  change f t = f z / f x at ht
  apply thick
  refine ⟨t, inj ?_⟩
  rw [map_mul, mul_comm, (eq_div_iff nfx).mp ht]

/-- At a normal point where the doubled exceptional divisor retains its nilpotent
coordinate, the restricted polynomial is nonzero. -/
theorem normal_doubleLine_cubic_ne_zero {A : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra k A] (x y z b c : A) (h : k[X]) (nx : x ≠ 0)
    (thick : ¬ x ∣ z) (eq : z^2 + x*(aeval y h + z*b + x*c) = 0) : h ≠ 0 := by
  intro zero
  apply normal_doubleLine_restriction x z (aeval y h) b c nx thick eq
  simp [zero]

/-- Over any extension of the perfect ground field, a singular double-line tangent
on this chart has the unique repeated base-field coordinate of the cubic. -/
theorem doubleLineChart_unique_coordinate [PerfectField k] {L : Type*} [Field L] [Algebra k L]
    (h : k[X]) (nh : h ≠ 0) (deg : h.natDegree ≤ 3) (b c : MvPolynomial (Fin 3) L)
    (r : L) (q : TernaryConicCoefficients L) (d : q.IsDoubleLine)
    (singular : (doubleLineRay r 1 0 (doubleLineChart (h.map (algebraMap k L)) b c)).coeff 1 = 0)
    (tangent : ∀ i j, (doubleLineRay r i j (doubleLineChart (h.map (algebraMap k L)) b c)).coeff 2 =
      q.form ![i,j,0]) :
    ∃ a : k, algebraMap k L a = r ∧ (X - C a)^2 ∣ h ∧
      ∀ s : k, (X - C s)^2 ∣ h → s = a := by
  obtain ⟨root, multiple⟩ := doubleLineChart_multiple_root _ b c r q d singular tangent
  rw [derivative_map] at multiple
  exact cubic_multiple_root_unique_coordinate h nh deg r
    (by simpa [aeval_def, eval_map] using root) (by simpa [aeval_def, eval_map] using multiple)

/-- At infinity the exchanged affine coordinates replace the cubic by its degree-three
reflection. A second double line there rules out every finite double root. -/
theorem doubleLineChart_at_infinity (h : k[X]) (nh : h ≠ 0) (deg : h.natDegree ≤ 3)
    (b c : MvPolynomial (Fin 3) k) (q : TernaryConicCoefficients k) (d : q.IsDoubleLine)
    (singular : (doubleLineRay 0 1 0 (doubleLineChart (reflect 3 h) b c)).coeff 1 = 0)
    (tangent : ∀ i j, (doubleLineRay 0 i j (doubleLineChart (reflect 3 h) b c)).coeff 2 =
      q.form ![i,j,0]) (r : k) : ¬ (X - C r)^2 ∣ h := by
  obtain ⟨root, multiple⟩ := doubleLineChart_multiple_root _ b c 0 q d singular tangent
  apply cubic_no_finite_double_when_infinity_double h nh deg _ _ r
  · simpa [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (by decide : 0 ≤ 3)] using root
  · simpa [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_reflect, revAt_le (by decide : 1 ≤ 3)] using multiple

end Resolution.Lipman
