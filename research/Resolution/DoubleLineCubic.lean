import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

/-! The cubic on the reduced exceptional line of a surface double point (Stacks 54.12.3).
A nonzero binary cubic admits at most one multiple geometric point on the projective
line. Over a perfect field this point is rational, including in characteristics two and three. -/

noncomputable section
namespace Resolution.Lipman
open Polynomial
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- At a repeated root over an extension of a perfect field, the square of the minimal
polynomial divides the original polynomial. -/
theorem square_minpoly_dvd_at_multiple_root [PerfectField k] (h : k[X]) (nh : h ≠ 0)
    (r : L) (root : aeval r h = 0) (multiple : aeval r (derivative h) = 0) :
    (minpoly k r)^2 ∣ h := by
  have int : IsIntegral k r := isAlgebraic_iff_isIntegral.mp ⟨h,nh,root⟩
  let m := minpoly k r
  have sep : m.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible int)
  obtain ⟨s,hs⟩ := minpoly.dvd k r root
  have ns : aeval r (derivative m) ≠ 0 := sep.aeval_derivative_ne_zero (minpoly.aeval _ _)
  have sroot : aeval r s = 0 := by
    rw [hs, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul] at multiple
    exact (mul_eq_zero.mp (by simpa using multiple)).resolve_left ns
  obtain ⟨q,hq⟩ := minpoly.dvd k r sroot
  exact ⟨q, by rw [hs,hq,pow_two,mul_assoc]⟩

/-- A repeated root of a nonzero polynomial of degree at most three descends to the base
field, without assuming the root field is algebraically closed. -/
theorem cubic_multiple_root_rational [PerfectField k] (h : k[X]) (nh : h ≠ 0)
    (deg : h.natDegree ≤ 3) (r : L) (root : aeval r h = 0)
    (multiple : aeval r (derivative h) = 0) : ∃ a : k, algebraMap k L a = r := by
  have int : IsIntegral k r := isAlgebraic_iff_isIntegral.mp ⟨h,nh,root⟩
  have bound := (natDegree_le_of_dvd (square_minpoly_dvd_at_multiple_root h nh r root multiple) nh).trans deg
  rw [natDegree_pow] at bound
  have pos := minpoly.natDegree_pos int
  apply minpoly.mem_range_of_degree_eq_one k r
  rw [degree_eq_natDegree (minpoly.ne_zero int), show (minpoly k r).natDegree = 1 by omega]
  rfl

/-- Two repeated roots of a polynomial of degree at most three coincide. -/
theorem cubic_multiple_root_unique (h : k[X]) (nh : h ≠ 0) (deg : h.natDegree ≤ 3) {r s : k}
    (hr : (X-C r)^2 ∣ h) (hs : (X-C s)^2 ∣ h) : r = s := by
  by_contra ne
  have cop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit
  have cop2 : IsCoprime ((X - C r)^2) ((X - C s)^2) := cop.pow
  have both := cop2.mul_dvd hr hs
  have bound := (natDegree_le_of_dvd both nh).trans deg
  change (((X - C r)^2) * ((X - C s)^2)).natDegree ≤ 3 at bound
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero r)) (pow_ne_zero _ (X_sub_C_ne_zero s))] at bound
  simp [natDegree_pow] at bound

/-- The descended coordinate is the unique base-field point whose linear factor
occurs twice. In particular it is independent of the chosen extension field. -/
theorem cubic_multiple_root_unique_coordinate [PerfectField k] (h : k[X]) (nh : h ≠ 0)
    (deg : h.natDegree ≤ 3) (r : L) (root : aeval r h = 0)
    (multiple : aeval r (derivative h) = 0) :
    ∃ a : k, algebraMap k L a = r ∧ (X - C a)^2 ∣ h ∧
      ∀ s : k, (X - C s)^2 ∣ h → s = a := by
  obtain ⟨a, ha⟩ := cubic_multiple_root_rational h nh deg r root multiple
  have div := square_minpoly_dvd_at_multiple_root h nh r root multiple
  rw [← ha, minpoly.eq_X_sub_C] at div
  exact ⟨a, ha, div, fun _ hs ↦ cubic_multiple_root_unique h nh deg hs div⟩

/-- On the opposite chart at infinity, vanishing of the top two coefficients leaves an
affine polynomial of degree at most one, so there is no second multiple point. -/
theorem cubic_no_finite_double_when_infinity_double (h : k[X]) (nh : h ≠ 0) (deg : h.natDegree ≤ 3)
    (top : h.coeff 3 = 0) (subtop : h.coeff 2 = 0) (r : k) : ¬ (X-C r)^2 ∣ h := by
  intro div
  have high := natDegree_le_of_dvd div nh
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at high
  have lead := coeff_natDegree (p := h)
  rcases (by omega : h.natDegree = 2 ∨ h.natDegree = 3) with e | e
  · rw [e,subtop] at lead
    exact nh (leadingCoeff_eq_zero.mp lead.symm)
  · rw [e,top] at lead
    exact nh (leadingCoeff_eq_zero.mp lead.symm)

end Resolution.Lipman
