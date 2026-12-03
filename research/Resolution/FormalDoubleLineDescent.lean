import research.Resolution.FormalDoubleLineSequence
import research.Resolution.FormalDoubleLineGeometric
import Mathlib.FieldTheory.Perfect

/-! Descent of the rational direction of a persistent double line over a
perfect field, even when the point was first found after extending the field. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry MvPowerSeries Polynomial
universe u v
variable {k : Type u} {K : Type v} [Field k] [Field K] [PerfectField k]

/-- Every repeated geometric root of a nonzero polynomial of degree at most
three over a perfect field is defined over that field. -/
theorem repeated_cubic_root_descends (φ : k →+* K) {h : Polynomial k}
    (nz : h ≠ 0) (deg : h.natDegree ≤ 3) (r : K)
    (root : (h.map φ).eval r = 0) (multiple : (h.map φ).derivative.eval r = 0) :
    ∃ a : k, φ a = r := by
  let := φ.toAlgebra
  have hr : aeval r h = 0 := by
    rw [aeval_def,eval₂_eq_eval_map]
    exact root
  have hd : aeval r h.derivative = 0 := by
    rw [aeval_def,eval₂_eq_eval_map]
    rwa [derivative_map] at multiple
  have int : IsIntegral k r := isAlgebraic_iff_isIntegral.mp ⟨h,nz,hr⟩
  let m := minpoly k r
  have hm : m ≠ 0 := minpoly.ne_zero int
  have rm : aeval r m = 0 := minpoly.aeval k r
  have sm : m.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible int)
  obtain ⟨q,hq⟩ := minpoly.dvd k r hr
  have deriv : aeval r m.derivative ≠ 0 := sm.aeval_derivative_ne_zero rm
  have qroot : aeval r q = 0 := by
    change h = m*q at hq
    simpa [hq,derivative_mul,rm,deriv] using hd
  have sq : m^2 ∣ h := by
    obtain ⟨w,hw⟩ := minpoly.dvd k r qroot
    exact ⟨w,by rw [hq,hw]; change m*(m*w) = m^2*w; ring⟩
  have le := natDegree_le_of_dvd sq nz
  rw [natDegree_pow] at le
  have pos := minpoly.natDegree_pos int
  apply minpoly.natDegree_eq_one_iff.mp
  change 0 < m.natDegree at pos
  change m.natDegree = 1
  omega

/-- If a finite direction still has a double-line tangent after any extension
of the coefficient field, its coordinate already lies in the perfect base. -/
theorem finite_geometric_double_line_descends (φ : k →+* K) (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)]
    {G : Series K} {r : K} (step : IsDoubleLineStep K (MvPowerSeries.map φ F) G (some r)) :
    ∃ a : k, φ a = r := by
  obtain ⟨H,q,_,chart,tangent,double,_⟩ := step
  obtain ⟨h,b,c,nz,deg,eq⟩ := normal_double_line_cubic k F initial
  have pres := cubic_after_extension φ F h b c eq
  obtain ⟨rt,mt⟩ := formal_double_line_multiple_root K (h.map φ) _ _ r pres chart q tangent double
  exact repeated_cubic_root_descends φ nz deg r rt mt

end Resolution.Lipman.FormalPointChart
