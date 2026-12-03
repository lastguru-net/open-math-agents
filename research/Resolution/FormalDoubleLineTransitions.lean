import research.Resolution.FormalDoubleLineTriple

/-! Entering the case in which the first parameter stays distinguished.
A root of multiplicity two gives a quadratic at once. A triple root can
require two further changes to the opposite chart. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry MvPowerSeries
universe u
variable (k : Type u) [Field k]

abbrev exceptionalCubic (F : Series k) : Polynomial k := (conePlane (truncTotal 4 F)).coeff 3

private theorem degree_le_one_of_coeff (p : Polynomial k) (upper : p.natDegree ≤ 2) (zero : p.coeff 2 = 0) :
    p.natDegree ≤ 1 := by
  by_contra!
  have eq : p.natDegree = 2 := by omega
  have nz : p ≠ 0 := fun h => by simp [h] at eq
  exact Polynomial.leadingCoeff_ne_zero.mpr nz (by simpa [Polynomial.leadingCoeff,eq] using zero)

theorem canonical_cubic_nonzero (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] : exceptionalCubic k F ≠ 0 := by
  obtain ⟨h,b,c,nh,_,eq⟩ := normal_double_line_cubic k F initial
  simpa only [exceptionalCubic,conePlane_chart_cubic _ _ _ _ eq] using nh

theorem square_factor (h : Polynomial k) (r : k) (root : h.eval r = 0) (multiple : h.derivative.eval r = 0) :
    (Polynomial.X - Polynomial.C r)^2 ∣ h := by
  obtain ⟨w,hw⟩ := Polynomial.dvd_iff_isRoot.mpr root
  have wr : w.eval r = 0 := by
    simpa [hw,Polynomial.derivative_mul] using multiple
  obtain ⟨v,hv⟩ := Polynomial.dvd_iff_isRoot.mpr wr
  exact ⟨v,by rw [hw,hv]; ring⟩

/-- If the restricted cubic has degree at most one, the double line cannot
persist at any finite coordinate. Thus infinity is the only possible next chart. -/
theorem finite_nondouble_of_degree_le_one {F H : Series k} (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (nz : exceptionalCubic k F ≠ 0) (deg : (exceptionalCubic k F).natDegree ≤ 1) (r : k)
    (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0 ^ 2 * H)
    (q : TernaryConicCoefficients k) (tangent : truncTotal 3 H = q.equation) : ¬ q.IsDoubleLine := by
  obtain ⟨b,c,eq⟩ := canonical_cubic_chart k F initial
  intro double
  obtain ⟨root,multiple⟩ := formal_double_line_multiple_root k _ b c r eq chart q tangent double
  have bound := (Polynomial.natDegree_le_of_dvd (square_factor k _ r root multiple) nz).trans deg
  simp [Polynomial.natDegree_pow] at bound

/-- A nonzero linear cubic has a root of multiplicity exactly two at infinity.
Blowing up there produces a quadratic cubic for every normal-coordinate shift. -/
theorem linear_at_infinity_enters_quadratic {F H : Series k} (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (deg : (exceptionalCubic k F).natDegree = 1)
    (chart : formalBlowupSubstitution k (shear k 0 0 (oppositeEquation k F)) = X 0 ^ 2 * H) (s : k) :
    (exceptionalCubic k (shear k 0 s H)).natDegree = 2 := by
  obtain ⟨b,c,eq⟩ := canonical_cubic_chart k _ (opposite_double_line_tangent k F initial)
  obtain ⟨upper,co⟩ := next_cubic_taylor k _ b c 0 s eq chart
  apply le_antisymm upper
  apply Polynomial.le_natDegree_of_ne_zero
  rw [co,Polynomial.taylor_zero,opposite_exceptional_cubic,Polynomial.coeff_reflect,
    Polynomial.revAt_le (by decide : 2 ≤ 3)]
  have nh : exceptionalCubic k F ≠ 0 := fun hz => by simp [hz] at deg
  simpa [Polynomial.leadingCoeff,deg,exceptionalCubic] using Polynomial.leadingCoeff_ne_zero.mpr nh

/-- A triple root forces the next cubic to have degree at most one. -/
theorem triple_root_drops_degree {F H : Series k} (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (r s : k) (triple : (Polynomial.X-Polynomial.C r)^3 ∣ exceptionalCubic k F)
    (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0 ^ 2 * H) :
    (exceptionalCubic k (shear k 0 s H)).natDegree ≤ 1 := by
  obtain ⟨b,c,eq⟩ := canonical_cubic_chart k F initial
  obtain ⟨upper,co⟩ := next_cubic_taylor k _ b c r s eq chart
  apply degree_le_one_of_coeff k _ upper
  change _ = (Polynomial.taylor r (exceptionalCubic k F)).coeff 2 at co
  obtain ⟨w,hw⟩ := triple
  have move : Polynomial.taylor r (Polynomial.X - Polynomial.C r) = Polynomial.X := by simp
  rw [co,hw,Polynomial.taylor_mul,Polynomial.taylor_pow,move,Polynomial.coeff_X_pow_mul']
  simp

private theorem triple_shape (h : Polynomial k) (nh : h ≠ 0) (deg : h.natDegree ≤ 3)
    (r : k) (triple : (Polynomial.X-Polynomial.C r)^3 ∣ h) :
    ∃ a : k, a ≠ 0 ∧ h = Polynomial.C a * (Polynomial.X - Polynomial.C r)^3 := by
  obtain ⟨w,hw⟩ := triple
  have nw : w ≠ 0 := fun e => nh (by simp [hw,e])
  have bound := deg
  rw [hw,Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)) nw,Polynomial.natDegree_pow,
    Polynomial.natDegree_X_sub_C] at bound
  have cw := Polynomial.eq_C_of_natDegree_eq_zero (by omega : w.natDegree = 0)
  exact ⟨w.coeff 0,fun e => nw (by simpa [e] using cw),by rw [hw,← cw,mul_comm]⟩

/-- If the first blowup of a triple root produces a constant cubic, blowing
up the opposite direction produces a cubic of degree exactly one. This includes
characteristics two and three. -/
theorem consecutive_triples_give_linear {F H J : Series k} (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (nz : exceptionalCubic k F ≠ 0) (r s t : k) (triple : (Polynomial.X-Polynomial.C r)^3 ∣ exceptionalCubic k F)
    (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0 ^ 2 * H)
    (norm₁ : truncTotal 3 (shear k 0 s H) = (MvPolynomial.X 2)^2)
    (constant : (exceptionalCubic k (shear k 0 s H)).natDegree = 0)
    (second : formalBlowupSubstitution k (shear k 0 0 (oppositeEquation k (shear k 0 s H))) = X 0^2*J)
    (norm₂ : truncTotal 3 (shear k 0 t J) = (MvPolynomial.X 2)^2) :
    (exceptionalCubic k (shear k 0 t J)).natDegree = 1 := by
  obtain ⟨a,na,pure⟩ := triple_shape k _ nz (degree_cone _ 3) r triple
  obtain ⟨b,c,eq⟩ := canonical_cubic_chart k F initial
  change _ = _ * doubleLineChart (exceptionalCubic k F) b c at eq
  rw [pure] at eq
  obtain ⟨_,_,deriv⟩ := normalized_triple_then_opposite k a b c r s t eq chart second norm₂
  let g := exceptionalCubic k (shear k 0 t J)
  have lin : g.coeff 1 = a := by
    simpa [g,exceptionalCubic,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative] using deriv
  have lower : 1 ≤ g.natDegree := Polynomial.le_natDegree_of_ne_zero (lin ▸ na)
  apply le_antisymm _ lower
  obtain ⟨b',c',eq'⟩ := canonical_cubic_chart k _ (opposite_double_line_tangent k _ norm₁)
  obtain ⟨upper,co⟩ := next_cubic_taylor k _ b' c' 0 t eq' second
  apply degree_le_one_of_coeff k _ upper
  rw [co,Polynomial.taylor_zero,opposite_exceptional_cubic,Polynomial.coeff_reflect,
    Polynomial.revAt_le (by decide : 2 ≤ 3)]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by change (exceptionalCubic k _).natDegree < 1; omega)

end Resolution.Lipman.FormalPointChart
