import research.Resolution.FormalDoublePointRegularity
import research.Resolution.HypersurfaceRegularity

/-! The three linear coefficients of the complete hypersurface after a point
blowup, and the criterion for this point to remain singular. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

private theorem X_ne_zero : (X 0 : Series k) ≠ 0 := by
  intro h
  have t := congrArg (coeff (Finsupp.single (0 : Fin 3) 1) : Series k → k) h
  simp at t

/-- Modulo the exceptional parameter, the entire divided formal equation
is the dehomogenized tangent conic. -/
theorem formal_transform_eq_chart_tangent {F H : Series k} (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (chart : formalBlowupSubstitution k F = (X 0)^2*H) :
    ∃ B : Series k, H = (q.chartTangent : Series k) + X 0*B := by
  have high := Ideal.mem_map_of_mem (coeffMap k) (sub_truncTotal_mem_maximalIdeal_pow F 3)
  rw [Ideal.map_pow,affineBlowUpAlgebra.map_algebraMap_eq_span_singleton (variable_mem k 0),
    Ideal.span_singleton_pow,Ideal.mem_span_singleton,initial,map_sub] at high
  obtain ⟨b,hb⟩ := high
  change coeffMap k F - coeffMap k (q.equation : Series k) = parameter k^3*b at hb
  have eq := congrArg (toSeries k) hb
  rw [map_sub,toSeries_coeff,toSeries_coeff,chart,formalBlowupSubstitution_polynomial,
    q.substitute_equation,MvPolynomial.coe_mul,MvPolynomial.coe_pow,MvPolynomial.coe_X,
    map_mul,map_pow,toSeries_parameter] at eq
  refine ⟨toSeries k b, mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero k)) ?_⟩
  linear_combination eq

theorem formal_transform_ne_zero {F H : Series k} (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (chart : formalBlowupSubstitution k F = (X 0)^2*H)
    (nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) : H ≠ 0 := by
  obtain ⟨b,hb⟩ := formal_transform_eq_chart_tangent k q initial chart
  intro h
  rw [h] at hb
  have dvd : (X 0 : Series k) ∣ (q.chartTangent : Series k) := ⟨-b, by linear_combination -hb⟩
  obtain ⟨w,hw⟩ := polynomial_X_dvd k dvd
  apply nonzero
  have rest := congrArg (exceptionalPlaneRestriction k) hw
  simpa [TernaryConicCoefficients.chartTangent,exceptionalPlaneRestriction,planeConic] using rest

/-- The constant and linear terms of the divided equation in the chart coordinates. -/
def linearPart (q : TernaryConicCoefficients k) (a : k) : Series k :=
  C q.xx + C a*X 0 + C q.xy*X 1 + C q.xz*X 2

private theorem coeff_single_linearPart (q : TernaryConicCoefficients k) (a : k) (i : Fin 3) :
    coeff (Finsupp.single i 1) (linearPart k q a) = ![a,q.xy,q.xz] i := by
  fin_cases i <;> simp [linearPart,coeff_index_single_X,coeff_C]

private theorem coeff_single_eq_of_diff_sq {F H : Series k}
    (m : F-H ∈ maximalIdeal (Series k)^2) (i : Fin 3) :
    coeff (Finsupp.single i 1) F = coeff (Finsupp.single i 1) H := by
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at m
  have van : coeff (Finsupp.single i 1) (F-H) = 0 :=
    coeff_of_lt_order (lt_of_lt_of_le (by simp) m)
  exact sub_eq_zero.mp (by simpa using van)

/-- The linear coefficients are the cubic along the axis and the two
first derivatives of the tangent conic in the exceptional plane. -/
theorem formal_transform_linear_part {F H : Series k} (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (chart : formalBlowupSubstitution k F = (X 0)^2*H) :
    H - linearPart k q (coeff (Finsupp.single 0 3) F) ∈ maximalIdeal (Series k)^2 := by
  obtain ⟨B,hB⟩ := formal_transform_eq_chart_tangent k q initial chart
  let m := maximalIdeal (Series k)
  have tail : B - C (constantCoeff B) ∈ m := by
    change _ ∈ maximalIdeal (Series k)
    rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]
    simp
  have prod (i j : Fin 3) : (X i : Series k) * X j ∈ m^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (variable_mem k i) (variable_mem k j)
  have rb : (X 0 : Series k) * (B-C (constantCoeff B)) ∈ m^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (variable_mem k 0) tail
  have h : H - linearPart k q (constantCoeff B) ∈ m^2 := by
    have e : H - linearPart k q (constantCoeff B) =
        C q.yy*(X 1 * X 1) + C q.yz*(X 1 * X 2) + C q.zz*(X 2 * X 2) +
        X 0*(B - C (constantCoeff B)) := by
      rw [hB]
      simp only [TernaryConicCoefficients.chartTangent, MvPolynomial.coe_add,
        MvPolynomial.coe_mul,MvPolynomial.coe_C,MvPolynomial.coe_pow,MvPolynomial.coe_X,linearPart]
      ring
    rw [e]
    exact (m^2).add_mem ((m^2).add_mem ((m^2).add_mem ((m^2).mul_mem_left _ (prod 1 1))
      ((m^2).mul_mem_left _ (prod 1 2))) ((m^2).mul_mem_left _ (prod 2 2))) rb
  have lx := coeff_single_eq_of_diff_sq k h 0
  rw [formal_transform_axis_coeff chart 1,coeff_single_linearPart] at lx
  change coeff (Finsupp.single 0 3) F = constantCoeff B at lx
  rwa [lx]

/-- The centered transform has order at least two exactly when both tangential
coefficients of the conic and the directional cubic vanish. -/
theorem formal_transform_mem_sq_iff {F H : Series k} (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (chart : formalBlowupSubstitution k F = (X 0)^2*H)
    (onConic : q.xx = 0) :
    H ∈ maximalIdeal (Series k)^2 ↔ coeff (Finsupp.single 0 3) F = 0 ∧ q.xy = 0 ∧ q.xz = 0 := by
  let a := coeff (Finsupp.single 0 3) F
  have jet := formal_transform_linear_part k q initial chart
  constructor
  · intro hm
    have low (i : Fin 3) : ![a,q.xy,q.xz] i = 0 := by
      rw [← coeff_single_linearPart,← coeff_single_eq_of_diff_sq k jet]
      simpa using coeff_single_eq_of_diff_sq (H := 0) k (by simpa using hm) i
    exact ⟨low 0,low 1,low 2⟩
  · rintro ⟨ha,hy,hz⟩
    simpa [linearPart,onConic,ha,hy,hz] using jet

private theorem centered_radical_iff (q : TernaryConicCoefficients k) (onConic : q.xx = 0) :
    ![1, 0, 0] ∈ q.form.radical ↔ q.xy = 0 ∧ q.xz = 0 := by
  rw [QuadraticMap.mem_radical_iff']
  constructor
  · rintro ⟨_,h⟩
    have hy := h ![0,1,0]
    have hz := h ![0,0,1]
    simp [TernaryConicCoefficients.form, ternaryConic_apply,onConic] at hy hz
    exact ⟨by linear_combination hy, by linear_combination hz⟩
  · rintro ⟨hy,hz⟩
    constructor
    · simp [TernaryConicCoefficients.form, ternaryConic_apply,onConic,hy,hz]
    · intro v
      simp [TernaryConicCoefficients.form, ternaryConic_apply,onConic,hy,hz]
      rfl

/-- At the specified exceptional point the actual scheme stalk is singular
exactly when the direction is singular on the tangent conic and the directional
cubic vanishes. This includes characteristic two. -/
theorem singular_stalk_iff (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation)
    (nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) (onConic : q.xx = 0)
    (z : PrimeSpectrum (surfaceChart k F)) (hcenter : z.asIdeal.comap (surfaceChartMap k F) = center k) :
    let π := surfaceProjection k F
    let J := (maximalIdeal (Series k)).map π
    let x : J := ⟨π (X 0), Ideal.mem_map_of_mem π (variable_mem k 0)⟩
    (¬ IsRegularLocalRing ((affineBlowUp J).presheaf.stalk (affineBlowUp.chart J x z))) ↔
      ![1, 0, 0] ∈ q.form.radical ∧ coeff (Finsupp.single 0 3) F = 0 := by
  obtain ⟨H,_,_,_,chart,h0,_⟩ := completed_double_point_chart_at_center k F q initial nonzero onConic
  have hm : H ∈ maximalIdeal (Series k) := by
    rwa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]
  have := isRegularLocalRing_mvPowerSeries k 3
  have quotient := (Singularity.Algebra.isRegularLocalRing_quotient_iff (Series k) hm
    (formal_transform_ne_zero k q initial chart nonzero)).2
  refine (not_congr (regular_stalk_iff_formal_transform k F H q initial nonzero onConic chart z hcenter)).trans ?_
  rw [quotient,not_not,formal_transform_mem_sq_iff k q initial chart onConic,centered_radical_iff k q onConic]
  exact and_comm

end Resolution.Lipman.FormalPointChart
