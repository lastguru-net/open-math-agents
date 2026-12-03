import research.Resolution.FormalPointChartCompletion
import research.Resolution.HypersurfaceBlowupChart
import Mathlib.Algebra.MvPolynomial.Division

/-! The affine point blowup of a formal double-point equation and the restriction
of its strict transform to the exceptional plane. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

private theorem polynomial_X_dvd {p : Poly k} (h : (X 0 : Series k) ∣ (p : Series k)) :
    MvPolynomial.X 0 ∣ p := by
  apply MvPolynomial.X_dvd_iff_modMonomial_eq_zero.mpr
  ext d
  rw [MvPolynomial.coeff_zero]
  by_cases le : Finsupp.single (0 : Fin 3) 1 ≤ d
  · exact MvPolynomial.coeff_modMonomial_of_le _ le
  · rw [MvPolynomial.coeff_modMonomial_of_not_le _ le]
    apply X_dvd_iff.mp h
    simpa [Finsupp.single_le_iff] using le

private theorem fromPoly_X_zero : fromPoly k (MvPolynomial.X 0) = parameter k := by
  simp [fromPoly]

theorem parameter_dvd_fromPoly (p : Poly k) :
    parameter k ∣ fromPoly k p ↔ MvPolynomial.X 0 ∣ p := by
  constructor
  · rintro ⟨x,h⟩
    apply polynomial_X_dvd k
    exact ⟨toSeries k x, by simpa [toSeries_fromPoly] using congrArg (toSeries k) h⟩
  · rintro ⟨q,rfl⟩
    exact ⟨fromPoly k q,by simp [fromPoly_X_zero]⟩

/-- Setting the exceptional parameter to zero leaves precisely the polynomial
coordinates of the exceptional plane. -/
def exceptional_fiber_equiv :
    (Poly k ⧸ Ideal.span {MvPolynomial.X (R := k) (0 : Fin 3)}) ≃+*
      (Ring k ⧸ Ideal.span {parameter k}) := by
  let f := (Ideal.Quotient.mk (Ideal.span {parameter k})).comp (fromPoly k)
  have ker : Ideal.span {MvPolynomial.X (R := k) (0 : Fin 3)} = RingHom.ker f := by
    ext p
    change p ∈ Ideal.span {_} ↔ Ideal.Quotient.mk _ (fromPoly k p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,Ideal.mem_span_singleton,
      parameter_dvd_fromPoly]
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,hp⟩ := polynomial_representative k 1 z
    exact ⟨p, (Ideal.Quotient.eq.mpr (by simpa using hp)).symm⟩
  exact (Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective sur)

private theorem fiber_domain : IsDomain (Ring k ⧸ Ideal.span {parameter k}) := by
  have : (Ideal.span {MvPolynomial.X (R := k) (0 : Fin 3)}).IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero _)).mpr MvPolynomial.X_prime
  exact (exceptional_fiber_equiv k).symm.injective.isDomain _

private theorem constantCoeff_restrict (p : Poly k) :
    MvPolynomial.constantCoeff (exceptionalPlaneRestriction k p) = constantCoeff (p : Series k) := by
  suffices eq : MvPolynomial.constantCoeff.comp (exceptionalPlaneRestriction k) =
      constantCoeff.comp (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 3) (R := k)) from
    RingHom.congr_fun eq p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [exceptionalPlaneRestriction]
  · intro i
    fin_cases i <;> simp [exceptionalPlaneRestriction]

/-- A nonzero quadratic tangent cone gives a defining equation on the actual
affine chart of the blowup of the formal hypersurface. Its formal expansion is
the quotient of the substituted input by the square of the exceptional parameter. -/
theorem double_point_chart (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation)
    (nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) :
    let π := Ideal.Quotient.mk (Ideal.span {F})
    let D := affineBlowUpAlgebra ((maximalIdeal (Series k)).map π) (π (X 0))
    ∃ G : Ring k, coeffMap k F = parameter k ^ 2 * G ∧
      formalBlowupSubstitution k F = X 0 ^ 2 * toSeries k G ∧
      constantCoeff (toSeries k G) = q.xx ∧
      ∃ e : (Ring k ⧸ Ideal.span {G}) ≃+* D, ∀ f : Series k,
        e (Ideal.Quotient.mk _ (coeffMap k f)) = algebraMap _ D (π f) := by
  obtain ⟨g,hg,hplane⟩ := q.exists_chart_transform (F := q.equation) (by simp)
  have high := Ideal.mem_map_of_mem (coeffMap k) (sub_truncTotal_mem_maximalIdeal_pow F 3)
  rw [Ideal.map_pow,affineBlowUpAlgebra.map_algebraMap_eq_span_singleton (variable_mem k 0),
    Ideal.span_singleton_pow,Ideal.mem_span_singleton,initial,map_sub] at high
  obtain ⟨h,hh⟩ := high
  have tangent : coeffMap k (q.equation : Series k) = parameter k ^ 2 * fromPoly k g := by
    rw [← fromPoly_substitute,hg,map_mul,map_pow,fromPoly_X_zero]
  let G := fromPoly k g + parameter k*h
  have pullback : coeffMap k F = parameter k ^ 2 * G := by
    change coeffMap k F - coeffMap k (q.equation : Series k) = parameter k ^ 3 * h at hh
    dsimp [G]
    linear_combination hh + tangent
  have reg : Ideal.Quotient.mk (Ideal.span {parameter k}) G ∈ nonZeroDivisors _ := by
    let := fiber_domain k
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro zero
    have mem := Ideal.Quotient.eq_zero_iff_mem.mp zero
    have th : parameter k*h ∈ Ideal.span {parameter k} :=
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    have memg : fromPoly k g ∈ Ideal.span {parameter k} := by
      simpa [G] using (Ideal.span {parameter k}).sub_mem mem th
    obtain ⟨w,hw⟩ := (parameter_dvd_fromPoly k g).mp (Ideal.mem_span_singleton.mp memg)
    apply nonzero
    rw [← hplane,hw,map_mul]
    simp [exceptionalPlaneRestriction]
  refine ⟨G,pullback,?_,?_,hypersurface_blowup_chart_equiv (variable_mem k 0) F 2 G pullback reg⟩
  · simpa [toSeries_coeff] using congrArg (toSeries k) pullback
  · simp [G,toSeries_fromPoly,← constantCoeff_restrict,hplane,planeConic]

end Resolution.Lipman.FormalPointChart
