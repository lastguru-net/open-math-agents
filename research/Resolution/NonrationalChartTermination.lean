import research.Resolution.ClosedDoubleLineSuccessor
import research.Resolution.SingularChartTermination

/-! Termination after leaving the normalized double line through a
non-rational singular point. The later charts use its residue field. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries

private theorem perfect_of_finite_field_map {k K : Type*} [Field k] [Field K] [PerfectField k]
    (φ : k →+* K) (fin : φ.Finite) : PerfectField K := by
  let : Algebra k K := φ.toAlgebra
  let : FiniteDimensional k K := fin
  exact Algebra.IsAlgebraic.perfectField k

/-- If the closed singular point of a normal double-line chart enlarges
the residue field, the next equation has a nondouble tangent. With that
equation as initial normal model, every chain of the indicated recentered
charts over the new field reaches a regular stalk. -/
theorem nonrational_double_line_chart_reaches_regular (k : Type*) [Field k] [PerfectField k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)]
    (p : PrimeSpectrum (surfaceChart k F)) (through : surfaceChartMap k F (parameter k) ∈ p.asIdeal)
    (singular : ¬ IsRegularLocalRing (chartStalk k F p))
    (nonrat : ¬ Function.Bijective (chartFieldMap k F p.asIdeal)) :
    let K := p.asIdeal.ResidueField
    let φ := chartFieldMap k F p.asIdeal
    let r := chartValue k F p.asIdeal (ratio k 1)
    ∀ G : ℕ → Series K,
      formalBlowupSubstitution K (shear K r 0 (MvPowerSeries.map φ F)) = (X 0 : Series K)^2 * G 0 →
      (∀ i, IsDomain (Surface K (G i))) → IsIntegrallyClosed (Surface K (G 0)) →
      ∀ z : ∀ i, PrimeSpectrum (surfaceChart K (G i)),
        (∀ i, surfaceChartMap K (G i) (parameter K) ∈ (z i).asIdeal) →
        (∀ i a b, (z i).asIdeal.comap (surfaceChartMap K (G i)) = centerAt K a b →
          formalBlowupSubstitution K (shear K a b (G i)) = (X 0 : Series K)^2 * G (i+1)) →
        ∃ n, IsRegularLocalRing (chartStalk K (G n) (z n)) := by
  intro K φ r G start domain normal z exceptional step
  let Q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tq : truncTotal 3 F = Q.equation := by simpa [Q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic Q.xx Q.xy Q.xz Q.yy Q.yz Q.zz ≠ 0 := by simp [Q,planeConic]
  let := singular_double_line_point_is_closed k F initial p through singular
  let : PerfectField K := perfect_of_finite_field_map φ (finite_exceptional_residue k F Q tq nz p.asIdeal through).2
  obtain ⟨_,_,_,next⟩ := singular_double_line_successor k F initial
  have data := next p through singular
  let H := data.choose
  let q := data.choose_spec.choose
  have facts := data.choose_spec.choose_spec
  have xnz : (X 0 : Series K) ≠ 0 := by
    intro eq
    have := congrArg (coeff (Finsupp.single (0 : Fin 3) 1) : Series K → K) eq
    simp at this
  have eq : H = G 0 := mul_left_cancel₀ (pow_ne_zero 2 xnz) (facts.2.1.symm.trans start)
  have tangent : truncTotal 3 (G 0) = q.equation := eq ▸ facts.2.2.1
  have nd : ¬ q.IsDoubleLine := fun double => nonrat ((facts.2.2.2.2.2.2 double).1)
  have nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by
    intro zero
    have coeffs := planeConic_coefficients (A := (0 : K)) (B := 0) (C' := 0) (D := 0) (E := 0) (F := 0)
      (zero.trans (by simp [planeConic]))
    exact one_ne_zero (facts.2.2.2.2.2.1.symm.trans coeffs.2.2.2.2.2)
  exact nondouble_chart_sequence_reaches_regular K G q tangent nonzero nd domain z exceptional step

end Resolution.Lipman.FormalPointChart
