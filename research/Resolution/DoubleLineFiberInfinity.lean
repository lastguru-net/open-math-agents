import research.Resolution.DoubleLineFiberCover
import research.Resolution.FormalChartResidue
import research.Resolution.ExceptionalDirection
import research.Resolution.GlobalIdealBlowup

/-! Points of the exceptional fiber outside the first coordinate chart. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
variable (k : Type*) [Field k]
set_option maxHeartbeats 600000

private theorem opposite_parameter (F : Series k) :
    secondChartEquiv k F (algebraMap _ _ (surfaceProjection k F (X 1))) =
      surfaceChartMap k (oppositeEquation k F) (parameter k) := by
  rw [parameter,surfaceChartMap_coeff,secondChartEquiv_coeff,opposite_X]
  rfl

private theorem opposite_first_ratio (F : Series k) :
    secondChartEquiv k F (affineBlowUpAlgebra.ratio _ (centerCoordinate k F 1) (centerCoordinate k F 0)) =
      surfaceChartMap k (oppositeEquation k F) (ratio k 1) := by
  let j := surfaceChartMap k (oppositeEquation k F)
  have reg : j (parameter k) ∈ nonZeroDivisors _ := by
    change surfaceChartMap k _ (coeffMap k (X 0)) ∈ _
    rw [surfaceChartMap_coeff]
    exact affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  apply (mul_cancel_left_mem_nonZeroDivisors reg).mp
  change j (parameter k) * _ = j (parameter k) * j (ratio k 1)
  rw [← map_mul,parameter_mul_ratio]
  rw [show j (parameter k) = _ from (opposite_parameter k F).symm,← map_mul]
  have frac := algebraMap_eq_mul_ratio (surfaceCenterIdeal k F) (centerCoordinate k F 1) (centerCoordinate k F 0)
  rw [← frac]
  change secondChartEquiv k F (algebraMap _ _ (surfaceProjection k F (X 0))) =
    surfaceChartMap k (oppositeEquation k F) (coeffMap k (X 1))
  rw [secondChartEquiv_coeff,opposite_X,surfaceChartMap_coeff]
  rfl

/-- The second chart has exactly the direction [0:1:0] outside the first
chart on the exceptional fiber. Its residue field is the ground field. -/
theorem outside_first_chart_at_infinity (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (z : PrimeSpectrum (secondSurfaceChart k F))
    (above : surfaceCenterIdeal k F ≤ (affineBlowUp.π _ (coordinateChart k F 1 z)).asIdeal)
    (outside : coordinateChart k F 1 z ∉ (coordinateChart k F 0).opensRange) :
    let F' := oppositeEquation k F
    let w := oppositePoint k F z
    w.asIdeal.comap (surfaceChartMap k F') = centerAt k 0 0 ∧
      Function.Bijective (chartFieldMap k F' w.asIdeal) := by
  let F' := oppositeEquation k F
  let w := oppositePoint k F z
  let e := secondChartEquiv k F
  let J := surfaceCenterIdeal k F
  let y := centerCoordinate k F 1
  let x := centerCoordinate k F 0
  have tmem := (over_center_on_chart J y z).mp above
  have hratio : affineBlowUpAlgebra.ratio J y x ∈ z.asIdeal := by
    by_contra h
    apply outside
    change z ∈ affineBlowUp.chart J y ⁻¹ᵁ (affineBlowUp.chart J x).opensRange
    rw [affineBlowUp.chart_preimage_chart]
    exact h
  have transfer (a : secondSurfaceChart k F) (ha : a ∈ z.asIdeal) : e a ∈ w.asIdeal := by
    change e.symm (e a) ∈ z.asIdeal
    simpa using ha
  have t : surfaceChartMap k F' (parameter k) ∈ w.asIdeal :=
    opposite_parameter k F ▸ transfer _ tmem
  have u : surfaceChartMap k F' (ratio k 1) ∈ w.asIdeal :=
    opposite_first_ratio k F ▸ transfer _ hratio
  have start := opposite_double_line_tangent k F initial
  have v := exceptional_double_line_coordinate k F' start w.asIdeal t
  let q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tq : truncTotal 3 F' = q.equation := by simpa [q,TernaryConicCoefficients.equation] using start
  have nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by simp [q,planeConic]
  let φ := chartFieldMap k F' w.asIdeal
  have u0 : chartValue k F' w.asIdeal (ratio k 1) = 0 := Ideal.algebraMap_residueField_eq_zero.mpr u
  have t0 : chartValue k F' w.asIdeal (parameter k) = 0 := Ideal.algebraMap_residueField_eq_zero.mpr t
  exact rational_chart_residue k _ (surfaceChartMap_surjective_of_double_point k F' q tq nz) w.asIdeal 0 0
    t0 (u0.trans (map_zero φ).symm) (v.trans (map_zero φ).symm)

/-- There is at most one point over the direction at infinity. -/
theorem infinity_point_unique (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (z w : PrimeSpectrum (secondSurfaceChart k F))
    (hz : (oppositePoint k F z).asIdeal.comap (surfaceChartMap k (oppositeEquation k F)) = centerAt k 0 0)
    (hw : (oppositePoint k F w).asIdeal.comap (surfaceChartMap k (oppositeEquation k F)) = centerAt k 0 0) :
    z = w := by
  let q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tq : truncTotal 3 (oppositeEquation k F) = q.equation := by
    simpa [q,TernaryConicCoefficients.equation] using opposite_double_line_tangent k F initial
  have nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by simp [q,planeConic]
  have onto := surfaceChartMap_surjective_of_double_point k _ q tq nz
  apply PrimeSpectrum.comap_injective_of_surjective (secondChartEquiv k F).symm.toRingHom (secondChartEquiv k F).symm.surjective
  apply PrimeSpectrum.ext
  exact Ideal.comap_injective_of_surjective _ onto (hz.trans hw.symm)

end Resolution.Lipman.FormalPointChart
