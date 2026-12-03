import research.Resolution.FormalCoordinateCharts

/-! Recover which coordinate charts contain a blowup point from the
direction of its center in a permuted chart. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
variable (k : Type*) [Field k]

theorem swapped_parameter (F : Series k) (i : Fin 3) :
    swappedChartEquiv k F i (algebraMap _ _ (surfaceProjection k F (X i))) =
      surfaceChartMap k (swappedEquation k i F) (parameter k) := by
  rw [parameter,surfaceChartMap_coeff,swappedChartEquiv_coeff]
  simp [swappedEquation]

theorem swapped_ratio (F : Series k) (i j : Fin 3) :
    swappedChartEquiv k F i (affineBlowUpAlgebra.ratio _ (centerCoordinate k F i) (centerCoordinate k F j)) =
      surfaceChartMap k (swappedEquation k i F) (ratio k (Equiv.swap 0 i j)) := by
  let f := surfaceChartMap k (swappedEquation k i F)
  have reg : f (parameter k) ∈ nonZeroDivisors _ := by
    change surfaceChartMap k _ (coeffMap k (X 0)) ∈ _
    rw [surfaceChartMap_coeff]
    exact affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  apply (mul_cancel_left_mem_nonZeroDivisors reg).mp
  change f (parameter k) * _ = f (parameter k) * f _
  rw [← map_mul,parameter_mul_ratio,show f (parameter k) = _ from (swapped_parameter k F i).symm,← map_mul]
  rw [← algebraMap_eq_mul_ratio]
  change swappedChartEquiv k F i (algebraMap _ _ (surfaceProjection k F (X j))) =
    surfaceChartMap k _ (coeffMap k (X _))
  rw [swappedChartEquiv_coeff,surfaceChartMap_coeff]
  simp [swappedEquation]

theorem swappedPoint_mem (F : Series k) (i : Fin 3) (z : PrimeSpectrum (coordinateChartRing k F i))
    (a : coordinateChartRing k F i) : swappedChartEquiv k F i a ∈ (swappedPoint k F i z).asIdeal ↔ a ∈ z.asIdeal := by
  change (swappedChartEquiv k F i).symm (swappedChartEquiv k F i a) ∈ z.asIdeal ↔ _
  rw [RingEquiv.symm_apply_apply]

theorem through_swapped_chart (F : Series k) (i : Fin 3) (z : PrimeSpectrum (coordinateChartRing k F i))
    (above : surfaceCenterIdeal k F ≤ (affineBlowUp.π _ (coordinateChart k F i z)).asIdeal) :
    surfaceChartMap k (swappedEquation k i F) (parameter k) ∈ (swappedPoint k F i z).asIdeal := by
  rw [← swapped_parameter,swappedPoint_mem]
  exact (over_center_on_chart _ (centerCoordinate k F i) z).mp above

private theorem ratio_in_center (r s : k) (j : Fin 3) :
    ratio k j ∈ centerAt k r s ↔ (![1,r,s] : Fin 3 → k) j = 0 := by
  fin_cases j
  · have one : ratio k 0 = 1 := (mul_cancel_left_mem_nonZeroDivisors (parameter_regular k)).mp
      (by rw [parameter_mul_ratio,mul_one]; rfl)
    change ratio k 0 ∈ centerAt k r s ↔ (1 : k) = 0
    simp only [one,one_ne_zero,iff_false]
    intro h
    have bad : fromPoly k (1 : Poly k) ∈ centerAt k r s := by simpa using h
    simpa using (mem_centerAt_fromPoly k r s 1).mp bad
  · simpa [fromPoly] using (mem_centerAt_fromPoly k r s (MvPolynomial.X 1))
  · simpa [fromPoly] using (mem_centerAt_fromPoly k r s (MvPolynomial.X 2))

/-- At a rational center in the i-chart the j-chart contains the same point
exactly when its j-th homogeneous coordinate is nonzero. -/
theorem mem_chart_at_swapped_center (F : Series k) (i : Fin 3) (z : PrimeSpectrum (coordinateChartRing k F i))
    (r s : k) (center : (swappedPoint k F i z).asIdeal.comap (surfaceChartMap k (swappedEquation k i F)) = centerAt k r s)
    (j : Fin 3) :
    coordinateChart k F i z ∈ (coordinateChart k F j).opensRange ↔ (![1,r,s] : Fin 3 → k) (Equiv.swap 0 i j) ≠ 0 := by
  let a := affineBlowUpAlgebra.ratio _ (centerCoordinate k F i) (centerCoordinate k F j)
  change z ∈ affineBlowUp.chart _ _ ⁻¹ᵁ (affineBlowUp.chart _ _).opensRange ↔ _
  rw [affineBlowUp.chart_preimage_chart]
  change a ∉ z.asIdeal ↔ _
  apply not_congr
  rw [← swappedPoint_mem k F i z a]
  change swappedChartEquiv k F i (affineBlowUpAlgebra.ratio _ _ _) ∈ _ ↔ _
  rw [swapped_ratio]
  change ratio k _ ∈ (swappedPoint k F i z).asIdeal.comap (surfaceChartMap k _) ↔ _
  rw [center,ratio_in_center]

end Resolution.Lipman.FormalPointChart
