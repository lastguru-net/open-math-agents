import research.Resolution.FormalDoubleLineSecondChart

/-! The exceptional fiber of a formal double point with tangent plane z² = 0
is covered by the x- and y-charts of the point blowup. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
open CategoryTheory
variable (k : Type*) [Field k]

abbrev surfaceCenterIdeal (F : Series k) := (maximalIdeal (Series k)).map (surfaceProjection k F)

abbrev centerCoordinate (F : Series k) (i : Fin 3) : surfaceCenterIdeal k F :=
  ⟨surfaceProjection k F (X i),Ideal.mem_map_of_mem _ (variable_mem k i)⟩

abbrev coordinateChart (F : Series k) (i : Fin 3) :=
  affineBlowUp.chart (surfaceCenterIdeal k F) (centerCoordinate k F i)

/-- The inverse image of the center in the chart of a is cut out by a. -/
theorem over_center_on_chart {R : Type*} [CommRing R] (J : Ideal R) (a : J)
    (z : PrimeSpectrum (affineBlowUpAlgebra J a)) :
    J ≤ ((affineBlowUp.π J) ((affineBlowUp.chart J a) z)).asIdeal ↔
      algebraMap R (affineBlowUpAlgebra J a) a ∈ z.asIdeal := by
  have base := congrArg (fun f : (AlgebraicGeometry.Spec (.of (affineBlowUpAlgebra J a))) ⟶ _ => f z)
    (affineBlowUp.chart_π J a)
  change J ≤ ((affineBlowUp.π J) ((affineBlowUp.chart J a) z)).asIdeal ↔ _
  rw [show (affineBlowUp.π J) ((affineBlowUp.chart J a) z) = _ from base]
  change J ≤ z.asIdeal.comap (algebraMap R _) ↔ _
  rw [← Ideal.map_le_iff_le_comap,affineBlowUpAlgebra.map_algebraMap_eq_span_singleton a.property,
    Ideal.span_singleton_le_iff_mem]

/-- If a^n belongs to J^(n+1), the a-chart misses the exceptional fiber. -/
theorem chart_parameter_unit_of_extra_order {R : Type*} [CommRing R] (J : Ideal R)
    (a : J) (n : ℕ) (high : (a : R)^n ∈ J^(n+1)) :
    IsUnit (algebraMap R (affineBlowUpAlgebra J a) a) := by
  let f := algebraMap R (affineBlowUpAlgebra J a)
  let t := f a
  have reg : t ∈ nonZeroDivisors _ := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  have h := Ideal.mem_map_of_mem f high
  rw [map_pow,Ideal.map_pow,affineBlowUpAlgebra.map_algebraMap_eq_span_singleton a.property,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  obtain ⟨c,hc⟩ := h
  apply isUnit_iff_exists_inv.mpr
  refine ⟨c,(mul_cancel_left_mem_nonZeroDivisors (pow_mem reg n)).mp ?_⟩
  change t^n * (t*c) = t^n * 1
  rw [mul_one,← mul_assoc,← pow_succ]
  exact hc.symm

theorem third_chart_parameter_unit (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2) :
    let a := centerCoordinate k F 2
    IsUnit (algebraMap _ (affineBlowUpAlgebra (surfaceCenterIdeal k F) a) a.val) := by
  apply chart_parameter_unit_of_extra_order _ _ 2
  have err := Ideal.mem_map_of_mem (surfaceProjection k F) (sub_truncTotal_mem_maximalIdeal_pow F 3)
  have vanish : surfaceProjection k F F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [Ideal.map_pow,initial,map_sub,vanish,zero_sub] at err
  simpa [centerCoordinate,surfaceCenterIdeal] using err

/-- Every scheme point in the exceptional fiber occurs on one of the first
two coordinate charts. -/
theorem double_line_fiber_cover (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (p : affineBlowUp (surfaceCenterIdeal k F))
    (above : surfaceCenterIdeal k F ≤ (affineBlowUp.π _ p).asIdeal) :
    p ∈ (coordinateChart k F 0).opensRange ∨ p ∈ (coordinateChart k F 1).opensRange := by
  let J := surfaceCenterIdeal k F
  let s := Set.range fun i : Fin 3 => surfaceProjection k F (X i)
  have span : Ideal.span s = J := by
    change _ = (maximalIdeal (Series k)).map _
    rw [maximalIdeal_eq_span_range_X,Ideal.map_span,← Set.range_comp]
    rfl
  obtain ⟨⟨y,i,hi⟩,mem⟩ := affineBlowUp.exists_mem_opensRange_chart_of_span_eq J s span p
  subst y
  fin_cases i
  · exact Or.inl mem
  · exact Or.inr mem
  · obtain ⟨z,rfl⟩ := mem
    have inPrime := (over_center_on_chart J (centerCoordinate k F 2) z).mp above
    exact False.elim (z.isPrime.ne_top (z.asIdeal.eq_top_of_isUnit_mem inPrime (third_chart_parameter_unit k F initial)))

end Resolution.Lipman.FormalPointChart
