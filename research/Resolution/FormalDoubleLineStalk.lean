import research.Resolution.FormalDoubleLineRepeatedRoot

/-! Quadratic equations at singular geometric stalks above a double line, and
descent of the coordinate at which the double line can persist. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u v
variable (k : Type u) [Field k]

/-- At every singular stalk on the affine exceptional line the completion has
a quadratic equation with binary part z². The divided equation is computed
in coordinates centered at the chosen direction. -/
theorem next_equation_on_double_line (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (r : k) (z : PrimeSpectrum (surfaceChart k F))
    (above : z.asIdeal.comap (surfaceChartMap k F) = centerAt k r 0)
    (singular : ¬ IsRegularLocalRing (chartStalk k F z)) :
    let L := chartStalk k F z
    ∃ (H : Series k) (q : TernaryConicCoefficients k),
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series k ⧸ Ideal.span {H})) ∧
      formalBlowupSubstitution k (shear k r 0 F) = X 0^2*H ∧ truncTotal 3 H = q.equation ∧
      q.yy = 0 ∧ q.yz = 0 ∧ q.zz = 1 := by
  let Q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have base : truncTotal 3 F = Q.equation := by simpa [Q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic Q.xx Q.xy Q.xz Q.yy Q.yz Q.zz ≠ 0 := by simp [Q,planeConic,MvPolynomial.X_ne_zero]
  have same : shiftedConic k Q r 0 = Q := by
    simp [Q,shiftedConic,TernaryConicCoefficients.form,ternaryConic_apply]
  have shift := trunc_shear_of_tangent k F Q r 0 base
  rw [same] at shift
  obtain ⟨z',hc,⟨e⟩⟩ := stalk_at_rational_direction k F r 0 z above
  have still : ¬ IsRegularLocalRing (chartStalk k (shear k r 0 F) z') := fun h =>
    singular (IsRegularLocalRing.of_ringEquiv e.symm)
  obtain ⟨H,q,⟨E⟩,chart,tangent,_,_,bin,_⟩ :=
    next_equation_at_singular_stalk k _ Q shift nz rfl z' hc still
  obtain ⟨M⟩ := completion_local_equiv e
  exact ⟨H,q,⟨M.trans E⟩,chart,tangent,bin.1.symm,bin.2.1.symm,bin.2.2.symm⟩

/-- A singular geometric stalk on a normal double-line chart has an explicit
completed equation. If its quadratic part is a double line again, its exceptional
coordinate is the unique repeated root of a single base-field cubic. -/
theorem normal_double_line_geometric_stalk [PerfectField k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    ∃ h : Polynomial k, h ≠ 0 ∧ h.natDegree ≤ 3 ∧ ∀ (K : Type v) [Field K] [Algebra k K] (r : K),
      let F' := MvPowerSeries.map (algebraMap k K) F
      ∀ z : PrimeSpectrum (surfaceChart K F'), z.asIdeal.comap (surfaceChartMap K F') = centerAt K r 0 →
        (¬ IsRegularLocalRing (chartStalk K F' z)) →
        let L := chartStalk K F' z
        ∃ (H : Series K) (q : TernaryConicCoefficients K),
          Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series K ⧸ Ideal.span {H})) ∧
          truncTotal 3 H = q.equation ∧ q.yy = 0 ∧ q.yz = 0 ∧ q.zz = 1 ∧
          (q.IsDoubleLine → ∃ a : k, algebraMap k K a = r ∧ (Polynomial.X - Polynomial.C a)^2 ∣ h ∧
            ∀ s : k, (Polynomial.X - Polynomial.C s)^2 ∣ h → s = a) := by
  obtain ⟨h,nh,deg,coordinate⟩ := normal_double_line_repeated_coordinate.{u,v} k F initial
  refine ⟨h,nh,deg,?_⟩
  intro K _ _ r F' z above singular
  have base : truncTotal 3 F' = (MvPolynomial.X 2)^2 := by
    simp [F',map_truncation,initial]
  obtain ⟨H,q,E,chart,tangent,yy,yz,zz⟩ := next_equation_on_double_line K F' base r z above singular
  exact ⟨H,q,E,tangent,yy,yz,zz,coordinate K r H q chart tangent⟩

end Resolution.Lipman.FormalPointChart
