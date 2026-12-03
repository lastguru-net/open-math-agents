import research.Resolution.QuadraticPointFiberTermination
import research.Resolution.NormalityOnBlowupFiber

/-! The normality assumption on charts in the formal double-point
termination argument follows from normality of the completed local models. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u

/-- A double-line chart is normal if the starting surface is normal and
the completed stalks at its closed singular exceptional points are normal.
No restriction on the residue degree is needed. -/
theorem normal_double_line_chart_of_completed_stalks (k : Type u) [Field k] [PerfectField k]
    (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (Surface k F)] [IsIntegrallyClosed (Surface k F)]
    (analytic : ∀ (z : PrimeSpectrum (surfaceChart k F)) [z.asIdeal.IsMaximal],
      SingularOnFiber k F (coordinateChart k F 0 z) →
      let L := chartStalk k F z
      IsDomain (AdicCompletion (R := L) (maximalIdeal L) L) ∧ IsIntegrallyClosed (AdicCompletion (R := L) (maximalIdeal L) L)) :
    IsDomain (surfaceChart k F) ∧ IsIntegrallyClosed (surfaceChart k F) := by
  let : IsLocalRing (Surface k F) := IsLocalRing.of_surjective' (surfaceProjection k F) Ideal.Quotient.mk_surjective
  have na := (double_line_surface k initial).2.2
  let Q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tq : truncTotal 3 F = Q.equation := by simpa [Q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic Q.xx Q.xy Q.xz Q.yy Q.yz Q.zz ≠ 0 := by simp [Q,planeConic]
  let := chart_noetherian k
  let : IsNoetherianRing (surfaceChart k F) := isNoetherianRing_of_surjective _ _ (surfaceChartMap k F)
    (surfaceChartMap_surjective_of_double_point k F Q tq nz)
  apply normal_chart_of_analytic_normality_on_fiber (surfaceCenterIdeal k F) (surfaceProjection k F (X 0)) na
  intro p hp through sing
  let z : PrimeSpectrum (surfaceChart k F) := ⟨p,hp.isPrime⟩
  let e := openChartStalk (B := surfaceChart k F) (coordinateChart k F 0) z
  have hs : ¬ IsRegularLocalRing (chartStalk k F z) := fun h => sing (IsRegularLocalRing.of_ringEquiv e)
  have above := (over_center_on_chart _ (centerCoordinate k F 0) z).mpr through
  obtain ⟨d,n⟩ := @analytic z hp ⟨above,hs⟩
  obtain ⟨C⟩ := completion_local_equiv e
  exact ⟨C.symm.injective.isDomain C.symm.toRingHom,IsIntegrallyClosed.of_equiv C⟩

/-- Every formal surface double point has a finite bound for reaching
regular stalks throughout the exceptional fibers, provided its family of
completed local equations stays normal at singular blowup points. Normality
of the affine charts is a consequence. -/
theorem regular_fibers_of_normal_quadratic_models
    (models : ∀ (K : Type u) [Field K], Set (Series K))
    (normal : ∀ (K : Type u) [Field K] [PerfectField K], ∀ F ∈ models K,
      IsDomain (Surface K F) ∧ IsIntegrallyClosed (Surface K F))
    (closed : ∀ (K : Type u) [Field K] [PerfectField K], ∀ F ∈ models K, ∀ p, SingularOnFiber K F p →
      let L := (affineBlowUp (surfaceCenterIdeal K F)).presheaf.stalk p
      ∀ (K' : Type u) [Field K'] [PerfectField K'] (G : Series K'),
        Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* Surface K' G) → G ∈ models K')
    (k : Type u) [Field k] [PerfectField k] (F : Series k)
    (model : ∀ G : Series k, Nonempty (Surface k F ≃+* Surface k G) → G ∈ models k)
    (q : TernaryConicCoefficients k) (initial : truncTotal 3 F = q.equation)
    (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) :
    ∃ n, RegularFormalFibers n k F := by
  apply regular_fibers_of_quadratic_tangent models normal _ closed k F model q initial nz
  intro K field perfect f hf tan
  obtain ⟨dom,norm⟩ := normal K f hf
  apply normal_double_line_chart_of_completed_stalks K f tan
  intro z max sing
  have through := (first_chart_over K f z).mp sing.1
  obtain ⟨perf,H,_,⟨E⟩,_,_⟩ := closed_double_line_stalk_presentation K f tan z through sing.2
  have hH := @closed K field perfect f hf _ sing z.asIdeal.ResidueField _ perf H ⟨E⟩
  obtain ⟨d,n⟩ := @normal z.asIdeal.ResidueField _ perf H hH
  exact ⟨E.injective.isDomain E.toRingHom,IsIntegrallyClosed.of_equiv E.symm⟩

end Resolution.Lipman.FormalPointChart
