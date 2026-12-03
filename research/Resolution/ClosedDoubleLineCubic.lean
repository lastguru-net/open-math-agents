import research.Resolution.FormalResidueStalk
import research.Resolution.ExceptionalLineDegree
import research.Resolution.ExceptionalLineDegreeSum

/-! The cubic on a normal double-line exceptional chart detects singularity
at each original closed point, including non-rational points. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries

universe u
variable (k : Type u) [Field k] [PerfectField k]

/-- One polynomial of degree at most three detects exactly the singular
closed exceptional points on the chart. The degree of each of their
residue fields is at most the degree of this polynomial. -/
theorem closed_point_exceptional_cubic (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    let h := exceptionalCubic k F
    h ≠ 0 ∧ h.natDegree ≤ 3 ∧ ∀ (p : PrimeSpectrum (surfaceChart k F))
      [p.asIdeal.IsMaximal], surfaceChartMap k F (parameter k) ∈ p.asIdeal →
      let φ := chartFieldMap k F p.asIdeal
      let r := chartValue k F p.asIdeal (ratio k 1)
      ((¬ IsRegularLocalRing (chartStalk k F p)) ↔ (h.map φ).IsRoot r) ∧
      (¬ IsRegularLocalRing (chartStalk k F p) →
        letI := φ.toAlgebra
        letI := φ.toAlgebra.toModule
        Module.finrank k p.asIdeal.ResidueField ≤ h.natDegree) := by
  let h := exceptionalCubic k F
  obtain ⟨nh,deg,criterion⟩ := geometric_exceptional_cubic.{u,u} F initial
  refine ⟨nh,deg,?_⟩
  intro p _ through
  let q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tq : truncTotal 3 F = q.equation := by simpa [q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by simp [q,planeConic]
  have lift := closed_exceptional_stalk_over_residue k F q tq nz p through
  let z := lift.choose
  have center := lift.choose_spec.2.1
  have reg := lift.choose_spec.2.2.2
  have hy := exceptional_double_line_coordinate k F initial p.asIdeal through
  have above := center.trans (congrArg (centerAt _ (chartValue k F p.asIdeal (ratio k 1))) hy)
  have point := criterion p.asIdeal.ResidueField (chartFieldMap k F p.asIdeal)
    (chartValue k F p.asIdeal (ratio k 1)) z above
  have test := reg.not.trans point
  exact ⟨test,fun sing => degree_on_double_exceptional_line k F initial p.asIdeal through h nh (test.mp sing)⟩

theorem closed_double_line_cubic (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    ∃ h : Polynomial k, h ≠ 0 ∧ h.natDegree ≤ 3 ∧ ∀ (p : PrimeSpectrum (surfaceChart k F))
      [p.asIdeal.IsMaximal], surfaceChartMap k F (parameter k) ∈ p.asIdeal →
      let φ := chartFieldMap k F p.asIdeal
      let r := chartValue k F p.asIdeal (ratio k 1)
      ((¬ IsRegularLocalRing (chartStalk k F p)) ↔ (h.map φ).IsRoot r) ∧
      (¬ IsRegularLocalRing (chartStalk k F p) →
        letI := φ.toAlgebra
        letI := φ.toAlgebra.toModule
        Module.finrank k p.asIdeal.ResidueField ≤ h.natDegree) := by
  exact ⟨exceptionalCubic k F, closed_point_exceptional_cubic k F initial⟩

/-- Among all scheme points over the closed point on this chart, singularity
is cut out by one nonzero polynomial in the first direction ratio. -/
theorem singular_locus_exceptional_cubic (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    let h := exceptionalCubic k F
    h ≠ 0 ∧ h.natDegree ≤ 3 ∧ ∀ (p : PrimeSpectrum (surfaceChart k F)),
      surfaceChartMap k F (parameter k) ∈ p.asIdeal →
      ((¬ IsRegularLocalRing (chartStalk k F p)) ↔ lineChartMap k F h ∈ p.asIdeal) := by
  let h := exceptionalCubic k F
  obtain ⟨nh,deg,criterion⟩ := closed_point_exceptional_cubic k F initial
  refine ⟨nh,deg,?_⟩
  intro p through
  have membership : lineChartMap k F h ∈ p.asIdeal ↔
      (h.map (chartFieldMap k F p.asIdeal)).IsRoot (chartValue k F p.asIdeal (ratio k 1)) := by
    rw [← Ideal.algebraMap_residueField_eq_zero]
    exact (congrArg (· = 0) (RingHom.congr_fun (lineChartMap_value k F p.asIdeal) h)).to_iff.trans
      (by simp only [Polynomial.IsRoot,Polynomial.eval_map]; rfl)
  constructor
  · intro singular
    let := singular_double_line_point_is_closed k F initial p through singular
    exact membership.mpr ((criterion p through).1.mp singular)
  · intro mem
    have nonzero : p.asIdeal.comap (lineChartMap k F) ≠ ⊥ := by
      intro eq
      exact nh (Ideal.mem_bot.mp (eq.le (show h ∈ p.asIdeal.comap (lineChartMap k F) from mem)))
    let := maximal_of_nonzero_line_contraction k F initial p.asIdeal through nonzero
    exact (criterion p through).1.mpr (membership.mp mem)

theorem singular_double_line_chart_locus (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    ∃ h : Polynomial k, h ≠ 0 ∧ h.natDegree ≤ 3 ∧ ∀ (p : PrimeSpectrum (surfaceChart k F)),
      surfaceChartMap k F (parameter k) ∈ p.asIdeal →
      ((¬ IsRegularLocalRing (chartStalk k F p)) ↔ lineChartMap k F h ∈ p.asIdeal) := by
  exact ⟨exceptionalCubic k F, singular_locus_exceptional_cubic k F initial⟩

/-- There are at most three singular exceptional scheme points on the
chart. Even the sum of their residue degrees is at most three. -/
theorem finite_singular_double_line_chart (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    let S := {z : PrimeSpectrum (surfaceChart k F) //
      surfaceChartMap k F (parameter k) ∈ z.asIdeal ∧ ¬ IsRegularLocalRing (chartStalk k F z)}
    ∃ _ : Fintype S, Fintype.card S ≤ 3 ∧
      ∑ z : S, residueMapDegree (chartFieldMap k F z.val.asIdeal) ≤ 3 := by
  let S := {z : PrimeSpectrum (surfaceChart k F) //
    surfaceChartMap k F (parameter k) ∈ z.asIdeal ∧ ¬ IsRegularLocalRing (chartStalk k F z)}
  obtain ⟨h,nh,deg,criterion⟩ := singular_double_line_chart_locus k F initial
  have H := degree_sum_on_exceptional_line k F initial (Subtype.val : S → _) Subtype.val_injective
    (fun z => z.property.1) h nh (fun z => (criterion z.val z.property.1).mp z.property.2)
  exact ⟨H.choose,H.choose_spec.1.trans deg,H.choose_spec.2.trans deg⟩

end Resolution.Lipman.FormalPointChart
