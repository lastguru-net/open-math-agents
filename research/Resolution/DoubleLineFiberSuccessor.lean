import research.Resolution.DoubleLineSingularFiber
import research.Resolution.ClosedDoubleLineSuccessor

/-! Completed equations of the singular points of the full exceptional
fiber. At most one point can retain a double-line tangent. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

private abbrev FiniteDoubleStep (F : Series k) (z : PrimeSpectrum (surfaceChart k F)) : Prop :=
  surfaceChartMap k F (parameter k) ∈ z.asIdeal ∧
    ∃ G : Series z.asIdeal.ResidueField,
      IsDoubleLineStep z.asIdeal.ResidueField (MvPowerSeries.map (chartFieldMap k F z.asIdeal) F) G
        (some (chartValue k F z.asIdeal (ratio k 1)))

/-- A point where the strict transform has another double-line tangent, in
the two disjoint coordinate parts of the exceptional fiber. -/
def DoubleLinePersistsAt (F : Series k) (p : affineBlowUp (surfaceCenterIdeal k F)) : Prop :=
  (∃ z, coordinateChart k F 0 z = p ∧ FiniteDoubleStep k F z) ∨
  (∃ z, coordinateChart k F 1 z = p ∧
    (oppositePoint k F z).asIdeal.comap (surfaceChartMap k (oppositeEquation k F)) = centerAt k 0 0 ∧
    ∃ G, IsDoubleLineStep k F G none)

private theorem incompatible_steps (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (nz : exceptionalCubic k F ≠ 0) (z : PrimeSpectrum (surfaceChart k F)) (finite : FiniteDoubleStep k F z)
    (G : Series k) (infinite : IsDoubleLineStep k F G none) : False := by
  obtain ⟨H,q,_,chart,tangent,double,_⟩ := infinite
  have zeros := double_at_infinity k initial chart q tangent double
  have low : (exceptionalCubic k F).natDegree ≤ 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rcases (show n = 2 ∨ n = 3 ∨ 3 < n by omega) with rfl | rfl | beyond
    · exact zeros.2
    · exact zeros.1
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_cone _ 3).trans_lt beyond)
  let K := z.asIdeal.ResidueField
  let φ := chartFieldMap k F z.asIdeal
  let F' := MvPowerSeries.map φ F
  obtain ⟨b,c,pres⟩ := canonical_cubic_chart k F initial
  have eq : exceptionalCubic K F' = (exceptionalCubic k F).map φ :=
    conePlane_chart_cubic _ _ _ _ (cubic_after_extension φ F _ b c pres)
  have base : truncTotal 3 F' = (MvPolynomial.X 2)^2 := by simp [F',map_truncation,initial]
  have nz' : exceptionalCubic K F' ≠ 0 := eq ▸ (Polynomial.map_ne_zero_iff φ.injective).mpr nz
  have low' : (exceptionalCubic K F').natDegree ≤ 1 := eq ▸ Polynomial.natDegree_map_le.trans low
  obtain ⟨_,_,H',q',_,chart',tangent',double',_⟩ := finite
  exact finite_nondouble_of_degree_le_one K base nz' low' _ chart' q' tangent' double'

/-- Across the whole blowup, two points retaining a double line coincide. -/
theorem unique_double_line_on_fiber [PerfectField k] (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)]
    {p w : affineBlowUp (surfaceCenterIdeal k F)} (hp : DoubleLinePersistsAt k F p)
    (hw : DoubleLinePersistsAt k F w) : p = w := by
  have exclude := incompatible_steps k F initial (canonical_cubic_nonzero k F initial)
  rcases hp with ⟨z,rfl,hz⟩ | ⟨z,rfl,hz,G,sg⟩ <;> rcases hw with ⟨v,rfl,hv⟩ | ⟨v,rfl,hv,H,sh⟩
  · exact congrArg (fun z => coordinateChart k F 0 z) (persistent_double_line_point_unique k F initial _ _ hz hv)
  · exact (exclude z hz H sh).elim
  · exact (exclude v hv G sg).elim
  · exact congrArg (fun z => coordinateChart k F 1 z) (infinity_point_unique k F initial _ _ hz hv)

/-- At each singular point, a quadratic equation for the completed stalk
has a nondouble tangent unless the point is the unique possible persistent
point. The coefficient field is the chart residue field at finite coordinates
and the ground field at infinity. -/
theorem completed_conic_on_double_line_fiber [PerfectField k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)]
    (p : affineBlowUp (surfaceCenterIdeal k F)) (hp : SingularOnFiber k F p) :
    let L := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p
    ∃ (K : Type u) (_ : Field K) (H : Series K) (q : TernaryConicCoefficients K),
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series K ⧸ Ideal.span {H})) ∧
      truncTotal 3 H = q.equation ∧ q.yy = 0 ∧ q.yz = 0 ∧ q.zz = 1 ∧
      (q.IsDoubleLine → DoubleLinePersistsAt k F p) := by
  by_cases first : p ∈ (coordinateChart k F 0).opensRange
  · obtain ⟨(z : PrimeSpectrum (surfaceChart k F)),rfl⟩ := first
    have mem := (over_center_on_chart _ (centerCoordinate k F 0) z).mp hp.1
    have through : surfaceChartMap k F (parameter k) ∈ z.asIdeal := by rwa [parameter,surfaceChartMap_coeff]
    obtain ⟨_,_,_,successor⟩ := singular_double_line_successor k F initial
    obtain ⟨H,q,E,chart,tangent,yy,yz,zz,_⟩ := successor z through hp.2
    refine ⟨z.asIdeal.ResidueField,inferInstance,H,q,E,tangent,yy,yz,zz,fun double => Or.inl ⟨z,rfl,through,?_⟩⟩
    exact ⟨_,H,q,0,chart,tangent,double,rfl⟩
  · obtain ⟨z,rfl⟩ := (double_line_fiber_cover k F initial p hp.1).resolve_left first
    obtain ⟨above,_⟩ := outside_first_chart_at_infinity k F initial z hp.1 first
    obtain ⟨e⟩ := second_chart_stalk_equiv k F z
    have sing : ¬ IsRegularLocalRing (chartStalk k (oppositeEquation k F) (oppositePoint k F z)) :=
      fun reg => hp.2 (IsRegularLocalRing.of_ringEquiv e.symm)
    obtain ⟨H,q,⟨E⟩,chart,tangent,yy,yz,zz⟩ := next_equation_on_double_line k _ (opposite_double_line_tangent k F initial)
      0 _ above sing
    obtain ⟨M⟩ := completion_local_equiv e
    refine ⟨k,inferInstance,H,q,⟨M.trans E⟩,tangent,yy,yz,zz,fun double => Or.inr ⟨z,rfl,above,?_⟩⟩
    exact ⟨_,H,q,0,chart,tangent,double,rfl⟩

end Resolution.Lipman.FormalPointChart
