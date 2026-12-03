import research.Resolution.ClosedDoubleLineCubic

/-! Strict-transform equations at singular scheme points of a normal
double-line chart. A repeated double line singles out a rational point
of the original chart. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u

private theorem perfect_of_finite_field_map {k K : Type*} [Field k] [Field K] [PerfectField k]
    (φ : k →+* K) (fin : φ.Finite) : PerfectField K := by
  let : Algebra k K := φ.toAlgebra
  let : FiniteDimensional k K := fin
  exact Algebra.IsAlgebraic.perfectField k

/-- The residue field at a singular exceptional point of the double-line
chart is a finite extension of the perfect coefficient field. -/
theorem perfect_double_line_residue (k : Type u) [Field k] [PerfectField k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)]
    (p : PrimeSpectrum (surfaceChart k F)) (through : surfaceChartMap k F (parameter k) ∈ p.asIdeal)
    (singular : ¬ IsRegularLocalRing (chartStalk k F p)) : PerfectField p.asIdeal.ResidueField := by
  let Q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tq : truncTotal 3 F = Q.equation := by simpa [Q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic Q.xx Q.xy Q.xz Q.yy Q.yz Q.zz ≠ 0 := by simp [Q,planeConic]
  let := singular_double_line_point_is_closed k F initial p through singular
  exact perfect_of_finite_field_map _ (finite_exceptional_residue k F Q tq nz p.asIdeal through).2

private theorem successor_at_residue_lift {k K : Type*} [Field k] [Field K]
    (F : Series k) (p : PrimeSpectrum (surfaceChart k F)) (G : Series K) (r : K)
    (base : truncTotal 3 G = (MvPolynomial.X 2)^2) (lift : HasLiftAtDirection F G p r 0)
    (singular : ¬ IsRegularLocalRing (chartStalk k F p)) (P : Prop)
    (descend : ∀ (H : Series K) (q : TernaryConicCoefficients K),
      formalBlowupSubstitution K (shear K r 0 G) = (X 0 : Series K)^2 * H →
      truncTotal 3 H = q.equation → q.IsDoubleLine → P) :
    let L := chartStalk k F p
    ∃ (H : Series K) (q : TernaryConicCoefficients K),
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series K ⧸ Ideal.span {H})) ∧
      formalBlowupSubstitution K (shear K r 0 G) = (X 0 : Series K)^2 * H ∧
      truncTotal 3 H = q.equation ∧ q.yy = 0 ∧ q.yz = 0 ∧ q.zz = 1 ∧ (q.IsDoubleLine → P) := by
  obtain ⟨z,_,above,⟨M⟩,reg⟩ := lift
  obtain ⟨H,q,⟨E⟩,chart,tangent,yy,yz,zz⟩ := next_equation_on_double_line K G base r z above
    (reg.not.mp singular)
  exact ⟨H,q,⟨M.trans E⟩,chart,tangent,yy,yz,zz,descend H q chart tangent⟩

/-- Even when the chart has not been shown normal, the completed stalk
at each closed singular exceptional point has a quadratic presentation
over its own finite, perfect residue field. -/
theorem closed_double_line_stalk_presentation (k : Type u) [Field k] [PerfectField k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2) (p : PrimeSpectrum (surfaceChart k F)) [p.asIdeal.IsMaximal]
    (through : surfaceChartMap k F (parameter k) ∈ p.asIdeal) (singular : ¬ IsRegularLocalRing (chartStalk k F p)) :
    let K := p.asIdeal.ResidueField
    let L := chartStalk k F p
    PerfectField K ∧ ∃ (H : Series K) (q : TernaryConicCoefficients K),
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series K ⧸ Ideal.span {H})) ∧
      truncTotal 3 H = q.equation ∧ q.zz = 1 := by
  let K := p.asIdeal.ResidueField
  let φ := chartFieldMap k F p.asIdeal
  let F' := MvPowerSeries.map φ F
  let r := chartValue k F p.asIdeal (ratio k 1)
  let Q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tq : truncTotal 3 F = Q.equation := by simpa [Q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic Q.xx Q.xy Q.xz Q.yy Q.yz Q.zz ≠ 0 := by simp [Q,planeConic]
  have lift := closed_exceptional_stalk_over_residue k F Q tq nz p through
  have hy := exceptional_double_line_coordinate k F initial p.asIdeal through
  have above := (congrArg (HasLiftAtDirection F F' p r) hy).mp lift
  have base : truncTotal 3 F' = (MvPolynomial.X 2)^2 := by simp [F',map_truncation,initial]
  obtain ⟨H,q,e,_,tangent,_,_,zz,_⟩ := successor_at_residue_lift F p F' r base above singular True
    (fun _ _ _ _ _ => trivial)
  exact ⟨perfect_of_finite_field_map φ (finite_exceptional_residue k F Q tq nz p.asIdeal through).2,
    H,q,e,tangent,zz⟩

/-- At every singular exceptional point the completed stalk has the next
quadratic equation over its own residue field. If the double line persists,
the residue map is an isomorphism and the point is the unique possible
repeated-root direction in the original affine chart. -/
theorem singular_double_line_successor (k : Type u) [Field k] [PerfectField k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    ∃ h : Polynomial k, h ≠ 0 ∧ h.natDegree ≤ 3 ∧ ∀ (p : PrimeSpectrum (surfaceChart k F)),
      surfaceChartMap k F (parameter k) ∈ p.asIdeal → ¬ IsRegularLocalRing (chartStalk k F p) →
      let K := p.asIdeal.ResidueField
      let φ := chartFieldMap k F p.asIdeal
      let r := chartValue k F p.asIdeal (ratio k 1)
      let L := chartStalk k F p
      ∃ (H : Series K) (q : TernaryConicCoefficients K),
        Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series K ⧸ Ideal.span {H})) ∧
        formalBlowupSubstitution K (shear K r 0 (MvPowerSeries.map φ F)) = (X 0 : Series K) ^ 2 * H ∧
        truncTotal 3 H = q.equation ∧ q.yy = 0 ∧ q.yz = 0 ∧ q.zz = 1 ∧
        (q.IsDoubleLine → Function.Bijective φ ∧ ∃ a : k,
          p.asIdeal.comap (surfaceChartMap k F) = centerAt k a 0 ∧ φ a = r ∧
          (Polynomial.X - Polynomial.C a)^2 ∣ h ∧ ∀ s : k, (Polynomial.X - Polynomial.C s)^2 ∣ h → s = a) := by
  obtain ⟨h,nh,deg,coordinate⟩ := normal_double_line_repeated_coordinate.{u,u} k F initial
  refine ⟨h,nh,deg,?_⟩
  intro p through singular
  let K := p.asIdeal.ResidueField
  let φ := chartFieldMap k F p.asIdeal
  let v := chartValue k F p.asIdeal
  let r := v (ratio k 1)
  let F' := MvPowerSeries.map φ F
  let Q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tq : truncTotal 3 F = Q.equation := by simpa [Q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic Q.xx Q.xy Q.xz Q.yy Q.yz Q.zz ≠ 0 := by simp [Q,planeConic]
  let := singular_double_line_point_is_closed k F initial p through singular
  have lift := closed_exceptional_stalk_over_residue k F Q tq nz p through
  have hy : v (ratio k 2) = 0 := exceptional_double_line_coordinate k F initial p.asIdeal through
  have above := (congrArg (HasLiftAtDirection F F' p r) hy).mp lift
  have base : truncTotal 3 F' = (MvPolynomial.X 2)^2 := by simp [F',map_truncation,initial]
  refine successor_at_residue_lift F p F' r base above singular (Function.Bijective φ ∧
    ∃ a : k, p.asIdeal.comap (surfaceChartMap k F) = centerAt k a 0 ∧ φ a = r ∧
      (Polynomial.X - Polynomial.C a)^2 ∣ h ∧ ∀ s : k, (Polynomial.X - Polynomial.C s)^2 ∣ h → s = a) ?_
  intro H q chart tangent double
  obtain ⟨a,ha,root,unique⟩ := @coordinate K _ φ.toAlgebra r H q chart tangent double
  have exc : v (parameter k) = 0 := Ideal.algebraMap_residueField_eq_zero.mpr through
  obtain ⟨center,bijection⟩ := rational_chart_residue k _ (surfaceChartMap_surjective_of_double_point k F Q tq nz)
    p.asIdeal a 0 exc ha.symm (hy.trans (map_zero φ).symm)
  exact ⟨bijection,a,center,ha,root,unique⟩

/-- Two original scheme points whose strict transforms both retain a double
line coincide, even when their residue fields are initially unspecified. -/
theorem persistent_double_line_point_unique (k : Type u) [Field k] [PerfectField k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    let persists (p : PrimeSpectrum (surfaceChart k F)) :=
      surfaceChartMap k F (parameter k) ∈ p.asIdeal ∧
      ∃ G : Series p.asIdeal.ResidueField,
        IsDoubleLineStep p.asIdeal.ResidueField (MvPowerSeries.map (chartFieldMap k F p.asIdeal) F)
          G (some (chartValue k F p.asIdeal (ratio k 1)))
    ∀ p w, persists p → persists w → p = w := by
  intro persists
  let Q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tq : truncTotal 3 F = Q.equation := by simpa [Q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic Q.xx Q.xy Q.xz Q.yy Q.yz Q.zz ≠ 0 := by simp [Q,planeConic]
  have onto := surfaceChartMap_surjective_of_double_point k F Q tq nz
  obtain ⟨h,_,_,coord⟩ := normal_double_line_repeated_coordinate.{u,u} k F initial
  have center (p : PrimeSpectrum (surfaceChart k F)) (hp : persists p) :
      ∃ a : k, p.asIdeal.comap (surfaceChartMap k F) = centerAt k a 0 ∧
        (Polynomial.X - Polynomial.C a)^2 ∣ h ∧ ∀ s : k, (Polynomial.X - Polynomial.C s)^2 ∣ h → s = a := by
    obtain ⟨through,G,H,q,s,chart,tangent,double,_⟩ := hp
    let K := p.asIdeal.ResidueField
    let φ := chartFieldMap k F p.asIdeal
    let v := chartValue k F p.asIdeal
    obtain ⟨a,ha,root,unique⟩ := @coord K _ φ.toAlgebra (v (ratio k 1)) H q chart tangent double
    have exc : v (parameter k) = 0 := Ideal.algebraMap_residueField_eq_zero.mpr through
    have hy : v (ratio k 2) = 0 := exceptional_double_line_coordinate k F initial p.asIdeal through
    have same := (rational_chart_residue k _ onto p.asIdeal a 0 exc ha.symm (hy.trans (map_zero φ).symm)).1
    exact ⟨a,same,root,unique⟩
  intro p w hp hw
  obtain ⟨a,pa,_,unique⟩ := center p hp
  obtain ⟨b,wb,br,_⟩ := center w hw
  apply PrimeSpectrum.ext
  apply Ideal.comap_injective_of_surjective _ onto
  rw [pa,wb,unique b br]

end Resolution.Lipman.FormalPointChart
