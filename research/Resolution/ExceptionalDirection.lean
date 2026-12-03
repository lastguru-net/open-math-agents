import research.Resolution.FormalExceptionalConic
import research.Resolution.FormalChartResidue

/-! Equations for a point of the exceptional locus in its own residue field,
including points with nontrivial residue field extensions. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

/-- Every exceptional point of the surface chart lies on the tangent conic
after evaluating in the residue field of that very point. -/
theorem exceptional_direction_on_conic (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0)
    (p : Ideal (surfaceChart k F)) [p.IsPrime] (through : surfaceChartMap k F (parameter k) ∈ p) :
    let v := chartValue k F p
    (q.map (chartFieldMap k F p)).form ![1,v (ratio k 1),v (ratio k 2)] = 0 := by
  let D := surfaceChart k F
  let f := surfaceChartMap k F
  let Q := planeConic q.xx q.xy q.xz q.yy q.yz q.zz
  let π := Ideal.Quotient.mk (Ideal.span {f (parameter k)})
  let v := chartValue k F p
  let ρ := chartFieldMap k F p
  obtain ⟨E,hE⟩ := exceptional_conic_equiv k F q initial nz
  have zero : π (f (planeMap k Q)) = 0 := (hE Q).symm.trans (by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self Q),map_zero])
  have mem := (Ideal.span_singleton_le_iff_mem p).mpr through (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  have kill : v (planeMap k Q) = 0 := (Ideal.algebraMap_residueField_eq_zero (I := p)).mpr mem
  have evalEq : v.comp (planeMap k) = MvPolynomial.eval₂Hom ρ ![v (ratio k 1),v (ratio k 2)] := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [ρ,v,chartFieldMap,chartValue,planeMap,fromPoly]
    · intro i; fin_cases i <;> simp [planeMap,fromPoly]
  have h := (RingHom.congr_fun evalEq Q).symm.trans kill
  simpa [Q,planeConic,TernaryConicCoefficients.map,TernaryConicCoefficients.form,ternaryConic_apply,v,ρ,pow_two,mul_assoc] using h

/-- At every prime of a normalized double-line exceptional fiber the
transverse ratio vanishes, regardless of its residue field. -/
theorem exceptional_double_line_coordinate (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2) (p : Ideal (surfaceChart k F)) [p.IsPrime]
    (through : surfaceChartMap k F (parameter k) ∈ p) : chartValue k F p (ratio k 2) = 0 := by
  let q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tangent : truncTotal 3 F = q.equation := by simpa [q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by simp [q,planeConic]
  have h := exceptional_direction_on_conic k F q tangent nz p through
  simpa [q,TernaryConicCoefficients.map,TernaryConicCoefficients.form,ternaryConic_apply] using h

/-- Persistence of the double line at the geometric lift of an exceptional
point implies that the original point is a rational center. -/
theorem persistent_exceptional_point [PerfectField k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)]
    (p : Ideal (surfaceChart k F)) [p.IsPrime] (through : surfaceChartMap k F (parameter k) ∈ p)
    {G : Series p.ResidueField}
    (step : IsDoubleLineStep p.ResidueField (MvPowerSeries.map (chartFieldMap k F p) F)
      G (some (chartValue k F p (ratio k 1)))) :
    Function.Bijective (chartFieldMap k F p) ∧ ∃ r : k, p.comap (surfaceChartMap k F) = centerAt k r 0 :=
  persistent_double_chart_residue k F initial p ((Ideal.algebraMap_residueField_eq_zero (I := p)).mpr through)
    (exceptional_double_line_coordinate k F initial p through) step

end Resolution.Lipman.FormalPointChart
