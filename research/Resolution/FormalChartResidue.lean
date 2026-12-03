import research.Resolution.FormalDoubleLineDescent
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Recover the residue field and the center of an exceptional point from
its two affine direction coordinates. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u v
variable (k : Type u) [Field k]

/-- At a point of the exceptional plane, every chart function has the
residue of a polynomial in the two direction coordinates. -/
private theorem polynomial_value {K : Type v} [Field K] (v : Ring k →+* K)
    (exceptional : v (parameter k) = 0) (z : Ring k) :
    let ρ := v.comp ((coeffMap k).comp MvPowerSeries.C)
    ∃ P : Poly k, z - fromPoly k P ∈ Ideal.span {parameter k} ∧
      v z = MvPolynomial.eval₂Hom ρ ![0,v (ratio k 1),v (ratio k 2)] P := by
  let ρ := v.comp ((coeffMap k).comp MvPowerSeries.C)
  have pol : v.comp (fromPoly k) = MvPolynomial.eval₂Hom ρ ![0,v (ratio k 1),v (ratio k 2)] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [fromPoly,ρ]
    · intro i
      fin_cases i <;> simp [fromPoly,exceptional]
  obtain ⟨P,hP⟩ := polynomial_representative k 1 z
  rw [pow_one] at hP
  have le : Ideal.span {parameter k} ≤ RingHom.ker v :=
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr exceptional)
  have hz : v z = v (fromPoly k P) := sub_eq_zero.mp (by simpa using RingHom.mem_ker.mp (le hP))
  exact ⟨P,hP,hz.trans (RingHom.congr_fun pol P)⟩

private theorem residue_onto_of_chart_values {D : Type*} [CommRing D] (p : Ideal D) [p.IsPrime]
    (ρ : k →+* p.ResidueField) (coeff : ∀ x : D, ∃ c : k, ρ c = algebraMap D p.ResidueField x) :
    Function.Surjective ρ := by
  intro z
  obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective (D ⧸ p) z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨c,hc⟩ := coeff a
  obtain ⟨d,hd⟩ := coeff b
  exact ⟨c/d,by rw [map_div₀,hc,hd]; exact hab⟩

/-- Rational exceptional coordinates identify the actual prime ideal and
give an isomorphism from the ground field to the residue field. This applies
to a point of any quotient of the ambient blowup chart. -/
theorem rational_chart_residue {D : Type*} [CommRing D] (f : Ring k →+* D)
    (onto : Function.Surjective f) (p : Ideal D) [p.IsPrime] (r s : k) :
    let v := (algebraMap D p.ResidueField).comp f
    let ρ := v.comp ((coeffMap k).comp MvPowerSeries.C)
    v (parameter k) = 0 → v (ratio k 1) = ρ r → v (ratio k 2) = ρ s →
      p.comap f = centerAt k r s ∧ Function.Bijective ρ := by
  intro v ρ exc hr hs
  have evalEq : MvPolynomial.eval₂Hom ρ ![0,v (ratio k 1),v (ratio k 2)] =
      ρ.comp (MvPolynomial.eval ![0,r,s]) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i
      fin_cases i <;> simp [hr,hs]
  have values (x : Ring k) : ∃ P : Poly k, x - fromPoly k P ∈ Ideal.span {parameter k} ∧
      v x = ρ (MvPolynomial.eval ![0,r,s] P) := by
    obtain ⟨P,hP,hx⟩ := polynomial_value k v exc x
    exact ⟨P,hP,hx.trans (RingHom.congr_fun evalEq P)⟩
  have tmem : parameter k ∈ centerAt k r s := by
    have := (mem_centerAt_fromPoly k r s (MvPolynomial.X 0)).mpr (by simp)
    simpa [fromPoly] using this
  constructor
  · ext x
    obtain ⟨P,hP,hx⟩ := values x
    have diff := (Ideal.span_singleton_le_iff_mem (centerAt k r s)).mpr tmem hP
    have iff : x ∈ centerAt k r s ↔ fromPoly k P ∈ centerAt k r s := by
      exact ⟨fun h => by simpa using (centerAt k r s).sub_mem h diff,
        fun h => by simpa using (centerAt k r s).add_mem diff h⟩
    rw [iff,mem_centerAt_fromPoly,Ideal.mem_comap,← Ideal.algebraMap_residueField_eq_zero]
    change v x = 0 ↔ _
    rw [hx,_root_.map_eq_zero]
  · refine ⟨ρ.injective,residue_onto_of_chart_values k p ρ ?_⟩
    intro x
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨P,_,hx⟩ := values a
    exact ⟨_,hx.symm⟩

/-- The residue of an ambient chart function at a point of the surface chart. -/
def chartValue (F : Series k) (p : Ideal (surfaceChart k F)) [p.IsPrime] :
    Ring k →+* p.ResidueField :=
  (algebraMap (surfaceChart k F) p.ResidueField).comp (surfaceChartMap k F)

/-- The coefficient field map at that point. -/
def chartFieldMap (F : Series k) (p : Ideal (surfaceChart k F)) [p.IsPrime] : k →+* p.ResidueField :=
  (chartValue k F p).comp ((coeffMap k).comp MvPowerSeries.C)

/-- A radical direction of a nondouble tangent conic forces the residue
field of the chart point to equal the perfect ground field. -/
theorem nondouble_chart_residue [PerfectField k] (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0)
    (nd : ¬ q.IsDoubleLine) (p : Ideal (surfaceChart k F)) [p.IsPrime]
    (exc : chartValue k F p (parameter k) = 0)
    (rad : ![1,chartValue k F p (ratio k 1),chartValue k F p (ratio k 2)] ∈
      (q.map (chartFieldMap k F p)).form.radical) :
    Function.Bijective (chartFieldMap k F p) ∧ ∃ r s : k,
      ![1,r,s] ∈ q.form.radical ∧ p.comap (surfaceChartMap k F) = centerAt k r s := by
  obtain ⟨pt,hpt,hx,hy⟩ := q.affine_singular_direction_descends nd (chartFieldMap k F p) _ _ rad
  obtain ⟨hp,onto⟩ := rational_chart_residue k _ (surfaceChartMap_surjective_of_double_point k F q initial nz)
    p (pt 0) (pt 1) exc hx.symm hy.symm
  exact ⟨onto,pt 0,pt 1,hpt,hp⟩

/-- If a double line persists at the direction defined by the chart point,
the actual residue field of that point equals the perfect ground field. -/
theorem persistent_double_chart_residue [PerfectField k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)]
    (p : Ideal (surfaceChart k F)) [p.IsPrime] (exc : chartValue k F p (parameter k) = 0)
    (line : chartValue k F p (ratio k 2) = 0) {G : Series p.ResidueField}
    (step : IsDoubleLineStep p.ResidueField (MvPowerSeries.map (chartFieldMap k F p) F)
      G (some (chartValue k F p (ratio k 1)))) :
    Function.Bijective (chartFieldMap k F p) ∧ ∃ r : k, p.comap (surfaceChartMap k F) = centerAt k r 0 := by
  let q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tangent : truncTotal 3 F = q.equation := by simpa [q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by simp [q,planeConic]
  obtain ⟨r,hr⟩ := finite_geometric_double_line_descends (chartFieldMap k F p) F initial step
  obtain ⟨hp,onto⟩ := rational_chart_residue k _ (surfaceChartMap_surjective_of_double_point k F q tangent nz)
    p r 0 exc hr.symm (line.trans (map_zero (chartFieldMap k F p)).symm)
  exact ⟨onto,r,hp⟩

end Resolution.Lipman.FormalPointChart
