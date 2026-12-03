import research.Resolution.ExceptionalDirection
import research.Resolution.AffineBlowupFlatBaseChange

/-! Prime ideals of the exceptional double line on the first chart. A
single polynomial represents a chart function at every exceptional prime. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries

variable (k : Type*) [Field k]

/-- Pull a polynomial on the affine exceptional line back to the full chart
using the first direction coordinate. -/
def lineChartMap (F : Series k) : Polynomial k →+* surfaceChart k F :=
  let j := surfaceChartMap k F
  Polynomial.eval₂RingHom ((j.comp (coeffMap k)).comp C) (j (ratio k 1))

theorem lineChartMap_value (F : Series k) (p : Ideal (surfaceChart k F)) [p.IsPrime] :
    (algebraMap (surfaceChart k F) p.ResidueField).comp (lineChartMap k F) =
      Polynomial.eval₂RingHom (chartFieldMap k F p) (chartValue k F p (ratio k 1)) := by
  apply Polynomial.ringHom_ext
  · intro a; simp [lineChartMap,chartFieldMap,chartValue]
  · simp [lineChartMap,chartValue]

/-- Each chart function has one polynomial representative valid
simultaneously at all primes lying on the exceptional double line. -/
theorem polynomial_on_double_line (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (d : surfaceChart k F) : ∃ h : Polynomial k, ∀ (p : Ideal (surfaceChart k F)) [p.IsPrime],
      surfaceChartMap k F (parameter k) ∈ p → d - lineChartMap k F h ∈ p := by
  let D := surfaceChart k F
  let j := surfaceChartMap k F
  let t := j (parameter k)
  let π := Ideal.Quotient.mk (Ideal.span {t})
  let q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tq : truncTotal 3 F = q.equation := by simpa [q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by simp [q,planeConic]
  obtain ⟨E,hE⟩ := exceptional_conic_equiv k F q tq nz
  obtain ⟨b,hb⟩ := E.surjective (π d)
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective b
  have eq : π (j (planeMap k P)) = π d := (hE P).symm.trans hb
  let g : Plane k →+* Polynomial k := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X,0]
  refine ⟨g P, ?_⟩
  intro p _ through
  let K := p.ResidueField
  let φ := chartFieldMap k F p
  let v := chartValue k F p
  let r := v (ratio k 1)
  let w := algebraMap D K
  let e := Polynomial.eval₂RingHom φ r
  have hy : v (ratio k 2) = 0 := exceptional_double_line_coordinate k F initial p through
  have onPlane : e.comp g = v.comp (planeMap k) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [e,g,planeMap,fromPoly,φ,v,chartFieldMap,chartValue]
    · intro i; fin_cases i <;> simp [e,g,planeMap,fromPoly,r,hy]
  have atD : w (j (planeMap k P)) = w d := by
    rw [← sub_eq_zero,← map_sub,Ideal.algebraMap_residueField_eq_zero]
    exact (Ideal.span_singleton_le_iff_mem p).mpr through (Ideal.Quotient.eq.mp eq)
  have atH : w (lineChartMap k F (g P)) = w (j (planeMap k P)) :=
    (RingHom.congr_fun (lineChartMap_value k F p) (g P)).trans (RingHom.congr_fun onPlane P)
  exact Ideal.algebraMap_residueField_eq_zero.mp (by simpa only [map_sub] using sub_eq_zero.mpr (atD.symm.trans atH.symm))

/-- Contracting to the polynomial ring of the line reflects the full
specialization order on primes of the exceptional chart. -/
theorem exceptional_line_comap_le_iff (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (p q : Ideal (surfaceChart k F)) [p.IsPrime] [q.IsPrime]
    (hp : surfaceChartMap k F (parameter k) ∈ p) (hq : surfaceChartMap k F (parameter k) ∈ q) :
    p.comap (lineChartMap k F) ≤ q.comap (lineChartMap k F) ↔ p ≤ q := by
  refine ⟨?_,Ideal.comap_mono⟩
  intro h d hd
  obtain ⟨a,ha⟩ := polynomial_on_double_line k F initial d
  have ma : lineChartMap k F a ∈ p := by simpa using p.sub_mem hd (ha p hp)
  simpa using q.add_mem (ha q hq) (h ma)

/-- A nonzero ideal in the polynomial coordinate cuts out a closed
exceptional point whenever its contraction is prime. -/
theorem maximal_of_nonzero_line_contraction (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (p : Ideal (surfaceChart k F)) [p.IsPrime] (through : surfaceChartMap k F (parameter k) ∈ p)
    (nonzero : p.comap (lineChartMap k F) ≠ ⊥) : p.IsMaximal := by
  let f := lineChartMap k F
  have max : (p.comap f).IsMaximal := Ideal.IsPrime.isMaximal inferInstance nonzero
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal p (Ideal.IsPrime.ne_top inferInstance)
  let := hm.isPrime
  have eq := max.eq_of_le (Ideal.IsPrime.ne_top (inferInstance : (m.comap f).IsPrime)) (Ideal.comap_mono le)
  have same := le_antisymm le ((exceptional_line_comap_le_iff k F initial m p (le through) through).mp eq.ge)
  exact same.symm ▸ hm

private theorem regular_at_principal_component {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] {t : A} (nt : t ≠ 0) (p : Ideal A) [p.IsPrime]
    (min : p ∈ (Ideal.span {t}).minimalPrimes) : IsRegularLocalRing (Localization.AtPrime p) := by
  let L := Localization.AtPrime p
  have height := height_of_principal_component nt min
  have dim : ringKrullDim L = 1 := by rw [IsLocalization.AtPrime.ringKrullDim_eq_height p L,height]; rfl
  let : IsNoetherianRing L := IsLocalization.isNoetherianRing p.primeCompl L inferInstance
  let : IsIntegrallyClosed L := isIntegrallyClosed_of_isLocalization L p.primeCompl p.primeCompl_le_nonZeroDivisors
  let : Ring.KrullDimLE 1 L := Ring.krullDimLE_iff.mpr dim.le
  let : Ring.DimensionLEOne L := ⟨fun {I} hI hp =>
    (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹Ring.KrullDimLE 1 L›) I hI hp⟩
  let : IsDedekindRing L := {}
  have non : ¬IsField L := fun hf => zero_ne_one ((ringKrullDim_eq_zero_of_isField hf).symm.trans dim)
  have size := ((IsDiscreteValuationRing.TFAE L non).out 2 5).mp (inferInstance : IsDedekindDomain L)
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace,dim]
  exact_mod_cast size

/-- Every nonclosed exceptional point of a normal double-line chart is the
generic point of the divisor and has a regular local ring. -/
theorem singular_double_line_point_is_closed (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)]
    (z : PrimeSpectrum (surfaceChart k F)) (through : surfaceChartMap k F (parameter k) ∈ z.asIdeal)
    (singular : ¬ IsRegularLocalRing (chartStalk k F z)) : z.asIdeal.IsMaximal := by
  let D := surfaceChart k F
  let p := z.asIdeal
  let t := surfaceChartMap k F (parameter k)
  let f := lineChartMap k F
  have reflect {P Q : Ideal D} [P.IsPrime] [Q.IsPrime] (hP : t ∈ P) (hQ : t ∈ Q) :
      P.comap f ≤ Q.comap f → P ≤ Q := (exceptional_line_comap_le_iff k F initial P Q hP hQ).mp
  have nonzero : p.comap f ≠ ⊥ := by
    intro zero
    have minimal : p ∈ (Ideal.span {t}).minimalPrimes := by
      refine ⟨⟨inferInstance,(Ideal.span_singleton_le_iff_mem p).mpr through⟩,?_⟩
      intro q hq le
      let : q.IsPrime := hq.1
      exact reflect through (hq.2 (Ideal.mem_span_singleton_self t)) (by rw [zero]; exact bot_le)
    have nt : t ≠ 0 := by
      have reg : t ∈ nonZeroDivisors D := by
        change surfaceChartMap k F (coeffMap k (X 0)) ∈ _
        rw [surfaceChartMap_coeff]
        exact affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
      exact nonZeroDivisors.ne_zero reg
    let : IsNoetherianRing D := isNoetherianRing_affineBlowUpAlgebra _ _
    let := regular_at_principal_component nt p minimal
    let π := surfaceProjection k F
    let J := (maximalIdeal (Series k)).map π
    let a : J := ⟨π (X 0),Ideal.mem_map_of_mem π (variable_mem k 0)⟩
    exact singular (IsRegularLocalRing.of_ringEquiv (openChartStalk (B := D) (affineBlowUp.chart J a) z).symm)
  exact maximal_of_nonzero_line_contraction k F initial p through nonzero

end Resolution.Lipman.FormalPointChart
