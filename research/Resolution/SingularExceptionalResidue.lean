import research.Resolution.FormalChartResidue
import research.Resolution.FormalExceptionalConic
import research.Resolution.AffineConicSingularCenter
import Mathlib.RingTheory.Flat.TorsionFree

/-! Residue fields of singular points on the blowup of a formal double
point with nondouble tangent conic, over an arbitrary perfect field. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u

private def localized_hypersurface {D : Type u} [CommRing D] (t : D) (p : Ideal D) [p.IsPrime]
    (z : Ideal (D ⧸ Ideal.span {t})) [z.IsPrime] (hp : p = z.comap (Ideal.Quotient.mk _)) :
    (Localization.AtPrime p ⧸ Ideal.span {algebraMap D (Localization.AtPrime p) t}) ≃+*
      Localization.AtPrime z := by
  subst p
  exact hypersurfaceLocalEquiv t z

private theorem singular_on_conic_fiber {k D : Type u} [Field k] [PerfectField k] [CommRing D]
    [IsNoetherianRing D] (q : TernaryConicCoefficients k) (nd : ¬ q.IsDoubleLine)
    (j : Plane k →+* D) (t : D) (regular : t ∈ nonZeroDivisors D)
    (p : Ideal D) [p.IsPrime] (through : t ∈ p) (singular : ¬ IsRegularLocalRing (Localization.AtPrime p))
    (E : (Plane k ⧸ Ideal.span {planeConic q.xx q.xy q.xz q.yy q.yz q.zz}) ≃+* D ⧸ Ideal.span {t})
    (values : ∀ b, E (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (j b)) :
    ∃ pt : Fin 2 → k, p.comap j = RingHom.ker (MvPolynomial.eval pt) ∧ ![1,pt 0,pt 1] ∈ q.form.radical := by
  let Q := planeConic q.xx q.xy q.xz q.yy q.yz q.zz
  let σ := Ideal.Quotient.mk (Ideal.span {t})
  let π := Ideal.Quotient.mk (Ideal.span {Q})
  let z := p.map σ
  have le : Ideal.span {t} ≤ p := (Ideal.span_singleton_le_iff_mem _).mpr through
  let : z.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime le
  have under : p = z.comap σ := (Ideal.comap_map_mk le).symm
  let w := z.comap E.toRingHom
  let P := w.comap π
  let L := Localization.AtPrime p
  let T := Localization.AtPrime P
  have compatible : E.toRingHom.comp π = σ.comp j := RingHom.ext values
  have contraction : P = p.comap j := by
    change (z.comap E.toRingHom).comap π = _
    rw [Ideal.comap_comap,compatible,← Ideal.comap_comap,← under]
  have onConic : Q ∈ P := by
    change π Q ∈ w
    exact (show π Q = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self Q)) ▸ w.zero_mem
  have nonsquare : ¬ ∃ a b c d : k, Q = MvPolynomial.C a *
      (MvPolynomial.C b + MvPolynomial.C c*MvPolynomial.X 0 + MvPolynomial.C d*MvPolynomial.X 1)^2 := by
    rintro ⟨a,b,c,d,eq⟩
    obtain ⟨l,hl⟩ := ternary_square_of_affine_conic_square eq
    exact nd ⟨a,l,hl⟩
  let localD := localized_hypersurface t p z under
  let locE := Localization.localRingEquiv w z E rfl
  let charts := (localD.trans locE.symm).trans (hypersurfaceLocalEquiv Q w).symm
  have ct := (IsLocalization.AtPrime.to_map_mem_maximal_iff L p t).mpr through
  have reg : algebraMap D L t ∈ nonZeroDivisors L := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro x h
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := L) regular
    simpa [Algebra.smul_def,mul_comm] using h
  obtain ⟨jac,pt,hpt⟩ := singular_center_of_conic_cartier_quotient nonsquare P onConic ct reg charts singular
  exact ⟨pt,contraction.symm.trans hpt,affine_conic_point_mem_radical pt (jac.trans hpt).le⟩

variable (k : Type u) [Field k] [PerfectField k]

/-- Every singular point of the exceptional divisor of a nondouble tangent
conic is a rational point. Its direction is singular on the conic, kills the
homogeneous cubic, and its residue field is the original perfect field. -/
theorem nondouble_singular_exceptional_point (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0)
    (nd : ¬ q.IsDoubleLine) (z : PrimeSpectrum (surfaceChart k F))
    (exceptional : surfaceChartMap k F (parameter k) ∈ z.asIdeal)
    (singular : ¬ IsRegularLocalRing (chartStalk k F z)) :
    Function.Bijective (chartFieldMap k F z.asIdeal) ∧ ∃ r s : k,
      z.asIdeal.comap (surfaceChartMap k F) = centerAt k r s ∧
      ![1,r,s] ∈ q.form.radical ∧ MvPolynomial.eval ![1,r,s] (homogeneousJet k 3 F) = 0 := by
  let D := surfaceChart k F
  let f := surfaceChartMap k F
  let p := z.asIdeal
  let j := f.comp (planeMap k)
  let v := chartValue k F p
  let ρ := chartFieldMap k F p
  let π := surfaceProjection k F
  let J := (maximalIdeal (Series k)).map π
  let a : J := ⟨π (X 0),Ideal.mem_map_of_mem π (variable_mem k 0)⟩
  let e := openChartStalk (B := D) (affineBlowUp.chart J a) z
  have sing : ¬ IsRegularLocalRing (Localization.AtPrime p) := fun h =>
    singular (IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime p) e.symm)
  have onto := surfaceChartMap_surjective_of_double_point k F q initial nz
  let := chart_noetherian k
  let : IsNoetherianRing D := isNoetherianRing_of_surjective _ _ f onto
  have reg : f (parameter k) ∈ nonZeroDivisors D := by
    change surfaceChartMap k F (coeffMap k (X 0)) ∈ _
    rw [surfaceChartMap_coeff]
    exact affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  obtain ⟨E,hE⟩ := exceptional_conic_equiv k F q initial nz
  obtain ⟨pt,hp,rad⟩ := singular_on_conic_fiber q nd j _ reg p exceptional sing E hE
  have coords (i : Fin 2) : v (ratio k i.succ) = ρ (pt i) := by
    have mem : MvPolynomial.X i - MvPolynomial.C (pt i) ∈ p.comap j := by
      rw [hp,RingHom.mem_ker]; simp
    have hx : planeMap k (MvPolynomial.X i) = ratio k i.succ := by
      fin_cases i <;> simp [planeMap,fromPoly]
    have hc : planeMap k (MvPolynomial.C (pt i)) = coeffMap k (C (pt i)) := by
      simp [planeMap,fromPoly]
    apply sub_eq_zero.mp
    have kill := (Ideal.algebraMap_residueField_eq_zero (I := p) (x := j (MvPolynomial.X i - MvPolynomial.C (pt i)))).mpr mem
    change algebraMap D p.ResidueField (f (planeMap k (MvPolynomial.X i - MvPolynomial.C (pt i)))) = 0 at kill
    change algebraMap D p.ResidueField (f (ratio k i.succ)) -
      algebraMap D p.ResidueField (f (coeffMap k (C (pt i)))) = 0
    simpa only [map_sub,hx,hc] using kill
  have exc : v (parameter k) = 0 := Ideal.algebraMap_residueField_eq_zero.mpr exceptional
  obtain ⟨center,bijection⟩ := rational_chart_residue k f onto p (pt 0) (pt 1) exc (coords 0) (coords 1)
  have cubic := (singular_directions_on_first_chart k F q (pt 0) (pt 1) initial nz
    (QuadraticMap.mem_radical_iff'.mp rad).1 z center).mp singular
  exact ⟨bijection,pt 0,pt 1,center,rad,cubic.2⟩

/-- The completed local ring at an arbitrary singular exceptional point on
this chart has another double-point equation over the same field. Its
exceptional coordinate cuts the new tangent conic in a nondouble binary
form. -/
theorem nondouble_singular_successor (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0)
    (nd : ¬ q.IsDoubleLine) (z : PrimeSpectrum (surfaceChart k F))
    (exceptional : surfaceChartMap k F (parameter k) ∈ z.asIdeal)
    (singular : ¬ IsRegularLocalRing (chartStalk k F z)) :
    let L := chartStalk k F z
    ∃ (r s : k) (H : Series k) (next : TernaryConicCoefficients k),
      z.asIdeal.comap (surfaceChartMap k F) = centerAt k r s ∧
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series k ⧸ Ideal.span {H})) ∧
      formalBlowupSubstitution k (shear k r s F) = X 0^2*H ∧
      truncTotal 3 H = next.equation ∧ planeConic next.xx next.xy next.xz next.yy next.yz next.zz ≠ 0 ∧
      GoodConicCoordinate next.form (LinearMap.proj 0) := by
  obtain ⟨_,r,s,above,rad,_⟩ := nondouble_singular_exceptional_point k F q initial nz nd z exceptional singular
  obtain ⟨w,centered,⟨E⟩⟩ := stalk_at_rational_direction k F r s z above
  let T := shear k r s F
  let Q := shiftedConic k q r s
  have singular' : ¬ IsRegularLocalRing (chartStalk k T w) := fun h =>
    singular (IsRegularLocalRing.of_ringEquiv (R := chartStalk k T w) E.symm)
  obtain ⟨H,next,⟨D⟩,eqH,initialH,nzH,_,_,transfer⟩ := next_equation_at_singular_stalk k T Q
    (trunc_shear_of_tangent k F q r s initial) (shifted_conic_nonzero k q r s nz)
    (QuadraticMap.mem_radical_iff'.mp rad).1 w centered singular'
  obtain ⟨C⟩ := completion_local_equiv E
  have good : GoodConicCoordinate q.form (LinearMap.proj 0) :=
    good_coordinate_of_nonzero_at_singular_vector _ nd rad (by simp)
  exact ⟨r,s,H,next,above,⟨C.trans D⟩,eqH,initialH,nzH,
    transfer (q.good_coordinate_of_same_binary_part Q rfl rfl rfl good)⟩

/-- There is at most one singular exceptional point on this blowup chart.
The statement ranges over all scheme points, including non-rational ones. -/
theorem nondouble_exceptional_point_unique (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0)
    (nd : ¬ q.IsDoubleLine) (z w : PrimeSpectrum (surfaceChart k F))
    (ez : surfaceChartMap k F (parameter k) ∈ z.asIdeal) (ew : surfaceChartMap k F (parameter k) ∈ w.asIdeal)
    (sz : ¬ IsRegularLocalRing (chartStalk k F z)) (sw : ¬ IsRegularLocalRing (chartStalk k F w)) : z = w := by
  obtain ⟨_,r,s,zp,rz,_⟩ := nondouble_singular_exceptional_point k F q initial nz nd z ez sz
  obtain ⟨_,a,b,wp,rw',_⟩ := nondouble_singular_exceptional_point k F q initial nz nd w ew sw
  have nonzero (i j : k) : (![1,i,j] : Fin 3 → k) ≠ 0 := fun h =>
    one_ne_zero (congrFun h 0)
  have line := projective_conic_singular_points_eq q.form (by simp) nd (nonzero r s) (nonzero a b) rz rw'
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ (nonzero r s) (nonzero a b)).mp line
  have scalar : c = 1 := by simpa using congrFun hc 0
  rw [scalar,one_smul] at hc
  have first : r = a := by simpa using (congrFun hc 1).symm
  have second : s = b := by simpa using (congrFun hc 2).symm
  apply PrimeSpectrum.ext
  apply Ideal.comap_injective_of_surjective _ (surfaceChartMap_surjective_of_double_point k F q initial nz)
  rw [zp,wp,first,second]

end Resolution.Lipman.FormalPointChart
