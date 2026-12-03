import research.Resolution.FormalDoubleLineGeometric

/-! A double line above a formal double line forces a repeated root of the
exceptional cubic. The coordinate of such a point descends to a perfect ground field. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
set_option maxHeartbeats 450000
universe u v
variable (k : Type u) [Field k]

def translateLine (r : k) : Poly k →ₐ[k] Poly k :=
  MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1 + MvPolynomial.C r,MvPolynomial.X 2]

private def expansionAt (r : k) : Ring k →+* Series k := (toSeries k).comp (ambientShear k r 0).toRingHom

private theorem expand_polynomial (r : k) (p : Poly k) :
    expansionAt k r (fromPoly k p) = (translateLine k r p : Poly k) := by
  suffices eq : (expansionAt k r).comp (fromPoly k) =
      MvPolynomial.coeToMvPowerSeries.ringHom.comp (translateLine k r).toRingHom from RingHom.congr_fun eq p
  have scalar (a : k) : toSeries k (coeffMap k (C a)) = C a := by
    rw [toSeries_coeff]
    exact (formalBlowupSubstitution k).commutes a
  have yval : toSeries k (ratio k 1) = X 1 := by
    simpa [fromPoly] using toSeries_fromPoly k (MvPolynomial.X 1)
  have zval : toSeries k (ratio k 2) = X 2 := by
    simpa [fromPoly] using toSeries_fromPoly k (MvPolynomial.X 2)
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [expansionAt,fromPoly,translateLine,ambientShear_coeff,show shear k r 0 (C a) = C a from
      (shear k r 0).commutes a,scalar]
  · intro i
    fin_cases i <;> simp [expansionAt,fromPoly,translateLine,ambientShear_ratio,yval,zval,scalar]

private theorem ray_translate (r i j : k) (p : Poly k) :
    doubleLineRay 0 i j (translateLine k r p) = doubleLineRay r i j p := by
  suffices eq : (doubleLineRay 0 i j).comp (translateLine k r) = doubleLineRay r i j from
    DFunLike.congr_fun eq p
  apply MvPolynomial.algHom_ext
  intro t
  fin_cases t <;> simp [translateLine,doubleLineRay,add_comm]

/-- Expansion at a rational direction retains the original polynomial chart
equation, up to a multiple of the square of the exceptional parameter. -/
theorem centered_chart_expansion {F H : Series k} (p : Poly k) (r : k)
    (presentation : firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 * p)
    (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0 ^ 2 * H) :
    ∃ B : Series k, H = ((translateLine k r p : Poly k) : Series k) + X 0^2*B := by
  obtain ⟨A,hA⟩ := cubic_chart_expansion k F p presentation
  have start := congrArg (expansionAt k r) hA
  have xval : expansionAt k r (parameter k) = X 0 := by simp [expansionAt]
  have coeffval : expansionAt k r (coeffMap k F) = formalBlowupSubstitution k (shear k r 0 F) := by
    simp [expansionAt,ambientShear_coeff,toSeries_coeff]
  simp only [map_mul,map_add,map_pow,xval,coeffval,chart,expand_polynomial] at start
  let B := expansionAt k r A
  have nx : (X 0 : Series k) ≠ 0 := by
    intro hx
    have e := congrArg (coeff (Finsupp.single (0 : Fin 3) 1) : Series k → k) hx
    simp at e
  have eq : H = ((translateLine k r p : Poly k) : Series k) + X 0^2*B := mul_left_cancel₀ (pow_ne_zero 2 nx) start
  exact ⟨B,eq⟩

private theorem centered_jet {F H : Series k} (h : Polynomial k) (b c : Poly k) (r : k)
    (presentation : firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 * doubleLineChart h b c)
    (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0 ^ 2 * H)
    (q : TernaryConicCoefficients k) (tangent : truncTotal 3 H = q.equation) :
    ∃ a : k, translateLine k r (doubleLineChart h b (c + MvPolynomial.C a)) - q.atDoubleLinePoint 0 ∈
      (doubleLinePointIdeal (0:k))^3 := by
  let p := doubleLineChart h b c
  obtain ⟨B,eq⟩ := centered_chart_expansion k p r presentation chart
  let a := constantCoeff B
  let p' := translateLine k r (doubleLineChart h b (c + MvPolynomial.C a))
  have poly : p' = translateLine k r p + MvPolynomial.X 0 ^ 2 * MvPolynomial.C a := by
    have add : doubleLineChart h b (c + MvPolynomial.C a) = p + MvPolynomial.X 0^2*MvPolynomial.C a := by
      dsimp [p,doubleLineChart]
      ring
    simp [p',add,translateLine]
  have high : H - (p' : Series k) ∈ maximalIdeal (Series k)^3 := by
    have tail : B-C a ∈ maximalIdeal (Series k) := by
      rw [mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]
      simp [a]
    have prod : (X 0 : Series k)^2*(B-C a) ∈ maximalIdeal (Series k)^3 := by
      rw [pow_succ (maximalIdeal (Series k)) 2]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (variable_mem k 0) 2) tail
    convert prod using 1
    rw [eq,poly]
    simp only [MvPolynomial.coe_add,MvPolynomial.coe_mul,MvPolynomial.coe_pow,MvPolynomial.coe_X,MvPolynomial.coe_C]
    ring
  have small : p' - q.equation ∈ (MvPolynomial.idealOfVars (Fin 3) k)^3 := by
    rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at high
    rw [MvPolynomial.mem_pow_idealOfVars_iff',← tangent]
    intro d hd
    have van := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) high)
    rw [MvPolynomial.coeff_sub,coeff_truncTotal _ hd]
    rw [map_sub,MvPolynomial.coeff_coe] at van
    exact sub_eq_zero.mpr (sub_eq_zero.mp van).symm
  have le : MvPolynomial.idealOfVars (Fin 3) k ≤ doubleLinePointIdeal (0:k) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp [doubleLinePointIdeal,RingHom.mem_ker]
  have origin : q.atDoubleLinePoint 0 = q.equation := by
    simp [TernaryConicCoefficients.atDoubleLinePoint,TernaryConicCoefficients.equation]
  exact ⟨a,origin ▸ (Ideal.pow_right_mono le 3 small)⟩

/-- If the quadratic tangent after a point blowup is still a double line, its
coordinate is a repeated root of the same cubic that detects singularity. -/
theorem formal_double_line_multiple_root {F H : Series k} (h : Polynomial k) (b c : Poly k) (r : k)
    (presentation : firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 * doubleLineChart h b c)
    (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0 ^ 2 * H)
    (q : TernaryConicCoefficients k) (tangent : truncTotal 3 H = q.equation) (double : q.IsDoubleLine) :
    h.eval r = 0 ∧ h.derivative.eval r = 0 := by
  obtain ⟨a,jet⟩ := centered_jet k h b c r presentation chart q tangent
  have onRay (i j : k) := doubleLineRay_of_tangent 0 q jet i j
  simp only [ray_translate] at onRay
  exact doubleLineChart_multiple_root h b _ r q double (onRay 1 0).1 (fun i j => (onRay i j).2)

/-- Above a normal chart over a perfect field, all geometric directions at which
the doubled tangent line persists have a single possible base-field coordinate. -/
theorem normal_double_line_repeated_coordinate [PerfectField k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    ∃ h : Polynomial k, h ≠ 0 ∧ h.natDegree ≤ 3 ∧ ∀ (K : Type v) [Field K] [Algebra k K] (r : K)
      (H : Series K) (q : TernaryConicCoefficients K),
      formalBlowupSubstitution K (shear K r 0 (MvPowerSeries.map (algebraMap k K) F)) = X 0 ^ 2 * H →
      truncTotal 3 H = q.equation → q.IsDoubleLine →
      ∃ a : k, algebraMap k K a = r ∧ (Polynomial.X - Polynomial.C a)^2 ∣ h ∧
        ∀ s : k, (Polynomial.X - Polynomial.C s)^2 ∣ h → s = a := by
  obtain ⟨h,b,c,nh,deg,eq⟩ := normal_double_line_cubic k F initial
  refine ⟨h,nh,deg,?_⟩
  intro K _ _ r H q chart tangent double
  obtain ⟨root,multiple⟩ := formal_double_line_multiple_root K _ _ _ r
    (cubic_after_extension (algebraMap k K) F h b c eq) chart q tangent double
  rw [Polynomial.derivative_map] at multiple
  exact cubic_multiple_root_unique_coordinate h nh deg r
    (by simpa [Polynomial.aeval_def,Polynomial.eval_map] using root)
    (by simpa [Polynomial.aeval_def,Polynomial.eval_map] using multiple)

end Resolution.Lipman.FormalPointChart
