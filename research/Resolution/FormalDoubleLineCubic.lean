import research.Resolution.FormalDirectionalCubic
import research.Resolution.DoubleLineChartPresentation

/-! The cubic on the exceptional line of a formal surface double point with
quadratic part z². Normality of the blowup chart forces the cubic to be nonzero. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
set_option maxHeartbeats 550000
universe u
variable (k : Type u) [Field k]

private def squareConic : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩

private theorem square_conic_nonzero : planeConic (0:k) 0 0 0 0 1 ≠ 0 := by
  simp [planeConic,MvPolynomial.X_ne_zero]

theorem double_line_cubic_eval (F : Series k) (h : Polynomial k) (b c : Poly k)
    (eq : firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 * doubleLineChart h b c)
    (r : k) : MvPolynomial.eval ![1,r,0] (homogeneousJet k 3 F) = h.eval r := by
  let ψ : Poly k →ₐ[k] Polynomial k := MvPolynomial.aeval ![Polynomial.X,Polynomial.C r,0]
  have line : ψ.toRingHom.comp (firstBlowupSubstitution k) =
      MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 3 => Polynomial.C (![1,r,0] i) * Polynomial.X) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ψ,firstBlowupSubstitution]
    · intro i
      fin_cases i <;> simp [ψ,firstBlowupSubstitution]
  rw [eval_homogeneousJet, ← line]
  change (ψ (firstBlowupSubstitution k (truncTotal 4 F))).coeff 3 = _
  rw [eq,map_mul,map_pow]
  have xval : ψ (MvPolynomial.X 0) = Polynomial.X := by simp [ψ]
  rw [xval,Polynomial.coeff_X_pow_mul _ 2 1]
  simp [doubleLineChart,ψ,← Polynomial.aeval_algHom_apply,← Polynomial.comp_eq_aeval,
    Polynomial.coeff_X_mul]

/-- The order-four remainder in the input contributes a multiple of the
square of the exceptional parameter to the divided equation. -/
theorem cubic_chart_expansion (F : Series k) (p : Poly k)
    (eq : firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 * p) :
    ∃ a : Ring k, coeffMap k F = parameter k ^ 2 * (fromPoly k p + parameter k ^ 2 * a) := by
  have rem := Ideal.mem_map_of_mem (coeffMap k) (sub_truncTotal_mem_maximalIdeal_pow F 4)
  rw [Ideal.map_pow,affineBlowUpAlgebra.map_algebraMap_eq_span_singleton (variable_mem k 0),
    Ideal.span_singleton_pow,Ideal.mem_span_singleton] at rem
  obtain ⟨a,ha⟩ := rem
  rw [map_sub,← fromPoly_substitute,eq,map_mul,map_pow] at ha
  have xval : fromPoly k (MvPolynomial.X 0) = parameter k := by simp [fromPoly]
  rw [xval] at ha
  refine ⟨a,?_⟩
  change coeffMap k F - parameter k ^ 2 * fromPoly k p = parameter k ^ 4 * a at ha
  linear_combination ha

private theorem coordinate_survives {G A : Ring k}
    (shape : G = ratio k 2 ^ 2 + parameter k * A) :
    let π := Ideal.Quotient.mk (Ideal.span {G})
    ¬ π (parameter k) ∣ π (ratio k 2) := by
  intro π d
  obtain ⟨v,hv⟩ := d
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
    (show π (ratio k 2) = π (parameter k * v) by simpa using hv))
  have eq := congrArg (toSeries k) hw
  have tz : toSeries k (ratio k 2) = X 2 := by
    simpa [fromPoly] using toSeries_fromPoly k (MvPolynomial.X 2)
  simp only [shape,map_sub,map_mul,map_add,map_pow,tz,toSeries_parameter] at eq
  have split : (X 2 : Series k) =
      (X 0)*(toSeries k v + toSeries k A * toSeries k w) + (X 2)^2*toSeries k w := by
    linear_combination eq
  let m := Finsupp.single (2 : Fin 3) 1
  have xzero (B : Series k) : coeff m (X 0*B) = 0 :=
    X_dvd_iff.mp (dvd_mul_right _ _) m (by simp [m])
  have zzero (B : Series k) : coeff m (X 2^2*B) = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_right _ _) m (by simp [m])
  have e := congrArg (coeff m : Series k → k) split
  simp [map_add,xzero,zzero,m] at e

/-- The order-three input jet determines the exceptional cubic as a polynomial
over the ground field, whether or not its rational values determine it. -/
theorem canonical_cubic_chart (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2) :
    ∃ b c : Poly k, firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 *
      doubleLineChart ((conePlane (truncTotal 4 F)).coeff 3) b c := by
  let P := truncTotal 4 F
  have high : P - (MvPolynomial.X 2)^2 ∈ (MvPolynomial.idealOfVars (Fin 3) k)^3 := by
    rw [← initial,MvPolynomial.mem_pow_idealOfVars_iff']
    intro d hd
    simp [P,MvPolynomial.coeff_sub,coeff_truncTotal _ hd,coeff_truncTotal _ (by omega : d.degree < 4)]
  obtain ⟨h,b,c,_,eq⟩ := exists_doubleLineChart P high
  exact ⟨b,c,by rw [conePlane_chart_cubic P h b c eq]; exact eq⟩

/-- The nonzero cubic cutting out the remaining rational singularities on the
first blowup chart. Its degree bound holds over finite fields as well. -/
theorem normal_double_line_cubic (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    ∃ (h : Polynomial k) (b c : Poly k), h ≠ 0 ∧ h.natDegree ≤ 3 ∧
      firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 * doubleLineChart h b c := by
  let h := (conePlane (truncTotal 4 F)).coeff 3
  obtain ⟨b,c,eq⟩ := canonical_cubic_chart k F initial
  refine ⟨h,b,c,?_,degree_cone _ 3,eq⟩
  have start : truncTotal 3 F = (squareConic k).equation := by
    simpa [squareConic,TernaryConicCoefficients.equation] using initial
  obtain ⟨G,pull,_,_,e,he⟩ := double_point_chart k F _ start (square_conic_nonzero k)
  obtain ⟨a,expansion⟩ := cubic_chart_expansion k F _ eq
  have shape : G = fromPoly k (doubleLineChart h b c) + parameter k ^ 2 * a := by
    apply (mul_cancel_right_mem_nonZeroDivisors (pow_mem (parameter_regular k) 2)).mp
    rw [mul_comm G,mul_comm _ (parameter k ^ 2),← pull,expansion]
  intro hz
  rw [hz] at shape
  have defeq : G = ratio k 2 ^ 2 + parameter k *
      (ratio k 2 * fromPoly k b + parameter k * (fromPoly k c + a)) := by
    have xval : fromPoly k (MvPolynomial.X 0) = parameter k := by simp [fromPoly]
    have zval : fromPoly k (MvPolynomial.X 2) = ratio k 2 := by simp [fromPoly]
    simp only [doubleLineChart,map_zero,zero_add,map_add,map_mul,map_pow,xval,zval] at shape
    linear_combination shape
  let π := Ideal.Quotient.mk (Ideal.span {G})
  let f := e.toRingHom.comp π
  have nx : f (parameter k) ≠ 0 := by
    change e (π (coeffMap k (X 0))) ≠ 0
    rw [he]
    exact mem_nonZeroDivisors_iff_ne_zero.mp affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  have thick : ¬ f (parameter k) ∣ f (ratio k 2) := by
    intro hd
    apply coordinate_survives k defeq
    simpa [f] using (map_dvd e.symm hd)
  have van : f G = 0 := by
    change e (π G) = 0
    rw [show π G = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self G),map_zero]
  rw [defeq,map_add,map_pow,map_mul,map_add,map_mul,map_mul] at van
  apply normal_doubleLine_restriction (f (parameter k)) (f (ratio k 2)) 0
    (f (fromPoly k b)) (f (fromPoly k c + a)) nx thick (by simpa using van)
  exact Ideal.zero_mem _

/-- At most three rational directions on this affine exceptional line have a
singular stalk on the actual point blowup of the formal surface. -/
theorem normal_double_line_finitely_many_singular (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    ∃ S : Finset k, S.card ≤ 3 ∧ ∀ r : k, ∀ z : PrimeSpectrum (surfaceChart k F),
      z.asIdeal.comap (surfaceChartMap k F) = centerAt k r 0 →
      ((¬ IsRegularLocalRing (chartStalk k F z)) ↔ r ∈ S) := by
  classical
  obtain ⟨h,b,c,nh,deg,presentation⟩ := normal_double_line_cubic k F initial
  refine ⟨h.roots.toFinset,(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' h).trans deg),?_⟩
  intro r z above
  have start : truncTotal 3 F = (squareConic k).equation := by
    simpa [squareConic,TernaryConicCoefficients.equation] using initial
  have radical : ![1,r,0] ∈ (squareConic k).form.radical := by
    simp [QuadraticMap.mem_radical_iff',squareConic,TernaryConicCoefficients.form,ternaryConic_apply,Matrix.vecHead,Matrix.vecTail]
  rw [singular_directions_on_first_chart k F _ r 0 start (square_conic_nonzero k)
      (QuadraticMap.mem_radical_iff'.mp radical).1 z above, double_line_cubic_eval k F h b c presentation r, and_iff_right radical,
      Multiset.mem_toFinset,Polynomial.mem_roots nh]
  rfl

end Resolution.Lipman.FormalPointChart
