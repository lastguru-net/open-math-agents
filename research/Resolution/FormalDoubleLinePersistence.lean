import research.Resolution.FormalDoubleLineShear
import research.Resolution.DoubleLinePersistentCoordinate

/-! The change in the exceptional cubic under a second blowup of a formal
surface double point. Terms of order four and higher in the original equation
can affect only the constant and linear coefficients of the next cubic. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

private theorem cone_cubic_congr (p q : Poly k)
    (diff : p-q ∈ MvPolynomial.idealOfVars (Fin 3) k ^ 4) :
    (conePlane p).coeff 3 = (conePlane q).coeff 3 := by
  let ψ := (conePlane (k := k)).toRingHom
  have vars : (MvPolynomial.idealOfVars (Fin 3) k).map ψ ≤ Ideal.span {Polynomial.X} := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ψ (MvPolynomial.X i) ∈ Ideal.span {Polynomial.X}
    rw [Ideal.mem_span_singleton]
    fin_cases i <;> simp [ψ,conePlane]
  have high := Ideal.mem_map_of_mem ψ diff
  rw [Ideal.map_pow] at high
  have ht := Ideal.pow_right_mono vars 4 high
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at ht
  have low := Polynomial.X_pow_dvd_iff.mp ht 3 (by decide)
  change (conePlane (p-q)).coeff 3 = 0 at low
  simpa [sub_eq_zero,Polynomial.coeff_sub] using low

private theorem cone_translated_shear (r s : k) (p : Poly k) :
    conePlane (polyShear k 0 s (translateLine k r p)) = doubleLinePlane r s p := by
  suffices eq : (conePlane (k := k)).comp ((polyShear k 0 s).comp (translateLine k r)) =
      doubleLinePlane r s from DFunLike.congr_fun eq p
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [conePlane,polyShear,translateLine,doubleLinePlane,Polynomial.algebraMap_apply,
    add_comm]

/-- The coefficient of degree three along the universal ray of the new formal
equation differs from the polynomial chart calculation by a polynomial of
degree at most one. The shift of the normal coordinate is arbitrary. -/
theorem next_exceptional_cubic {F H : Series k} (p : Poly k) (r s : k)
    (presentation : firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 * p)
    (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0 ^ 2 * H) :
    ∃ e : Polynomial k, e.natDegree ≤ 1 ∧
      (conePlane (truncTotal 4 (shear k 0 s H))).coeff 3 = (doubleLinePlane r s p).coeff 3 + e := by
  obtain ⟨B,hB⟩ := centered_chart_expansion k p r presentation chart
  let B' := shear k 0 s B
  let G := shear k 0 s H
  let p' := polyShear k 0 s (translateLine k r p)
  let t := truncTotal 2 B'
  let w := p' + MvPolynomial.X 0 ^ 2 * t
  have shape : G = (p' : Series k) + X 0^2*B' := by
    simp [G,hB,shear_polynomial,p',B']
  have high : G - (w : Series k) ∈ maximalIdeal (Series k)^4 := by
    have prod : (X 0 : Series k)^2 * (B' - (t : Series k)) ∈ maximalIdeal (Series k)^4 := by
      rw [show maximalIdeal (Series k)^4 = maximalIdeal (Series k)^2 * maximalIdeal (Series k)^2 from
        pow_add _ 2 2]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (variable_mem k 0) 2) (sub_truncTotal_mem_maximalIdeal_pow B' 2)
    convert prod using 1
    rw [shape]
    simp only [w,MvPolynomial.coe_add,MvPolynomial.coe_mul,MvPolynomial.coe_pow,MvPolynomial.coe_X]
    ring
  have diff : truncTotal 4 G - w ∈ MvPolynomial.idealOfVars (Fin 3) k ^ 4 := by
    rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at high
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    intro d hd
    have van := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) high)
    simpa [MvPolynomial.coeff_sub,coeff_truncTotal _ hd] using van
  refine ⟨(conePlane t).coeff 1,degree_cone t 1,?_⟩
  change (conePlane (truncTotal 4 G)).coeff 3 = _
  rw [cone_cubic_congr k _ _ diff]
  simp only [w,map_add,map_mul,map_pow,Polynomial.coeff_add]
  have xval : conePlane (MvPolynomial.X (R := k) 0) = Polynomial.X := by simp [conePlane]
  rw [xval,Polynomial.coeff_X_pow_mul _ 2 1,cone_translated_shear]

/-- The second Taylor coefficient of the old exceptional cubic determines the
quadratic coefficient of the new one. Its cubic coefficient always vanishes. -/
theorem next_cubic_taylor {F H : Series k} (h : Polynomial k) (b c : Poly k) (r s : k)
    (presentation : firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 * doubleLineChart h b c)
    (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0 ^ 2 * H) :
    let g := (conePlane (truncTotal 4 (shear k 0 s H))).coeff 3
    g.natDegree ≤ 2 ∧ g.coeff 2 = (Polynomial.taylor r h).coeff 2 := by
  obtain ⟨e,ed,eq⟩ := next_exceptional_cubic k _ r s presentation chart
  obtain ⟨u,v,poly⟩ := doubleLinePlane_cubic_from_taylor r s h b c
  rw [poly] at eq
  intro g
  change g = _ at eq
  rw [eq]
  constructor
  · apply Polynomial.natDegree_add_le_of_degree_le _ (ed.trans (by decide : 1 ≤ 2))
    rw [Polynomial.natDegree_add_C]
    exact Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_C_mul_X_pow_le _ _)
      (by simpa using (Polynomial.natDegree_C_mul_X_pow_le u 1).trans (by decide : 1 ≤ 2))
  · have zero : e.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [Polynomial.coeff_add,zero,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]

/-- At a double root of multiplicity exactly two, even a cubic of degree
three produces the quadratic case on the very next blowup chart. -/
theorem exact_double_root_enters_quadratic {F H : Series k} (h : Polynomial k) (b c : Poly k) (r s : k)
    (presentation : firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 * doubleLineChart h b c)
    (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0 ^ 2 * H)
    (multiple : (Polynomial.X - Polynomial.C r)^2 ∣ h) (notTriple : ¬ (Polynomial.X - Polynomial.C r)^3 ∣ h) :
    ((conePlane (truncTotal 4 (shear k 0 s H))).coeff 3).natDegree = 2 := by
  obtain ⟨upper,co⟩ := next_cubic_taylor k h b c r s presentation chart
  apply le_antisymm upper
  apply Polynomial.le_natDegree_of_ne_zero
  rw [co]
  obtain ⟨w,hw⟩ := multiple
  have move : Polynomial.taylor r (Polynomial.X - Polynomial.C r) = Polynomial.X := by simp
  rw [hw,Polynomial.taylor_mul,Polynomial.taylor_pow,move,Polynomial.coeff_X_pow_mul _ 2 0,
    Polynomial.taylor_coeff_zero]
  intro root
  obtain ⟨v,hv⟩ := Polynomial.dvd_iff_isRoot.mpr root
  exact notTriple ⟨v,by rw [hw,hv,pow_succ]; ring⟩

/-- Once the restricted cubic has degree two and the double line persists at
its repeated root, the next chart retains the same degree and leading coefficient. -/
theorem persistent_quadratic_cubic {F H : Series k} (h : Polynomial k) (b c : Poly k) (r s : k)
    (presentation : firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 * doubleLineChart h b c)
    (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0 ^ 2 * H)
    (deg : h.natDegree = 2) (multiple : (Polynomial.X - Polynomial.C r)^2 ∣ h) :
    let g := (conePlane (truncTotal 4 (shear k 0 s H))).coeff 3
    g.natDegree = 2 ∧ g.leadingCoeff = h.leadingCoeff ∧ (Polynomial.reflect 3 g).derivative.eval 0 ≠ 0 := by
  obtain ⟨G,trans,nd,lead,_⟩ := doubleLinePlane_quadratic_step h deg r s multiple b c
  obtain ⟨e,ed,eq⟩ := next_exceptional_cubic k _ r s presentation chart
  rw [trans,Polynomial.coeff_X_pow_mul _ 2 1] at eq
  have less : e.natDegree < (G.coeff 1).natDegree := by omega
  have ng : (G.coeff 1+e).natDegree = 2 := (Polynomial.natDegree_add_eq_left_of_natDegree_lt less).trans nd
  have lc : (G.coeff 1+e).leadingCoeff = h.leadingCoeff :=
    (Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree less)).trans lead
  intro g
  change g = _ at eq
  rw [eq]
  refine ⟨ng,lc,?_⟩
  have nz : (G.coeff 1+e).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
    (fun z => by simp [z] at ng)
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,Polynomial.coeff_reflect,
    Polynomial.revAt_le (by decide : 1 ≤ 3)]
  simpa [Polynomial.leadingCoeff,ng] using nz

end Resolution.Lipman.FormalPointChart
