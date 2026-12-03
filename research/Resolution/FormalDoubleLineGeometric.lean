import research.Resolution.FormalDoubleLineCubic

/-! A single cubic over the original field detects singular points on the
exceptional line after any field extension. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry MvPowerSeries
universe u v
variable {k : Type u} {K : Type v} [Field k] [Field K]

theorem map_truncation (φ : k →+* K) (F : Series k) (n : ℕ) :
    truncTotal n (MvPowerSeries.map φ F) = MvPolynomial.map φ (truncTotal n F) := by
  ext d
  rw [MvPolynomial.coeff_map]
  by_cases hd : d.degree < n
  · rw [coeff_truncTotal _ hd,coeff_truncTotal _ hd,coeff_map]
  · simp [coeff_truncTotal_eq_zero _ (by omega : n ≤ d.degree)]

private theorem map_substitution (φ : k →+* K) (p : Poly k) :
    MvPolynomial.map φ (firstBlowupSubstitution k p) =
      firstBlowupSubstitution K (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [firstBlowupSubstitution]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,map_mul]
    congr 1
    fin_cases i <;> simp [firstBlowupSubstitution]

private theorem map_chart (φ : k →+* K) (h : Polynomial k) (b c : Poly k) :
    MvPolynomial.map φ (doubleLineChart h b c) =
      doubleLineChart (h.map φ) (MvPolynomial.map φ b) (MvPolynomial.map φ c) := by
  have square : (algebraMap K (Poly K)).comp φ =
      (MvPolynomial.map φ).comp (algebraMap k (Poly k)) := by ext a; simp [MvPolynomial.algebraMap_eq]
  simp [doubleLineChart,Polynomial.map_aeval_eq_aeval_map square]

theorem cubic_after_extension (φ : k →+* K) (F : Series k) (h : Polynomial k) (b c : Poly k)
    (presentation : firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 * doubleLineChart h b c) :
    firstBlowupSubstitution K (truncTotal 4 (MvPowerSeries.map φ F)) =
      MvPolynomial.X 0 ^ 2 * doubleLineChart (h.map φ) (MvPolynomial.map φ b) (MvPolynomial.map φ c) := by
  rw [map_truncation,← map_substitution,presentation,map_mul,map_pow,MvPolynomial.map_X,map_chart]

/-- Every extension sees the roots of the same cubic. Only the original blowup chart
is required to be a normal domain. -/
theorem geometric_exceptional_cubic (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    let h := (conePlane (truncTotal 4 F)).coeff 3
    h ≠ 0 ∧ h.natDegree ≤ 3 ∧ ∀ (K : Type v) [Field K] (φ : k →+* K) (r : K),
      ∀ z : PrimeSpectrum (surfaceChart K (MvPowerSeries.map φ F)),
        z.asIdeal.comap (surfaceChartMap K (MvPowerSeries.map φ F)) = centerAt K r 0 →
          ((¬ IsRegularLocalRing (chartStalk K (MvPowerSeries.map φ F) z)) ↔ (h.map φ).IsRoot r) := by
  obtain ⟨h,b,c,nh,deg,eq⟩ := normal_double_line_cubic k F initial
  dsimp only
  rw [conePlane_chart_cubic _ _ _ _ eq]
  refine ⟨nh,deg,?_⟩
  intro K _ φ r z above
  let q : TernaryConicCoefficients K := ⟨0,0,0,0,0,1⟩
  have start : truncTotal 3 (MvPowerSeries.map φ F) = q.equation := by
    simp [map_truncation,initial,q,TernaryConicCoefficients.equation]
  have nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by
    simp [q,planeConic,MvPolynomial.X_ne_zero]
  have rad : ![1,r,0] ∈ q.form.radical := by
    simp [QuadraticMap.mem_radical_iff',q,TernaryConicCoefficients.form,ternaryConic_apply,Matrix.vecHead,Matrix.vecTail]
  rw [singular_directions_on_first_chart K _ q r 0 start nz (QuadraticMap.mem_radical_iff'.mp rad).1 z above,
    and_iff_right rad,double_line_cubic_eval K _ _ _ _ (cubic_after_extension φ F h b c eq)]
  rfl

theorem normal_double_line_geometric_cubic (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    ∃ h : Polynomial k, h ≠ 0 ∧ h.natDegree ≤ 3 ∧ ∀ (K : Type v) [Field K] (φ : k →+* K) (r : K),
      ∀ z : PrimeSpectrum (surfaceChart K (MvPowerSeries.map φ F)),
        z.asIdeal.comap (surfaceChartMap K (MvPowerSeries.map φ F)) = centerAt K r 0 →
          ((¬ IsRegularLocalRing (chartStalk K (MvPowerSeries.map φ F) z)) ↔ (h.map φ).IsRoot r) := by
  exact ⟨(conePlane (truncTotal 4 F)).coeff 3,geometric_exceptional_cubic.{u,v} F initial⟩

/-- Over any extension, including an algebraic closure, at most three directions
on this affine exceptional line have singular stalks. -/
theorem normal_double_line_geometric_bound (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] (φ : k →+* K) :
    ∃ S : Finset K, S.card ≤ 3 ∧ ∀ r : K, ∀ z : PrimeSpectrum (surfaceChart K (MvPowerSeries.map φ F)),
      z.asIdeal.comap (surfaceChartMap K (MvPowerSeries.map φ F)) = centerAt K r 0 →
        ((¬ IsRegularLocalRing (chartStalk K (MvPowerSeries.map φ F) z)) ↔ r ∈ S) := by
  classical
  obtain ⟨h,nh,deg,criterion⟩ := normal_double_line_geometric_cubic.{u,v} F initial
  have nz := (Polynomial.map_ne_zero_iff φ.injective).mpr nh
  refine ⟨(h.map φ).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans deg)),?_⟩
  intro r z above
  rw [criterion K φ r z above,Multiset.mem_toFinset,Polynomial.mem_roots nz]

end Resolution.Lipman.FormalPointChart
