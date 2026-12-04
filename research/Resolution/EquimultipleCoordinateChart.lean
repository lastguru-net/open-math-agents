import research.Resolution.RationalDirectionTransform
import research.Resolution.FormalResidualOrderJets
import research.Resolution.PowerSeriesParameterIdeal

/-! Residual equations of equimultiple coordinate centers, including
centers of positive dimension. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries
variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- Order at least m along the coordinate subspace cut out by C. -/
def CenterOrderAtLeast (C : Finset σ) (m : ℕ) (f : MvPowerSeries σ k) : Prop :=
  ∀ d : σ →₀ ℕ, coeff d f ≠ 0 → m ≤ ∑ i ∈ C, d i

omit [Fintype σ] in
theorem chartExponent_at (T : Finset σ) (j : σ) (hj : j ∉ T) (d : σ →₀ ℕ) :
    chartExponent T j d j = ∑ i ∈ insert j T, d i := by
  simp [chartExponent,Finset.sum_insert hj]

omit [DecidableEq σ] in
private theorem center_le_degree (C : Finset σ) (d : σ →₀ ℕ) : ∑ i ∈ C, d i ≤ d.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem exists_center_transform (T : Finset σ) (j : σ) (hj : j ∉ T) (m : ℕ) (f : MvPowerSeries σ k)
    (along : CenterOrderAtLeast (insert j T) m f) :
    ∃ g : MvPowerSeries σ k, subst (chartVariable T j) f = X j^m*g := by
  apply X_pow_dvd_iff.mpr
  intro e he
  by_contra nz
  let v := subst (chartVariable (k := k) T j) f
  obtain ⟨d,hd,eq⟩ := (strict_support T j hj 0 f v (by simp [v]) e).mp nz
  have atj := DFunLike.congr_fun eq j
  simp only [chartExponent_at T j hj,Finsupp.single_zero,zero_add] at atj
  exact he.not_ge (atj ▸ along d hd)

omit [Fintype σ] [DecidableEq σ] in
private theorem chart_degree_relation {T : Finset σ} {j : σ} {m : ℕ} {d e : σ →₀ ℕ}
    (eq : chartExponent T j d = Finsupp.single j m + e) :
    d.degree + ∑ i ∈ T, d i = m+e.degree := by
  simpa only [chartExponent,map_add,Finsupp.degree_single] using congrArg Finsupp.degree eq

/-- At the rational origin of a chart for any coordinate center,
division by the original order cannot increase order. Retaining order
forces each initial monomial to involve only the nonexceptional center
coordinates and hence to be independent of the exceptional coordinate. -/
theorem center_transform_order (T : Finset σ) (j : σ) (hj : j ∉ T) (m : ℕ) (f g : MvPowerSeries σ k)
    (ord : f.order = m) (pull : subst (chartVariable T j) f = X j^m*g) :
    g.order ≤ m ∧ (g.order = m → ∀ d : σ →₀ ℕ, coeff d f ≠ 0 → d.degree = m →
      ∑ i ∈ T, d i = m ∧ d j = 0 ∧ coeff d g = coeff d f) := by
  obtain ⟨⟨d,hd,deg⟩,_⟩ := order_eq_nat.mp ord
  obtain ⟨e,he,eq⟩ := exponent_has_strict_transform T j hj m f g pull d hd
  have rel := chart_degree_relation eq
  have le := center_le_degree T d
  refine ⟨(order_le he).trans (by exact_mod_cast (show e.degree ≤ m by omega)),?_⟩
  intro same v hv vdeg
  obtain ⟨w,hw,eqw⟩ := exponent_has_strict_transform T j hj m f g pull v hv
  have relw := chart_degree_relation eqw
  have bound : m ≤ w.degree := by exact_mod_cast same ▸ order_le hw
  have full := center_le_degree (insert j T) v
  rw [Finset.sum_insert hj] at full
  have sum : ∑ i ∈ T, v i = m := by omega
  have eqm : chartExponent T j v = Finsupp.single j m+v := by simp [chartExponent,sum,add_comm]
  have co := coeff_chartExponent T j hj v f
  rw [pull,eqm,X_pow_eq,coeff_add_monomial_mul,one_mul] at co
  exact ⟨sum,by omega,co⟩

omit [Fintype σ] in
/-- The quotient by the maximal boundary monomial has a surviving term
of exponent zero along each boundary component. -/
theorem stripBoundary_normalized (E : Finset σ) (f : MvPowerSeries σ k) (nz : f ≠ 0) :
    ∀ i ∈ E, ∃ d : σ →₀ ℕ, coeff d (stripBoundary E f) ≠ 0 ∧ d i = 0 := by
  have non : f.support.Nonempty := by
    obtain ⟨d,hd,_⟩ := exists_coeff_ne_zero_and_order (ne_zero_iff_order_finite.mp nz)
    exact ⟨d,hd⟩
  intro i hi
  obtain ⟨d,hd,min⟩ := Nat.sInf_mem (non.image fun e : σ →₀ ℕ => e i)
  let b := boundaryExponent E f
  have le : b ≤ d := boundaryExponent_le_of_mem_support E f hd
  have bi : b i = d i := by simp only [b,boundaryExponent_apply,if_pos hi,← min]
  refine ⟨d-b,?_,?_⟩
  · change coeff (b+(d-b)) f ≠ 0
    rwa [add_tsub_cancel_of_le le]
  · simp [Finsupp.tsub_apply,bi]

omit [Fintype σ] in
/-- A monomial supported in E is the entire boundary factor exactly
when its cofactor has a term missing each boundary coordinate. -/
theorem stripBoundary_monomial_factor (E : Finset σ) (b : σ →₀ ℕ) (f g : MvPowerSeries σ k)
    (supp : ∀ i ∉ E, b i = 0) (eq : monomial b 1*g = f)
    (norm : ∀ i ∈ E, ∃ v : σ →₀ ℕ, coeff v g ≠ 0 ∧ v i = 0) :
    boundaryExponent E f = b ∧ stripBoundary E f = g := by
  have bound : boundaryExponent E f = b := by
    ext i
    rw [boundaryExponent_apply]
    by_cases hi : i ∈ E
    · rw [if_pos hi]
      obtain ⟨v,hv,vi⟩ := norm i hi
      have mem : b+v ∈ f.support := by
        change coeff (b+v) f ≠ 0
        rwa [← eq,coeff_add_monomial_mul,one_mul]
      apply le_antisymm
      · simpa [vi] using Nat.sInf_le (s := (fun d : σ →₀ ℕ => d i) '' f.support) ⟨b+v,mem,rfl⟩
      · have non : ((fun d : σ →₀ ℕ => d i) '' f.support).Nonempty := ⟨_,⟨_,mem,rfl⟩⟩
        apply (le_csInf_iff' non).mpr
        rintro _ ⟨w,hw,rfl⟩
        have off : b ≤ w := by
          by_contra no
          change coeff w f ≠ 0 at hw
          rw [← eq,coeff_monomial_mul,if_neg no] at hw
          exact hw rfl
        exact off i
    · simp [hi,supp i hi]
  refine ⟨bound,?_⟩
  ext v
  change coeff (boundaryExponent E f+v) f = _
  rw [bound,← eq,coeff_add_monomial_mul,one_mul]

/-- The coefficient test along a coordinate subspace agrees with
membership in the corresponding ordinary power of its defining ideal. -/
theorem centerOrder_iff_ideal_power (T : Finset σ) (j : σ) (hj : j ∉ T) (m : ℕ) (f : MvPowerSeries σ k) :
    CenterOrderAtLeast (insert j T) m f ↔ f ∈ Ideal.span (X '' (insert j (T : Set σ)))^m := by
  let C := insert j T
  let I := Ideal.span (X '' (insert j (T : Set σ))) (α := MvPowerSeries σ k)
  constructor
  · change CenterOrderAtLeast C m f → f ∈ I^m
    induction m generalizing f with
    | zero => simp
    | succ m ih =>
      intro along
      obtain ⟨g,eq,sg⟩ := exists_eq_sum_X_mul C f fun d zero => by
        by_contra nz
        have low := along d nz
        rw [Finset.sum_eq_zero (fun i hi => zero i hi)] at low
        omega
      rw [eq,pow_succ']
      apply Ideal.sum_mem
      intro i hi
      have xi : X i ∈ I := Ideal.subset_span ⟨i,by simpa [C] using hi,rfl⟩
      apply Ideal.mul_mem_mul xi (ih _ ?_)
      intro v hv
      have low := along _ (sg i hi v hv)
      simpa [Finsupp.add_apply,Finsupp.single_apply,Finset.sum_add_distrib,Finset.sum_ite_eq,hi] using low
  · intro ideal d hd
    obtain ⟨g,pull⟩ := exists_chart_division T j hj m f ideal
    obtain ⟨e,_,eq⟩ := exponent_has_strict_transform T j hj m f g pull d hd
    have atj := DFunLike.congr_fun eq j
    rw [chartExponent_at T j hj,Finsupp.add_apply,Finsupp.single_eq_same] at atj
    omega

end Resolution.Inseparable
