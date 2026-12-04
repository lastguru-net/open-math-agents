import research.Resolution.EquimultipleCoordinateChart

/-! The complete boundary factor of a divided coordinate chart, when
the residual equation has constant order along the center. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries
variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- Off the exceptional coordinate the old exponents stay the same.
The new exceptional exponent records the order along the center, after
subtracting the exceptional power used to divide the entire equation. -/
def transformedBoundary (T : Finset σ) (j : σ) (b : σ →₀ ℕ) (m p : ℕ) : σ →₀ ℕ :=
  b.erase j + Finsupp.single j (chartExponent T j b j + m - p)

/-- For an equimultiple residual equation, stripping the boundary after
the blowup gives precisely the strict transform of the old residual
equation divided by its own order. -/
theorem stripBoundary_coordinate_chart (E T : Finset σ) (j : σ) (hj : j ∉ T)
    (p m : ℕ) (f g : MvPowerSeries σ k) (ord : (stripBoundary E f).order = m)
    (along : CenterOrderAtLeast (insert j T) m (stripBoundary E f))
    (pull : subst (chartVariable T j) f = X j^p*g) :
    boundaryExponent (insert j E) g = transformedBoundary T j (boundaryExponent E f) m p ∧
    subst (chartVariable T j) (stripBoundary E f) = X j^m*stripBoundary (insert j E) g := by
  let b := boundaryExponent E f
  let b' := transformedBoundary T j b m p
  let F := stripBoundary E f
  let C := insert j T
  obtain ⟨r,div⟩ := exists_center_transform T j hj m F along
  obtain ⟨⟨v,hv,deg⟩,_⟩ := order_eq_nat.mp ord
  have center : ∑ i ∈ C, v i = m := by
    apply le_antisymm _ (along v hv)
    rw [← deg,Finsupp.degree_eq_sum]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have term : coeff (b+v) f ≠ 0 := hv
  obtain ⟨e,_,eq⟩ := exponent_has_strict_transform T j hj p f g pull _ term
  have power : p ≤ chartExponent T j b j+m := by
    have atj := DFunLike.congr_fun eq j
    rw [chartExponent_at T j hj,Finsupp.add_apply,Finsupp.single_eq_same] at atj
    simp only [Finsupp.add_apply,Finset.sum_add_distrib] at atj
    rw [chartExponent_at T j hj]
    dsimp only [C] at center
    omega
  have expEq : chartExponent T j b+Finsupp.single j m = Finsupp.single j p+b' := by
    ext i
    by_cases hi : i = j
    · subst i
      simp only [b',transformedBoundary,Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.erase_same,zero_add]
      omega
    · simp [b',transformedBoundary,chartExponent,Finsupp.single_eq_of_ne hi,Finsupp.erase_ne hi]
  have eqmul : (X j)^p*(monomial b' 1*r) = (X j)^p*g := by
    rw [← pull,← boundary_factorization E f,subst_mul (chart_hasSubst T j),
      subst_monomial (chart_hasSubst T j),(algebraMap k (MvPowerSeries σ k)).map_one,one_mul,chart_product]
    change _ = monomial (chartExponent T j b) 1 * subst (chartVariable (k := k) T j) F
    rw [div,X_pow_eq,X_pow_eq,← mul_assoc,← mul_assoc,monomial_mul_monomial,monomial_mul_monomial,expEq]
  have fac : monomial b' 1*r = g := by
    ext w
    have cf := congrArg (coeff (Finsupp.single j p+w)) eqmul
    simpa only [X_pow_eq,coeff_add_monomial_mul,one_mul] using cf
  have supp (i : σ) (out : i ∉ insert j E) : b' i = 0 := by
    have ne : i ≠ j := fun eq => out (eq ▸ Finset.mem_insert_self _ _)
    have no : i ∉ E := fun h => out (Finset.mem_insert_of_mem h)
    simp [b',transformedBoundary,Finsupp.erase_ne ne,Finsupp.single_eq_of_ne ne,b,boundaryExponent_apply,no]
  have nf : f ≠ 0 := by
    intro zero
    exact term (by rw [zero,map_zero])
  have norm (i : σ) (hi : i ∈ insert j E) : ∃ d, coeff d r ≠ 0 ∧ d i = 0 := by
    by_cases same : i = j
    · subst i
      obtain ⟨w,hw,rel⟩ := exponent_has_strict_transform T j hj m F r div v hv
      have atj := DFunLike.congr_fun rel j
      rw [chartExponent_at T j hj,Finsupp.add_apply,Finsupp.single_eq_same] at atj
      exact ⟨w,hw,by dsimp only [C] at center; omega⟩
    · obtain ⟨u,hu,ui⟩ := stripBoundary_normalized E f nf i ((Finset.mem_insert.mp hi).resolve_left same)
      obtain ⟨w,hw,rel⟩ := exponent_has_strict_transform T j hj m F r div u hu
      have ati := DFunLike.congr_fun rel i
      exact ⟨w,hw,by simpa [chartExponent,Finsupp.single_eq_of_ne same,ui] using ati.symm⟩
  obtain ⟨bd,rest⟩ := stripBoundary_monomial_factor (insert j E) b' g r supp fac norm
  exact ⟨bd,rest.symm ▸ div⟩

end Resolution.Inseparable
