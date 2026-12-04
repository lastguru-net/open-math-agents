import research.Resolution.InseparableBlowup

/-! Exact coefficient support under substitution and exceptional division
on an unshifted formal coordinate chart. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries
variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
theorem chartExponent_injective (T : Finset σ) (j : σ) (hj : j ∉ T) :
    Function.Injective (chartExponent T j) := by
  intro d e eq
  have off (i : σ) (hi : i ≠ j) : d i = e i := by
    simpa [chartExponent,Finsupp.single_eq_of_ne hi] using DFunLike.congr_fun eq i
  have sum : ∑ i ∈ T, d i = ∑ i ∈ T, e i :=
    Finset.sum_congr rfl (fun i hi => off i (fun h => hj (h ▸ hi)))
  ext i
  by_cases hi : i = j
  · subst i
    simpa [chartExponent,sum] using DFunLike.congr_fun eq j
  · exact off i hi

theorem coeff_chartExponent (T : Finset σ) (j : σ) (hj : j ∉ T) (d : σ →₀ ℕ)
    (f : MvPowerSeries σ k) :
    coeff (chartExponent T j d) (subst (chartVariable (k := k) T j) f) = coeff d f := by
  rw [coeff_subst (chart_hasSubst (k := k) T j),finsum_eq_single _ d]
  · rw [chart_product,coeff_monomial_same,smul_eq_mul,mul_one]
  · intro v hv
    rw [chart_product,coeff_monomial_ne (fun eq => hv ((chartExponent_injective T j hj eq).symm)),smul_zero]

theorem strict_support (T : Finset σ) (j : σ) (hj : j ∉ T) (n : ℕ) (f g : MvPowerSeries σ k)
    (pull : subst (chartVariable (k := k) T j) f = (X j)^n*g) (e : σ →₀ ℕ) :
    coeff e g ≠ 0 ↔ ∃ d : σ →₀ ℕ, coeff d f ≠ 0 ∧ chartExponent T j d = Finsupp.single j n + e := by
  have val : coeff (Finsupp.single j n + e) (subst (chartVariable (k := k) T j) f) = coeff e g := by
    rw [pull,X_pow_eq,coeff_add_monomial_mul,one_mul]
  constructor
  · intro he
    by_contra! no
    apply he
    rw [← val,coeff_subst (chart_hasSubst (k := k) T j)]
    apply finsum_eq_zero_of_forall_eq_zero
    intro d
    by_cases hd : coeff d f = 0
    · rw [hd,zero_smul]
    · rw [chart_product,coeff_monomial_ne (Ne.symm (no d hd)),smul_zero]
  · rintro ⟨d,hd,eq⟩
    rwa [← val,← eq,coeff_chartExponent T j hj]

theorem exponent_has_strict_transform (T : Finset σ) (j : σ) (hj : j ∉ T) (n : ℕ)
    (f g : MvPowerSeries σ k) (pull : subst (chartVariable (k := k) T j) f = (X j)^n*g)
    (d : σ →₀ ℕ) (hd : coeff d f ≠ 0) :
    ∃ e, coeff e g ≠ 0 ∧ chartExponent T j d = Finsupp.single j n + e := by
  rw [← coeff_chartExponent T j hj d f,pull,X_pow_eq,coeff_monomial_mul] at hd
  split_ifs at hd with le
  · exact ⟨_,by simpa using hd,(add_tsub_cancel_of_le le).symm⟩
  · exact (hd rfl).elim

end Resolution.Inseparable
