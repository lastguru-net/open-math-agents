import research.Resolution.CurveCenterPersistence

/-! A bound on repeated strict transforms at the origin of a fixed
codimension-two chart. It is measured by individual terms of the
original equation and holds in every characteristic. -/

noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- After N successive charts the budget in the exceptional exponent is
the original exponent plus N times the total in the other center
coordinates, less the N exceptional divisions. -/
theorem repeated_chart_term (T : Finset σ) (j : σ) (hj : j ∉ T) (m N : ℕ) (F : ℕ → MvPowerSeries σ k)
    (steps : ∀ n < N, subst (chartVariable T j) (F n) = X j^m*F (n+1))
    (d : σ →₀ ℕ) (hd : coeff d (F 0) ≠ 0) :
    ∃ e : σ →₀ ℕ, coeff e (F N) = coeff d (F 0) ∧ (∀ l, l ≠ j → e l = d l) ∧
      e j + N*m = d j+N*(∑ l ∈ T, d l) := by
  induction N with
  | zero => exact ⟨d,rfl,fun _ _ => rfl,by simp⟩
  | succ n ih =>
    obtain ⟨e,co,off,bal⟩ := ih fun r hr => steps r (Nat.lt_succ_of_lt hr)
    have step := steps n (Nat.lt_succ_self n)
    obtain ⟨w,_,ex⟩ := exponent_has_strict_transform T j hj m _ _ step e (co ▸ hd)
    have wo (l : σ) (ne : l ≠ j) : e l = w l := by
      simpa [chartExponent,Finsupp.single_eq_of_ne ne] using DFunLike.congr_fun ex l
    have sum : (∑ l ∈ T, e l) = ∑ l ∈ T, d l :=
      Finset.sum_congr rfl fun l hl => off l (fun eq => hj (eq ▸ hl))
    have wj : e j + (∑ l ∈ T, d l) = m + w j := by
      simpa [chartExponent,sum] using DFunLike.congr_fun ex j
    have cf := coeff_chartExponent T j hj e (F n)
    rw [step,ex,X_pow_eq,coeff_add_monomial_mul,one_mul] at cf
    refine ⟨w,cf.trans co,fun l hl => (wo l hl).symm.trans (off l hl),?_⟩
    simp only [Nat.succ_mul]
    omega

/-- An infinite sequence with constant exceptional division forces the
original series to vanish to this order along the entire coordinate
subspace defined by the nonexceptional center coordinates. -/
theorem repeated_chart_center (T : Finset σ) (j : σ) (hj : j ∉ T) (m : ℕ) (F : ℕ → MvPowerSeries σ k)
    (steps : ∀ n, subst (chartVariable T j) (F n) = X j^m*F (n+1)) :
    CenterOrderAtLeast T m (F 0) := by
  intro d hd
  let s := ∑ l ∈ T, d l
  change m ≤ s
  by_contra! low
  obtain ⟨_,_,_,bd⟩ := repeated_chart_term T j hj m (d j+1) F (fun n _ => steps n) d hd
  change _ + (d j+1)*m = d j+(d j+1)*s at bd
  have gap : (d j+1)*(m-s) ≤ d j := by rw [Nat.mul_sub]; omega
  have one : 1 ≤ m-s := by omega
  have le := Nat.mul_le_mul_left (d j+1) one
  omega

/-- Trace one original term through the first N successive charts.
Its exponent in the ruling variable is unchanged, and its exceptional
exponent gains d_i and loses m at each step. -/
theorem repeated_curve_term (i j : σ) (ij : i ≠ j) (m N : ℕ) (F : ℕ → MvPowerSeries σ k)
    (steps : ∀ n < N, subst (chartVariable {i} j) (F n) = X j^m * F (n+1))
    (d : σ →₀ ℕ) (hd : coeff d (F 0) ≠ 0) :
    ∃ e : σ →₀ ℕ, coeff e (F N) = coeff d (F 0) ∧ e i = d i ∧
      e j + N*m = d j + N*d i := by
  have hj : j ∉ ({i} : Finset σ) := by simpa using ij.symm
  obtain ⟨e,co,off,bal⟩ := repeated_chart_term {i} j hj m N F steps d hd
  exact ⟨e,co,off i ij,by simpa using bal⟩

/-- A term involving fewer than m copies of the ruling variable gives
an explicit bound on the number of permissible repetitions. -/
theorem repeated_curve_bound (i j : σ) (ij : i ≠ j) (m N : ℕ) (F : ℕ → MvPowerSeries σ k)
    (steps : ∀ n < N, subst (chartVariable {i} j) (F n) = X j^m * F (n+1))
    (d : σ →₀ ℕ) (hd : coeff d (F 0) ≠ 0) :
    N*(m-d i) ≤ d j := by
  obtain ⟨_,_,_,bal⟩ := repeated_curve_term i j ij m N F steps d hd
  rw [Nat.mul_sub]
  omega

/-- An infinite succession at fixed order in this chart forces the
original equation to be a pure coordinate power times a unit. -/
theorem repeated_curve_unit (i j : σ) (ij : i ≠ j) (m : ℕ) (F : ℕ → MvPowerSeries σ k)
    (ord : (F 0).order = m)
    (steps : ∀ n, subst (chartVariable {i} j) (F n) = X j^m * F (n+1)) :
    ∃ u : MvPowerSeries σ k, IsUnit u ∧ F 0 = X i^m*u := by
  have all (d : σ →₀ ℕ) (hd : coeff d (F 0) ≠ 0) : m ≤ d i := by
    by_contra! low
    have bd := repeated_curve_bound i j ij m (d j+1) F (fun n _ => steps n) d hd
    have one : 1 ≤ m-d i := by omega
    have le := Nat.mul_le_mul_left (d j+1) one
    omega
  obtain ⟨u,eq⟩ := X_pow_dvd_iff.mpr (fun d low => not_ne_iff.mp fun hd => low.not_ge (all d hd))
  obtain ⟨⟨d,hd,deg⟩,_⟩ := order_eq_nat.mp ord
  have di : d i = m := le_antisymm ((Finsupp.le_degree i d).trans_eq deg) (all d hd)
  have pure := single_of_degree i deg di
  have co : coeff (Finsupp.single i m+0) (F 0) ≠ 0 := by simpa only [add_zero,← pure] using hd
  rw [eq,X_pow_eq,coeff_add_monomial_mul,one_mul,coeff_zero_eq_constantCoeff_apply] at co
  exact ⟨u,isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr co),eq⟩

end Resolution.PointTransform
