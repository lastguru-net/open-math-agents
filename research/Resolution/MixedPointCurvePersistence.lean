import research.Resolution.RepeatedCurveChart
import research.Resolution.RationalPointCoverArc

/-! A repeated point chart modulo the prescribed power of its transverse
ideal. The exceptional exponent of every term below this power strictly
decreases. The translations in the cover coordinate can be rectified
simultaneously by a sequence of formal power series. -/
noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- Errors whose transverse order is at least m do not affect the
obstruction to infinitely many divisions of order m. -/
theorem repeated_chart_center_with_errors (T : Finset σ) (j : σ) (hj : j ∉ T) (m : ℕ)
    (F E : ℕ → MvPowerSeries σ k) (high : ∀ i, CenterOrderAtLeast T m (E i))
    (step : ∀ i, subst (chartVariable T j) (F i)=X j^m*(F (i+1)+E i)) (i : ℕ) :
    CenterOrderAtLeast T m (F i) := by
  intro d hd
  by_contra! low
  generalize eq : d j = r
  induction r using Nat.strong_induction_on generalizing i d with
  | h r ih =>
    obtain ⟨w,nz,ex⟩ := exponent_has_strict_transform T j hj m _ _ (step i) d hd
    have same : ∑ l ∈ T, d l = ∑ l ∈ T, w l := by
      apply Finset.sum_congr rfl
      intro l hl
      have ne : l ≠ j := fun e => hj (e ▸ hl)
      simpa [chartExponent,Finsupp.single_eq_of_ne ne] using DFunLike.congr_fun ex l
    have bal : d j+(∑ l ∈ T, d l)=m+w j := by
      simpa [chartExponent] using DFunLike.congr_fun ex j
    have next : (∑ l ∈ T, w l) < m := same ▸ low
    have zero : coeff w (E i)=0 := not_ne_iff.mp (fun h => next.not_ge (high i w h))
    rw [map_add,zero,add_zero] at nz
    exact ih (w j) (by omega) (i+1) w nz next rfl

omit [Fintype σ] in
private def tailCoeff (j : σ) (t : ℕ → MvPowerSeries σ k) : ℕ → ℕ → (σ →₀ ℕ) → k
  | 0,_,_ => 0
  | m+1,n,d => tailCoeff j t m (n+1) (d-Finsupp.single j 1)-coeff (d-Finsupp.single j 1) (t n)

omit [Fintype σ] [DecidableEq σ] in
/-- An arbitrary sequence of changes of ordinate can be summed in the
exceptional variable, coefficient by coefficient. -/
theorem exceptional_translation_tail (j : σ) (t : ℕ → MvPowerSeries σ k) :
    ∃ b : ℕ → MvPowerSeries σ k, ∀ n, b n=X j*(b (n+1)-t n) := by
  let b (n : ℕ) : MvPowerSeries σ k := fun d => tailCoeff j t (d j) n d
  refine ⟨b,fun n => ?_⟩
  ext d
  rw [X,coeff_monomial_mul]
  change tailCoeff j t (d j) n d=_
  cases h : d j with
  | zero =>
    rw [if_neg (by simp [Finsupp.single_le_iff,h])]
    rfl
  | succ m =>
    rw [if_pos (by simp [Finsupp.single_le_iff,h]),one_mul,map_sub]
    change _=tailCoeff j t ((d-Finsupp.single j 1 : σ →₀ ℕ) j) (n+1) _-_
    simp only [Finsupp.tsub_apply,Finsupp.single_eq_same,h,Nat.add_sub_cancel]
    rfl

/-- Substitution in a point chart is the identity modulo its transverse ideal. -/
theorem point_chart_difference (T : Finset σ) (j : σ) (hj : j ∉ T) (f : MvPowerSeries σ k) :
    CenterOrderAtLeast T 1 (subst (chartVariable T j) f-f) := by
  intro d nz
  by_contra! low
  have zero : (∑ l ∈ T, d l)=0 := by omega
  have same := coeff_chartExponent T j hj d f
  simp only [chartExponent,zero,Finsupp.single_zero,add_zero] at same
  exact nz (by rw [map_sub,same,sub_self])

end Resolution.PointTransform
