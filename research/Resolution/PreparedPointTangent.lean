import research.Resolution.HypersurfaceDirectrix
import research.Resolution.PreparedCurveCenter
import research.Resolution.TernaryTangentGradient

/-! A persistent point chart of a prepared purely inseparable cover
annihilates the differential of the initial coefficient, even when a new
translation of the cover coordinate is needed after blowing up. -/

noncomputable section
namespace Resolution.PointTransform
open MvPolynomial
variable {k : Type*} {σ : Type} [Field k] [Fintype σ] [DecidableEq σ]

/-- Derivative of a polynomial in the exceptional variable after a linear shear. -/
theorem pderiv_shear (j : σ) (a : σ → k) (H : MvPolynomial σ k) :
    pderiv j (shearPoly j a H) = shearPoly j a (∑ i, C (direction j a i)*pderiv i H) := by
  have base (i : σ) : pderiv j (shearPoly j a (X i)) = C (direction j a i) := by
    by_cases ij : i = j
    · simp [shearPoly,ij,direction,pderiv_X]
    · simp [shearPoly,ij,direction,pderiv_X]
  induction H using MvPolynomial.induction_on with
  | C c => simp [shearPoly]
  | add F G hF hG => simpa only [map_add,mul_add,Finset.sum_add_distrib] using congrArg₂ (·+·) hF hG
  | mul_X F l ih =>
    have value : (∑ i : σ, C (direction j a i)*pderiv i (F*X l)) =
        X l*(∑ i : σ, C (direction j a i)*pderiv i F) + F*C (direction j a l) := by
      simp only [Derivation.leibniz,smul_eq_mul,pderiv_X,Pi.single_apply,mul_add,Finset.sum_add_distrib,
        Finset.mul_sum]
      simp [mul_ite,mul_left_comm,mul_comm,add_comm]
    rw [map_mul,Derivation.leibniz,base,ih,value,map_add,map_mul,map_mul]
    simp [smul_eq_mul,shearPoly,add_comm]

omit [Fintype σ] in
theorem shearPoly_injective (j : σ) (a : σ → k) : Function.Injective (shearPoly j a) := by
  have back : (shearPoly j (-a)).comp (shearPoly j a) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases ij : i = j <;> simp [shearPoly,ij]
  exact Function.LeftInverse.injective (g := shearPoly j (-a)) (fun x => AlgHom.congr_fun back x)

end Resolution.PointTransform

namespace Resolution.Inseparable
open MvPowerSeries PointTransform
variable {k : Type*} {σ : Type} [Field k] [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem initialPolynomial_homogeneous (f : MvPowerSeries σ k) {m : ℕ} (ord : f.order = m) :
    (initialPolynomial f).IsHomogeneous m := by
  unfold initialPolynomial
  rw [ord,ENat.toNat_natCast]
  exact MvPolynomial.homogeneousComponent_isHomogeneous _ _

private theorem shear_initial_coeff (j : σ) (a : σ → k) (f : MvPowerSeries σ k)
    {m : ℕ} (ord : f.order = m) (v : σ →₀ ℕ) (deg : v.degree = m) :
    MvPolynomial.coeff v (shearPoly j a (initialPolynomial f)) = coeff v (subst (shearVariable j a) f) := by
  have tail : ((m+1 : ℕ) : ℕ∞) ≤ (f-(initialPolynomial f : MvPowerSeries σ k)).order := by
    apply le_order
    intro d lt
    rw [map_sub,MvPolynomial.coeff_coe,coeff_initialPolynomial,ord,ENat.toNat_natCast]
    by_cases h : d.degree = m
    · simp [h]
    · have lt_nat : d.degree < m+1 := by exact_mod_cast lt
      have lower : (d.degree : ℕ∞) < f.order := by rw [ord]; exact_mod_cast (show d.degree < m by omega)
      simp [h,coeff_of_lt_order lower]
  have small : (v.degree : ℕ∞) < (subst (shearVariable j a) (f-(initialPolynomial f : MvPowerSeries σ k))).order := by
    rw [order_shear,deg]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) tail
  have eq := coeff_of_lt_order small
  rw [subst_sub (shear_hasSubst j a),← coe_shearPoly,map_sub,MvPolynomial.coeff_coe,sub_eq_zero] at eq
  exact eq.symm

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- If the maximal residual order survives, the old tangent differential
annihilates the point direction. The order m can exceed p. -/
theorem gradient_vanishes_of_divisible_point {n : ℕ} (div : p ∣ n) (j : σ) (a : σ → k) (f g t : MvPowerSeries σ k)
    (m : ℕ) (ord : (prepared p f).order = m) (_hp : n ≤ m)
    (pull : subst (pointVariable j a) (prepared p f) = X j^n*(g+t^p))
    (persist : (2*m-n : ℕ) ≤ (prepared p g).order) :
    ∑ i, MvPolynomial.C (direction j a i)*MvPolynomial.pderiv i (initialPolynomial (prepared p f)) = 0 := by
  let h := prepared p f
  let H := initialPolynomial h
  have keep : prepared p (g+t^p) = prepared p g := by
    simpa only [add_sub_cancel_right] using (prepared_translate p (g+t^p) t).symm
  have bound := (prepared_point_division_iff p div j a h (g+t^p) (2*m-n) pull).mp (keep ▸ persist)
  have hom := homogeneous_shear j a H (initialPolynomial_homogeneous h ord)
  apply shearPoly_injective j a
  rw [map_zero,← pderiv_shear]
  ext w
  rw [MvPolynomial.coeff_pderiv,MvPolynomial.coeff_zero]
  let d := w+Finsupp.single j 1
  have dj : d j = w j+1 := by simp [d]
  by_cases deg : d.degree = m
  · by_cases div : p ∣ d j
    · have z := (CharP.cast_eq_zero_iff k p _).mpr div
      rw [dj,Nat.cast_add,Nat.cast_one] at z
      rw [z,mul_zero]
    · have off : d ∉ Set.range (fun e : σ →₀ ℕ => p • e) := by
        rintro ⟨v,eq⟩
        exact div ⟨v j,by simp [← eq]⟩
      have kill : coeff d (prepared p (subst (shearVariable j a) h)) = 0 := by
        by_contra nz
        have := bound d nz
        omega
      rw [coeff_prepared_off_multiples p _ _ off] at kill
      have zero := (shear_initial_coeff j a h ord d deg).trans kill
      exact mul_eq_zero_of_left zero _
  · have z : MvPolynomial.coeff d (shearPoly j a H) = 0 := by
      contrapose! deg
      exact (hom.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr deg)).symm
    exact mul_eq_zero_of_left z _

/-- If the maximal residual order survives, the old tangent differential
annihilates the point direction. The order m can exceed p. -/
theorem gradient_vanishes_of_persistent_point (j : σ) (a : σ → k) (f g t : MvPowerSeries σ k)
    (m : ℕ) (ord : (prepared p f).order = m) (hp : p ≤ m)
    (pull : subst (pointVariable j a) (prepared p f) = X j^p*(g+t^p))
    (persist : (2*m-p : ℕ) ≤ (prepared p g).order) :
    ∑ i, MvPolynomial.C (direction j a i)*MvPolynomial.pderiv i (initialPolynomial (prepared p f)) = 0 :=
  gradient_vanishes_of_divisible_point p (dvd_refl _) j a f g t m ord hp pull persist

end Resolution.Inseparable
