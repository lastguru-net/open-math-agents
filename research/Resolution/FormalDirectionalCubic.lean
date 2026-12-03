import research.Resolution.FormalChartRecenter

/-! The singular directions of the point blowup of a formal double point are
cut out on its tangent conic by its homogeneous cubic. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

private def polyShear (r s : k) : Poly k →ₐ[k] Poly k :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C r * MvPolynomial.X 0,
    MvPolynomial.X 2 + MvPolynomial.C s * MvPolynomial.X 0]

private theorem shear_polynomial (r s : k) (p : Poly k) :
    shear k r s (p : Series k) = (polyShear k r s p : Poly k) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [polyShear]
    exact (shear k r s).commutes a
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [MvPolynomial.coe_mul,map_mul,hp,MvPolynomial.coe_X,shear_X,map_mul,MvPolynomial.coe_mul]
    congr 1
    fin_cases i <;> simp [polyShear]

private theorem trunc_shear (r s : k) (n : ℕ) (F : Series k) :
    truncTotal n (shear k r s F) = truncTotal n ((polyShear k r s (truncTotal n F) : Poly k) : Series k) := by
  have high := Ideal.mem_map_of_mem (shear k r s).toRingEquiv.toRingHom (sub_truncTotal_mem_maximalIdeal_pow F n)
  rw [Ideal.map_pow,IsLocalRing.map_maximalIdeal_of_surjective (shear k r s).toRingEquiv.toRingHom
    (shear k r s).surjective] at high
  change shear k r s (F - (truncTotal n F : Series k)) ∈ _ at high
  rw [map_sub,shear_polynomial,maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at high
  apply MvPolynomial.ext
  intro d
  by_cases hd : d.degree < n
  · rw [coeff_truncTotal _ hd,coeff_truncTotal _ hd]
    apply sub_eq_zero.mp
    simpa using coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) high)
  · rw [coeff_truncTotal_eq_zero _ (by omega : n ≤ d.degree),coeff_truncTotal_eq_zero _ (by omega : n ≤ d.degree)]

private def axis : Poly k →+* Polynomial k := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X,0,0]

private theorem axis_coeff (p : Poly k) (n : ℕ) :
    (axis k p).coeff n = MvPolynomial.coeff (Finsupp.single 0 n) p := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C a =>
    cases n <;> simp [axis,MvPolynomial.coeff_C]
    intro h
    have := congrArg Finsupp.degree h
    simp at this
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
    · rw [show axis k (MvPolynomial.X 0) = Polynomial.X by simp [axis]]
      cases n with
      | zero => simp [MvPolynomial.coeff_mul_X']
      | succ n => simp only [Finsupp.single_add,MvPolynomial.coeff_mul_X,Polynomial.coeff_mul_X,hp]
    · simp [axis,MvPolynomial.coeff_mul_X',Finsupp.mem_support_iff]
    · simp [axis,MvPolynomial.coeff_mul_X',Finsupp.mem_support_iff]

private def ray (w : Fin 3 → k) : Poly k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (w i) * Polynomial.X)

private theorem axis_polyShear (p : Poly k) (r s : k) : axis k (polyShear k r s p) = ray k ![1,r,s] p := by
  suffices eq : (axis k).comp (polyShear k r s).toRingHom = ray k ![1,r,s] from RingHom.congr_fun eq p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [polyShear,axis,ray]
  · intro i
    fin_cases i <;> simp [polyShear,axis,ray]

private theorem ray_coeff (w : Fin 3 → k) (p : Poly k) (n : ℕ) :
    (ray k w p).coeff n = MvPolynomial.eval w (MvPolynomial.homogeneousComponent n p) := by
  classical
  rw [ray,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq',Polynomial.finsetSum_coeff,
    MvPolynomial.homogeneousComponent_apply,map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  have prod : (∏ i : Fin 3, (Polynomial.C (w i) * Polynomial.X) ^ d i) =
      Polynomial.C (∏ i : Fin 3, w i ^ d i) * Polynomial.X ^ d.degree := by
    simp only [mul_pow,Finset.prod_mul_distrib,← map_pow,← map_prod,← Finset.prod_pow_eq_pow_sum,Finsupp.degree_eq_sum]
  rw [prod,← mul_assoc,← map_mul,Polynomial.coeff_C_mul_X_pow]
  simp [MvPolynomial.eval_monomial,Finsupp.prod_pow,eq_comm]

/-- The degree-n homogeneous polynomial of the input; all its coefficients come
from the truncation at n+1. -/
def homogeneousJet (n : ℕ) (F : Series k) : Poly k :=
  MvPolynomial.homogeneousComponent n (truncTotal (n+1) F)

theorem eval_homogeneousJet (F : Series k) (w : Fin 3 → k) (n : ℕ) :
    MvPolynomial.eval w (homogeneousJet k n F) =
      (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (w i) * Polynomial.X)
        (truncTotal (n+1) F)).coeff n :=
  (ray_coeff k w _ n).symm

/-- The coefficient of x^n after recentering equals the degree-n part of the
original equation evaluated at [1:r:s]. -/
theorem directional_coefficient (F : Series k) (r s : k) (n : ℕ) :
    coeff (Finsupp.single 0 n) (shear k r s F) = MvPolynomial.eval ![1,r,s] (homogeneousJet k n F) := by
  have h := congrArg (MvPolynomial.coeff (Finsupp.single 0 n)) (trunc_shear k r s (n+1) F)
  have low : (Finsupp.single (0 : Fin 3) n).degree < n+1 := by simp
  rw [coeff_truncTotal _ low,coeff_truncTotal _ low,MvPolynomial.coeff_coe,← axis_coeff,axis_polyShear,ray_coeff] at h
  exact h

/-- The tangent conic in coordinates recentered at [1:r:s]. -/
def shiftedConic (q : TernaryConicCoefficients k) (r s : k) : TernaryConicCoefficients k :=
  ⟨q.form ![1,r,s],q.xy+2*q.yy*r+q.yz*s,q.xz+q.yz*r+2*q.zz*s,q.yy,q.yz,q.zz⟩

private theorem conic_totalDegree (q : TernaryConicCoefficients k) : q.equation.totalDegree ≤ 2 := by
  let h (i : Fin 3) := MvPolynomial.isHomogeneous_X (R := k) i
  apply MvPolynomial.IsHomogeneous.totalDegree_le
  simpa only [TernaryConicCoefficients.equation,mul_assoc] using
    (((((((h 0).pow 2).C_mul q.xx).add (((h 0).mul (h 1)).C_mul q.xy)).add
      (((h 0).mul (h 2)).C_mul q.xz)).add (((h 1).pow 2).C_mul q.yy)).add
      (((h 1).mul (h 2)).C_mul q.yz)).add (((h 2).pow 2).C_mul q.zz)

theorem trunc_shear_of_tangent (F : Series k) (q : TernaryConicCoefficients k) (r s : k)
    (initial : truncTotal 3 F = q.equation) :
    truncTotal 3 (shear k r s F) = (shiftedConic k q r s).equation := by
  rw [trunc_shear,initial]
  have eq : polyShear k r s q.equation = (shiftedConic k q r s).equation := by
    simp [TernaryConicCoefficients.equation,polyShear,shiftedConic,TernaryConicCoefficients.form,
      ternaryConic_apply,map_ofNat]
    ring
  rw [eq]
  exact (truncTotal_coe_eq_self_iff _ (by decide : 3 ≠ 0)).mpr (lt_of_le_of_lt (conic_totalDegree k _) (by decide))

private theorem shifted_conic_nonzero (q : TernaryConicCoefficients k) (r s : k)
    (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) :
    let t := shiftedConic k q r s
    planeConic t.xx t.xy t.xz t.yy t.yz t.zz ≠ 0 := by
  let t := shiftedConic k q r s
  intro _t h
  have eq : planeConic t.xx t.xy t.xz t.yy t.yz t.zz = planeConic (0:k) 0 0 0 0 0 :=
    h.trans (by simp [planeConic])
  obtain ⟨xx,xy,xz,yy,yz,zz⟩ := planeConic_coefficients eq
  change q.yy = 0 at yy
  change q.yz = 0 at yz
  change q.zz = 0 at zz
  have xy' : q.xy = 0 := by simpa [t,shiftedConic,yy,yz] using xy
  have xz' : q.xz = 0 := by simpa [t,shiftedConic,yz,zz] using xz
  have xx' : q.xx = 0 := by
    simpa [t,shiftedConic,TernaryConicCoefficients.form,ternaryConic_apply,xy',xz',yy,yz,zz] using xx
  exact nz (by simp [planeConic,xx',xy',xz',yy,yz,zz])

private theorem radical_direction_iff (q : TernaryConicCoefficients k) (r s : k)
    (onConic : q.form ![1,r,s] = 0) :
    ![1,0,0] ∈ (shiftedConic k q r s).form.radical ↔ ![1,r,s] ∈ q.form.radical := by
  let t := shiftedConic k q r s
  have origin : t.xx = 0 := onConic
  rw [centered_radical_iff k t origin,QuadraticMap.mem_radical_iff']
  have zero := onConic
  simp [TernaryConicCoefficients.form,ternaryConic_apply] at zero
  constructor
  · rintro ⟨left,right⟩
    change q.xy+2*q.yy*r+q.yz*s = 0 at left
    change q.xz+q.yz*r+2*q.zz*s = 0 at right
    refine ⟨onConic,fun n => ?_⟩
    simp [TernaryConicCoefficients.form,ternaryConic_apply,Matrix.vecHead,Matrix.vecTail]
    linear_combination zero + n 0*(2*zero-r*left-s*right) + n 1*left + n 2*right
  · rintro ⟨_,tr⟩
    have hy := tr ![0,1,0]
    have hz := tr ![0,0,1]
    simp [TernaryConicCoefficients.form,ternaryConic_apply] at hy hz
    change q.xy+2*q.yy*r+q.yz*s = 0 ∧ q.xz+q.yz*r+2*q.zz*s = 0
    exact ⟨by linear_combination hy-zero, by linear_combination hz-zero⟩

/-- An intrinsic test on the first chart: at any rational point of the tangent
conic, the blowup stalk is singular iff the direction is in the radical of the
original quadratic form and the original homogeneous cubic vanishes there. -/
theorem singular_directions_on_first_chart (F : Series k) (q : TernaryConicCoefficients k) (r s : k)
    (initial : truncTotal 3 F = q.equation) (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0)
    (onConic : q.form ![1,r,s] = 0) (z : PrimeSpectrum (surfaceChart k F))
    (above : z.asIdeal.comap (surfaceChartMap k F) = centerAt k r s) :
    (¬ IsRegularLocalRing (chartStalk k F z)) ↔
      ![1,r,s] ∈ q.form.radical ∧ MvPolynomial.eval ![1,r,s] (homogeneousJet k 3 F) = 0 := by
  refine (singular_stalk_at_rational_direction_iff k F r s _ (trunc_shear_of_tangent k F q r s initial)
    (shifted_conic_nonzero k q r s nz) onConic z above).trans ?_
  rw [radical_direction_iff k q r s onConic,directional_coefficient]

end Resolution.Lipman.FormalPointChart
