import research.Resolution.OrderPPointOrCurve
import research.Resolution.PreparedPointTangent
import research.Resolution.FormalZeroAdaptedOrder

/-! In a point chart of a pure cover, divide the ordinate by the floor
of the coefficient order divided by p. If there is a nonzero remainder,
all terms of the lowest exceptional degree survive preparation. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries PointTransform IsLocalRing
universe u v
variable {k : Type u} {σ : Type} [Field k] [Fintype σ] [DecidableEq σ]

theorem homogeneous_axis_coeff_ne_zero (H : MvPolynomial σ k) {m : ℕ} (hom : H.IsHomogeneous m) (j : σ)
    (active : MvPolynomial.eval (Pi.single j 1) H ≠ 0) :
    MvPolynomial.coeff (Finsupp.single j m) H ≠ 0 := by
  classical
  rw [MvPolynomial.eval_eq'] at active
  obtain ⟨d,hd,term⟩ := Finset.exists_ne_zero_of_sum_ne_zero active
  have nz : ∀ i : σ, ((Pi.single j 1 : σ → k) i)^(d i) ≠ 0 := by
    intro i zero
    exact term (by rw [Finset.prod_eq_zero (Finset.mem_univ i) zero,mul_zero])
  have eq : d = Finsupp.single j (d j) := by
    ext i
    by_cases ij : i = j
    · simp [ij]
    · have di := nz i
      rw [Pi.single_eq_of_ne ij] at di
      simpa [Finsupp.single_eq_of_ne ij] using (by_contra (fun non => di (zero_pow non)) : d i = 0)
  have jd : d j = m := by
    have deg : d.degree=m := (hom.degree_eq_sum_deg_support hd).symm
    conv at deg => lhs; rw [eq,Finsupp.degree_single]
    exact deg
  have same : d = Finsupp.single j m := eq.trans (by rw [jd])
  exact same ▸ MvPolynomial.mem_support_iff.mp hd

omit [Fintype σ] in
theorem shear_eval_axis (H : MvPolynomial σ k) (j : σ) (a : σ → k) :
    MvPolynomial.eval (Pi.single j 1) (shearPoly j a H) = MvPolynomial.eval (direction j a) H := by
  have eq : (MvPolynomial.eval (Pi.single j 1)).comp (shearPoly j a).toRingHom =
      MvPolynomial.eval (direction j a) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [shearPoly]
    · intro i
      by_cases ij : i = j <;> simp [shearPoly,direction,ij]
  exact RingHom.congr_fun eq H

omit [Fintype σ] in
private theorem transverse_derivative_shear (H : MvPolynomial σ k) (i j : σ) (ij : i ≠ j) (a : σ → k) :
    MvPolynomial.pderiv i (shearPoly j a H) = shearPoly j a (MvPolynomial.pderiv i H) := by
  classical
  have vars (l : σ) : MvPolynomial.pderiv i (shearPoly j a (MvPolynomial.X l)) =
      shearPoly j a (MvPolynomial.pderiv i (MvPolynomial.X l)) := by
    by_cases lj : l = j <;> by_cases li : l = i <;>
      simp_all [shearPoly,MvPolynomial.pderiv_X,Derivation.leibniz,smul_eq_mul]
  induction H using MvPolynomial.induction_on with
  | C c => simp [shearPoly]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f l ih =>
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,vars,ih,map_add]

/-- Restriction of the divided transform to the exceptional divisor
retains every coefficient of the sheared degree-m tangent polynomial. -/
theorem point_tangent_initial_slice {m : ℕ} (j : σ) (a : σ → k) (h v : MvPowerSeries σ k)
    (ord : h.order=m) (pull : subst (pointVariable j a) h = X j^m*v) (d : σ →₀ ℕ) (deg : d.degree=m) :
    coeff (d.erase j) v = MvPolynomial.coeff d (shearPoly j a (initialPolynomial h)) := by
  have sum : (∑ i ∈ other j, d i) + d j = m := by
    rw [← deg,Finsupp.degree_eq_sum]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have ex : chartExponent (other j) j d = Finsupp.single j m + d.erase j := by
    ext i
    by_cases ij : i = j
    · subst i
      simpa [chartExponent,add_comm] using sum
    · simp [chartExponent,Finsupp.single_eq_of_ne ij,Finsupp.erase_ne ij]
  rw [shear_initial_coeff j a h ord d deg,← coeff_chartExponent (other j) j (Finset.notMem_erase _ _) d,
    ← point_pullback,pull,ex,X_pow_eq,coeff_add_monomial_mul,one_mul]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- Every nonzero tangent monomial gives an upper bound for the new
prepared order, even after any formal pth-power translation. -/
theorem nondivisible_point_tangent_bound {m n r : ℕ} (split : m=n+r) (off : ¬ p ∣ r)
    (j : σ) (a : σ → k) (h g t : MvPowerSeries σ k) (ord : h.order=m)
    (pull : subst (pointVariable j a) h = X j^n*(g+t^p))
    (d : σ →₀ ℕ) (deg : d.degree=m) (term : MvPolynomial.coeff d (shearPoly j a (initialPolynomial h)) ≠ 0) :
    (prepared p g).order ≤ ((r+(m-d j) : ℕ) : ℕ∞) := by
  have nz : coeff d (subst (shearVariable j a) h) ≠ 0 := (shear_initial_coeff j a h ord d deg) ▸ term
  rw [point_pullback] at pull
  obtain ⟨e,he,eq⟩ := exponent_has_strict_transform (other j) j (Finset.notMem_erase _ _) n _ _ pull d nz
  have sum : (∑ i ∈ other j, d i) + d j = d.degree := by
    rw [Finsupp.degree_eq_sum]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have ej : e j = r := by
    have val := DFunLike.congr_fun eq j
    simp [chartExponent] at val
    omega
  have ed : e.degree = r+(m-d j) := by
    have val := congrArg Finsupp.degree eq
    simp only [chartExponent,map_add,Finsupp.degree_single] at val
    omega
  have outside : e ∉ Set.range (fun v : σ →₀ ℕ => p • v) := by
    rintro ⟨v,rfl⟩
    apply off
    rw [← ej,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  have survives : coeff e (prepared p g) ≠ 0 := by
    rw [coeff_prepared_off_multiples p g e outside]
    simpa only [map_add,coeff_pow_off_multiples p t e outside,add_zero] using he
  exact ed ▸ order_le survives

/-- Away from the projective tangent hypersurface the weighted chart
immediately drops the order of the cover below p. -/
theorem weighted_point_off_tangent {m q r : ℕ} (split : m=q*p+r) (pos : 0 < r) (rem : r < p)
    (j : σ) (a : σ → k) (h : MvPowerSeries σ k) (ord : h.order=m)
    (off : MvPolynomial.eval (direction j a) (initialPolynomial h) ≠ 0) :
    ∃ g : MvPowerSeries σ k, subst (pointVariable j a) h = X j^(q*p)*g ∧
      (prepared p g).order ≤ r ∧ ∀ b : MvPowerSeries σ k,
        let Q := LocalPolynomialOrder.center (maximalIdeal (MvPowerSeries σ k)) b
        algebraMap _ (Localization.AtPrime Q) (ArtinSchreier.coverPolynomial p 0 g) ∉ maximalIdeal (Localization.AtPrime Q)^p := by
  have bound : ((q*p : ℕ) : ℕ∞) ≤ h.order := by rw [ord]; exact_mod_cast (show q*p ≤ m by omega)
  obtain ⟨g,div⟩ := exists_point_transform j a h (q*p) bound
  have hom := homogeneous_shear j a _ (initialPolynomial_homogeneous h ord)
  have nz := homogeneous_axis_coeff_ne_zero _ hom j ((shear_eval_axis _ j a).symm ▸ off)
  have eq : subst (pointVariable j a) h = X j^(q*p)*(g+0^p) := by simpa [(Fact.out : p.Prime).ne_zero] using div
  have low := nondivisible_point_tangent_bound p split (Nat.not_dvd_of_pos_of_lt pos rem) j a h g 0 ord eq
    (Finsupp.single j m) (Finsupp.degree_single ..) nz
  simp only [Finsupp.single_eq_same,Nat.sub_self,add_zero] at low
  exact ⟨g,div,low,cover_ambient_order_drop p g (low.trans_lt (by exact_mod_cast rem))⟩

omit [PerfectField k] in
private theorem smooth_projective_term {m : ℕ} (j : σ) (a : σ → k) (h : MvPowerSeries σ k)
    (ord : h.order=m) (i : σ) (ij : i ≠ j)
    (smooth : MvPolynomial.eval (direction j a) (MvPolynomial.pderiv i (initialPolynomial h)) ≠ 0) :
    MvPolynomial.coeff (Finsupp.single j (m-1)+Finsupp.single i 1) (shearPoly j a (initialPolynomial h)) ≠ 0 := by
  let H := initialPolynomial h
  let G := shearPoly j a H
  have hom := homogeneous_shear j a H (initialPolynomial_homogeneous h ord)
  have active : MvPolynomial.eval (Pi.single j 1) (MvPolynomial.pderiv i G) ≠ 0 := by
    rw [show G = _ from rfl,transverse_derivative_shear H i j ij a,shear_eval_axis]
    exact smooth
  have nz := homogeneous_axis_coeff_ne_zero _ hom.pderiv j active
  rw [MvPolynomial.coeff_pderiv] at nz
  exact left_ne_zero_of_mul nz

/-- A transverse derivative of the projective tangent form bounds the
new coefficient order by r+1. Thus only singular tangent directions
can have larger order after this weighted point chart. -/
theorem weighted_point_smooth_tangent {m q r : ℕ} (split : m=q*p+r) (pos : 0 < r) (rem : r < p)
    (j : σ) (a : σ → k) (h : MvPowerSeries σ k) (ord : h.order=m)
    (i : σ) (ij : i ≠ j)
    (smooth : MvPolynomial.eval (direction j a) (MvPolynomial.pderiv i (initialPolynomial h)) ≠ 0) :
    ∃ g : MvPowerSeries σ k, subst (pointVariable j a) h = X j^(q*p)*g ∧
      (prepared p g).order ≤ ((r+1 : ℕ) : ℕ∞) := by
  let d := Finsupp.single j (m-1) + Finsupp.single i 1
  have dm : d.degree=m := by simp only [d,map_add,Finsupp.degree_single]; omega
  have dj : d j=m-1 := by simp [d,Finsupp.single_eq_of_ne ij.symm]
  have term := smooth_projective_term j a h ord i ij smooth
  have bound : ((q*p : ℕ) : ℕ∞) ≤ h.order := by rw [ord]; exact_mod_cast (show q*p ≤ m by omega)
  obtain ⟨g,div⟩ := exists_point_transform j a h (q*p) bound
  have eq : subst (pointVariable j a) h = X j^(q*p)*(g+0^p) := by simpa [(Fact.out : p.Prime).ne_zero] using div
  have low := nondivisible_point_tangent_bound p split (Nat.not_dvd_of_pos_of_lt pos rem) j a h g 0 ord eq d dm term
  refine ⟨g,div,?_⟩
  rwa [dj,show m-(m-1)=1 by omega] at low

/-- At a smooth point of the projective tangent hypersurface the
divided cover either already has order below p, or a change of base
parameters identifies its coefficient with the monomial X_j^r X_i.
The latter has a finite multiplicity-lowering blowup tree. -/
theorem weighted_smooth_point_monomial {m q r n : ℕ} (split : m=q*p+r) (pos : 0 < r) (rem : r < p)
    (j : Fin n) (a : Fin n → k) (h : MvPowerSeries (Fin n) k) (ord : h.order=m)
    (i : Fin n) (ij : i ≠ j)
    (smooth : MvPolynomial.eval (direction j a) (MvPolynomial.pderiv i (initialPolynomial h)) ≠ 0) :
    ∃ g : MvPowerSeries (Fin n) k, subst (pointVariable j a) h = X j^(q*p)*g ∧
      ((prepared p g).order < p ∨
        ∃ e : MvPowerSeries (Fin n) k ≃+* MvPowerSeries (Fin n) k,
          (∀ c, e (C c) = C c) ∧ e (X j^r*X i) = g ∧
          MonomialCover.Reduction p (1 : k) (Finsupp.single j r + Finsupp.single i 1)) := by
  obtain ⟨v,div⟩ := exists_point_transform j a h m ord.ge
  let g := X j^r*v
  have eq : subst (pointVariable j a) h = X j^(q*p)*g := by rw [div,split,pow_add,mul_assoc]
  refine ⟨g,eq,?_⟩
  by_cases zero : constantCoeff v = 0
  · right
    let d := Finsupp.single j (m-1) + Finsupp.single i 1
    have dm : d.degree=m := by simp only [d,map_add,Finsupp.degree_single]; omega
    have erase : d.erase j = Finsupp.single i 1 := by
      ext l
      by_cases lj : l=j
      · subst l; simp [Finsupp.single_eq_of_ne ij.symm]
      · simp [d,Finsupp.erase_ne lj,Finsupp.single_eq_of_ne lj]
    have linear := point_tangent_initial_slice j a h v ord div d dm
    rw [erase] at linear
    have non := (linear.symm ▸ smooth_projective_term j a h ord i ij smooth : coeff (Finsupp.single i 1) v ≠ 0)
    obtain ⟨e,ce,ev,keep⟩ := replace_parameter i v zero non
    refine ⟨e,ce,?_,MonomialCover.finite_improvement p _ one_ne_zero ?_⟩
    · rw [map_mul,map_pow,keep j ij.symm,ev]
    · intro all
      apply (Fact.out : p.Prime).not_dvd_one
      simpa [Finsupp.single_eq_of_ne ij] using all i
  · left
    have raw : coeff (Finsupp.single j r) g = constantCoeff v := by
      change coeff _ (X j^r*v) = _
      rw [X_pow_eq,coeff_monomial_mul,if_pos le_rfl,tsub_self,one_mul,coeff_zero_eq_constantCoeff_apply]
    have outside : Finsupp.single j r ∉ Set.range (fun w : Fin n →₀ ℕ => p • w) := by
      rintro ⟨w,hw⟩
      have vj := DFunLike.congr_fun hw j
      simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.single_eq_same] at vj
      exact Nat.not_dvd_of_pos_of_lt pos rem ⟨w j,vj.symm⟩
    have nz : coeff (Finsupp.single j r) (prepared p g) ≠ 0 :=
      (coeff_prepared_off_multiples p g _ outside).trans raw ▸ zero
    exact (order_le nz).trans_lt (by rw [Finsupp.degree_single]; exact_mod_cast rem)

/-- Only tangent directions of multiplicity greater than p-r can still
require a new order analysis. At or below that threshold the first
weighted chart drops below p or the order-p point-or-curve theorem
applies to its germ. -/
theorem weighted_point_low_tangent_multiplicity {m q r : ℕ} (split : m=q*p+r) (pos : 0 < r) (rem : r < p)
    (j : Fin 3) (a : Fin 3 → k) (h : TernarySeries k) (ord : h.order=m)
    (d : Fin 3 →₀ ℕ) (term : d ∈ (shearPoly j a (initialPolynomial h)).support) (small : m-d j ≤ p-r) :
    ∃ g : TernarySeries k, subst (pointVariable j a) h = X j^(q*p)*g ∧
      ((prepared p g).order < p ∨ (∃ l, FinitePointImprovement.{u,v} p l g) ∨ FormalCurveImprovement.{u,v} p g) := by
  have deg : d.degree=m := ((homogeneous_shear j a _ (initialPolynomial_homogeneous h ord)).degree_eq_sum_deg_support term).symm
  have bound : ((q*p : ℕ) : ℕ∞) ≤ h.order := by rw [ord]; exact_mod_cast (show q*p ≤ m by omega)
  obtain ⟨g,div⟩ := exists_point_transform j a h (q*p) bound
  have eq : subst (pointVariable j a) h = X j^(q*p)*(g+0^p) := by simpa [(Fact.out : p.Prime).ne_zero] using div
  have low := nondivisible_point_tangent_bound p split (Nat.not_dvd_of_pos_of_lt pos rem) j a h g 0 ord eq d deg
    (MvPolynomial.mem_support_iff.mp term)
  have le : (prepared p g).order ≤ p := low.trans (by exact_mod_cast (show r+(m-d j) ≤ p by omega))
  refine ⟨g,div,?_⟩
  obtain lt | same := le.lt_or_eq
  · exact Or.inl lt
  · exact Or.inr (order_p_point_or_curve.{u,v} p g same)

/-- Persistence at the old order bounds the exceptional-variable degree
of the whole sheared tangent polynomial by the remainder. -/
theorem nondivisible_persistent_degree {m n r : ℕ} (split : m=n+r) (off : ¬ p ∣ r)
    (j : σ) (a : σ → k) (h g t : MvPowerSeries σ k) (ord : h.order=m)
    (pull : subst (pointVariable j a) h = X j^n*(g+t^p)) (persist : (m : ℕ∞) ≤ (prepared p g).order) :
    (shearPoly j a (initialPolynomial h)).degreeOf j ≤ r := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro d hd
  have deg : d.degree=m := ((homogeneous_shear j a _ (initialPolynomial_homogeneous h ord)).degree_eq_sum_deg_support hd).symm
  have low := nondivisible_point_tangent_bound p split off j a h g t ord pull d deg (MvPolynomial.mem_support_iff.mp hd)
  have bound : m ≤ r+(m-d j) := by exact_mod_cast persist.trans low
  have dj := Finsupp.le_degree j d
  omega

end Resolution.Inseparable
