import research.Resolution.RationalCoordinateCenter
import research.Resolution.AdaptedOrderPointBlowup

/-! The locus of unchanged positive multiplicity over a codimension-two
coordinate center. A persistent direction determines the entire tangent
form, in arbitrary characteristic. -/

noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable
variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem single_of_degree {d : σ →₀ ℕ} {m : ℕ} (i : σ)
    (degree : d.degree = m) (at_i : d i = m) : d = Finsupp.single i m := by
  let s := Finsupp.single i m
  have le : s ≤ d := Finsupp.single_le_iff.mpr at_i.ge
  have eq := tsub_add_cancel_of_le le
  have deg := congrArg Finsupp.degree eq
  rw [map_add,degree,show s.degree = m from Finsupp.degree_single i m] at deg
  have zero : d-s = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
  simpa only [zero,zero_add] using eq.symm

/-- If the tangent coefficients in the sheared coordinates are concentrated
at a single pure power, undoing the shear recovers the tangent form. -/
theorem tangent_of_pure_sheared_terms (i j : σ) (ij : i ≠ j) (a : σ → k)
    (m : ℕ) (f : MvPowerSeries σ k) (ord : f.order = m)
    (only : ∀ v : σ →₀ ℕ, coeff v (subst (shearVariable j (centerDirection {i} a)) f) ≠ 0 →
      v.degree = m → v = Finsupp.single i m) :
    ∃ c : k, c ≠ 0 ∧ initialPolynomial f = MvPolynomial.C c *
      (MvPolynomial.X i + MvPolynomial.C (-a i)*MvPolynomial.X j)^m := by
  let b := centerDirection {i} a
  let F := subst (shearVariable j b) f
  have fo : F.order = m := (order_shear j b f).trans ord
  let c := coeff (Finsupp.single i m) F
  obtain ⟨⟨d,hd,deg⟩,lower⟩ := order_eq_nat.mp fo
  have cn : c ≠ 0 := by
    change coeff (Finsupp.single i m) F ≠ 0
    rwa [← only d hd deg]
  have high : ((m+1 : ℕ) : ℕ∞) ≤ (F-C c*X i^m).order := by
    apply nat_le_order
    intro v low
    rw [map_sub,coeff_C_mul,coeff_X_pow]
    by_cases eq : v = Finsupp.single i m
    · simp [eq,c]
    · rw [if_neg eq,mul_zero,sub_zero]
      by_contra nz
      have degree : v.degree = m := by
        by_contra ne
        exact nz (lower v (by omega))
      exact eq (only v nz degree)
  let P : MvPolynomial σ k := MvPolynomial.C c *
    (MvPolynomial.X i+MvPolynomial.C (-a i)*MvPolynomial.X j)^m
  have hs := shear_hasSubst j (-b)
  have back : subst (shearVariable j (-b)) (F-C c*X i^m) = f-(P : MvPowerSeries σ k) := by
    rw [subst_sub hs,show subst (shearVariable j (-b)) F = f from shear_inverse j b f,
      subst_mul hs,subst_C,subst_pow hs,subst_X hs]
    simp only [P,MvPolynomial.coe_mul,MvPolynomial.coe_add,MvPolynomial.coe_pow,MvPolynomial.coe_C,MvPolynomial.coe_X,
      shearVariable,if_neg ij,Pi.neg_apply,b,centerDirection,Finset.mem_singleton_self,if_true]
  have tail : ((m+1 : ℕ) : ℕ∞) ≤ (f-(P : MvPowerSeries σ k)).order := by rw [← back,order_shear]; exact high
  have hom : P.IsHomogeneous m := by
    have lin := (MvPolynomial.isHomogeneous_X k i).add (MvPolynomial.isHomogeneous_C_mul_X (-a i) j)
    simpa only [P,one_mul] using (lin.pow m).C_mul c
  refine ⟨c,cn,?_⟩
  change initialPolynomial f = P
  ext v
  rw [coeff_initialPolynomial,ord,ENat.toNat_natCast]
  by_cases degree : v.degree = m
  · rw [if_pos degree]
    have low : (v.degree : ℕ∞) < (f-(P : MvPowerSeries σ k)).order :=
      lt_of_lt_of_le (by exact_mod_cast (show v.degree < m+1 by omega)) tail
    simpa only [map_sub,MvPolynomial.coeff_coe,sub_eq_zero] using coeff_of_lt_order low
  · rw [if_neg degree]
    exact Eq.symm (not_ne_iff.mp fun nz => degree (hom.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr nz)).symm)

/-- On a codimension-two chart, positive multiplicity can persist only
when the whole tangent form is a scalar times a power of the linear
equation of that direction in the normal plane. -/
theorem curve_tangent_of_persistence (i j : σ) (ij : i ≠ j) (a : σ → k)
    (m : ℕ) (f g : MvPowerSeries σ k) (ord : f.order = m)
    (pull : subst (centerVariable {i} j a) f = X j^m*g) (same : g.order = m) :
    ∃ c : k, c ≠ 0 ∧ initialPolynomial f = MvPolynomial.C c *
      (MvPolynomial.X i + MvPolynomial.C (-a i)*MvPolynomial.X j)^m := by
  let b := centerDirection {i} a
  let F := subst (shearVariable j b) f
  have hj : j ∉ ({i} : Finset σ) := by simpa using ij.symm
  rw [center_pullback {i} j hj] at pull
  have fo : F.order = m := (order_shear j b f).trans ord
  have persist := (center_transform_order {i} j hj m F g fo pull).2 same
  have unique (v : σ →₀ ℕ) (nz : coeff v F ≠ 0) (degree : v.degree = m) : v = Finsupp.single i m :=
    single_of_degree i degree (by simpa using (persist v nz degree).1)
  exact tangent_of_pure_sheared_terms i j ij a m f ord unique

/-- Two rational points in the same affine exceptional chart retaining
positive multiplicity must have the same normal direction. -/
theorem curve_persistent_direction_unique (i j : σ) (ij : i ≠ j) (a b : σ → k)
    {m : ℕ} (positive : 0 < m) (f g h : MvPowerSeries σ k) (ord : f.order = m)
    (pa : subst (centerVariable {i} j a) f = X j^m*g) (same_a : g.order = m)
    (pb : subst (centerVariable {i} j b) f = X j^m*h) (same_b : h.order = m) : a i = b i := by
  obtain ⟨c,cn,A⟩ := curve_tangent_of_persistence i j ij a m f g ord pa same_a
  obtain ⟨e,_,B⟩ := curve_tangent_of_persistence i j ij b m f h ord pb same_b
  let x (s : σ) : k := if s = j then 1 else b i
  have ev := congrArg (MvPolynomial.eval x) (A.symm.trans B)
  simp [x,ij,zero_pow positive.ne'] at ev
  exact (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using ((ev.resolve_left cn).1))).symm

/-- Persistent directions in the two charts of the exceptional projective
line agree on the overlap. In particular they cannot be the two origins. -/
theorem curve_persistent_direction_overlap (i j : σ) (ij : i ≠ j) (a b : σ → k)
    {m : ℕ} (positive : 0 < m) (f g h : MvPowerSeries σ k) (ord : f.order = m)
    (pa : subst (centerVariable {i} j a) f = X j^m*g) (same_a : g.order = m)
    (pb : subst (centerVariable {j} i b) f = X i^m*h) (same_b : h.order = m) : b j * a i = 1 := by
  obtain ⟨c,_,A⟩ := curve_tangent_of_persistence i j ij a m f g ord pa same_a
  obtain ⟨e,en,B⟩ := curve_tangent_of_persistence j i ij.symm b m f h ord pb same_b
  let x (s : σ) : k := if s = j then 1 else a i
  have ev := congrArg (MvPolynomial.eval x) (B.symm.trans A)
  simp [x,ij,zero_pow positive.ne',en,positive.ne'] at ev
  linear_combination -ev

end Resolution.PointTransform
