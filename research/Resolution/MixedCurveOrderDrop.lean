import research.Resolution.OrderPCurveImprovement
import research.Resolution.RationalMixedCurveCenter

/-! On a mixed p-cover whose divided linear coefficient vanishes on the
exceptional divisor, the degree-p binary tangent form detects a strict
drop in hypersurface order at every direction of the curve blowup. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable Resolution.PointTransform IsLocalRing
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- The non-pure degree-p term gives a coefficient strictly between
degrees zero and p on the transverse coordinate axis of the chart. -/
theorem curve_axis_coefficient (i j : σ) (ij : i ≠ j) (a : σ → k)
    (F g : MvPowerSeries σ k) (ord : (prepared p F).order=p)
    (pull : subst (centerVariable {i} j a) F=X j^p*g) :
    ∃ e : σ →₀ ℕ, e j=0 ∧ e.degree=e i ∧ 0 < e.degree ∧ e.degree < p ∧ coeff e g ≠ 0 := by
  let f := subst (shearVariable j (centerDirection {i} a)) F
  have hj : j ∉ ({i}:Finset σ) := by simpa using ij.symm
  rw [center_pullback {i} j hj] at pull
  change subst (chartVariable {i} j) f=X j^p*g at pull
  have order : (prepared p f).order=p := (prepared_order_shear p j _ F).trans ord
  obtain ⟨⟨d,hd,deg⟩,_⟩ := order_eq_nat.mp order
  have off : d ∉ Set.range (fun u : σ →₀ ℕ => p • u) := by
    rintro ⟨u,rfl⟩
    exact hd (coeff_prepared_multiple p f u)
  rw [coeff_prepared_off_multiples p f d off] at hd
  obtain ⟨e,he,eq⟩ := exponent_has_strict_transform {i} j hj p f g pull d hd
  have ej : d j+d i=p+e j := by simpa [chartExponent] using DFunLike.congr_fun eq j
  have degree : d.degree+d i=p+e.degree := by simpa only [chartExponent,map_add,Finsupp.degree_single,Finset.sum_singleton] using congrArg Finsupp.degree eq
  have sum : d j+d i ≤ d.degree := by
    rw [Finsupp.degree_eq_sum]
    simpa [ij,ij.symm] using (Finset.sum_le_sum_of_subset (f := fun x => d x)
      (Finset.subset_univ ({j,i}:Finset σ)))
  have strict (l : σ) : d l < p := by
    apply lt_of_le_of_ne ((Finsupp.le_degree l d).trans_eq deg)
    intro high
    apply off
    refine ⟨Finsupp.single l 1,(single_of_degree l deg high).trans ?_ |>.symm⟩
    simp
  have pos : 0 < e.degree := by have := strict j; omega
  have less : e.degree < p := by have := strict i; omega
  have zero : e j=0 := by omega
  have ei : d i=e i := by
    simpa [chartExponent,Finsupp.single_eq_of_ne ij] using DFunLike.congr_fun eq i
  exact ⟨e,zero,by omega,pos,less,he⟩

private theorem curve_coefficient_of_vanishing (i j : σ) (ij : i ≠ j) (a : σ → k)
    (F g m : MvPowerSeries σ k) (ord : (prepared p F).order=p)
    (pull : subst (centerVariable {i} j a) F=X j^p*g)
    (vanishes : ∀ (e : σ →₀ ℕ), e j=0 → e.degree=e i → ∀ v, coeff e (m*v)=0) :
    ∃ e : σ →₀ ℕ, e j=0 ∧ e.degree < p ∧ coeff e g ≠ 0 ∧
      ∀ v : MvPowerSeries σ k, coeff e (v^p-m*v+g)=coeff e g := by
  obtain ⟨e,zero,axis,pos,less,he⟩ := curve_axis_coefficient p i j ij a F g ord pull
  have indiv : e ∉ Set.range (fun v : σ →₀ ℕ => p • v) := by
    rintro ⟨v,rfl⟩
    simp only [map_nsmul,nsmul_eq_mul] at pos less
    exact (Nat.not_dvd_of_pos_of_lt pos less) (dvd_mul_right _ _)
  refine ⟨e,zero,less,he,fun v => ?_⟩
  rw [map_add,map_sub,coeff_pow_off_multiples p v e indiv,vanishes e zero axis v,sub_zero,zero_add]

/-- A non-pth-power degree-p tangent term on the curve chart gives a
nonzero coefficient below degree p that survives every ordinate translation. -/
theorem curve_surviving_coefficient (i j : σ) (ij : i ≠ j) (a : σ → k)
    (F g m : MvPowerSeries σ k) (ord : (prepared p F).order=p)
    (pull : subst (centerVariable {i} j a) F=X j^p*g) (linear : X j ∣ m) :
    ∃ e : σ →₀ ℕ, e j=0 ∧ e.degree < p ∧ coeff e g ≠ 0 ∧
      ∀ v : MvPowerSeries σ k, coeff e (v^p-m*v+g)=coeff e g :=
  curve_coefficient_of_vanishing p i j ij a F g m ord pull fun e hj _ v =>
    X_dvd_iff.mp (linear.trans (dvd_mul_right m v)) e hj

omit [CharP k p] [PerfectField k] in
/-- After division by the exceptional parameter to degree p-1, a linear
coefficient of ordinary order at least p vanishes on the transverse
axis. This also holds for every multiple of the divided coefficient. -/
theorem divided_linear_axis_vanish (i j : σ) (ij : i ≠ j) (a : σ → k)
    (M m : MvPowerSeries σ k) (high : p ≤ M.order)
    (pull : subst (centerVariable {i} j a) M=X j^(p-1)*m)
    (e : σ →₀ ℕ) (axis : e.degree=e i) (v : MvPowerSeries σ k) : coeff e (m*v)=0 := by
  classical
  by_contra nz
  rw [coeff_mul] at nz
  obtain ⟨⟨b,c⟩,mem,active⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have sum : b+c=e := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
  have bdeg : b.degree=b i := by
    have dd := congrArg Finsupp.degree sum
    have ii := DFunLike.congr_fun sum i
    simp only [map_add,Finsupp.add_apply] at dd ii
    have := Finsupp.le_degree i b
    have := Finsupp.le_degree i c
    omega
  have hj : j ∉ ({i}:Finset σ) := by simpa using ij.symm
  rw [center_pullback {i} j hj] at pull
  obtain ⟨d,hd,eq⟩ := (strict_support {i} j hj (p-1) _ m pull b).mp (left_ne_zero_of_mul active)
  have di : d i=b i := by
    simpa [chartExponent,Finsupp.single_eq_of_ne ij] using DFunLike.congr_fun eq i
  have degree : d.degree+d i=(p-1)+b.degree := by
    simpa only [chartExponent,map_add,Finsupp.degree_single,Finset.sum_singleton] using congrArg Finsupp.degree eq
  have bound : p ≤ d.degree := by
    have le := order_le hd
    rw [order_shear] at le
    exact_mod_cast high.trans le
  have := (Fact.out : p.Prime).pos
  omega

/-- The order on the mixed hypersurface is strictly smaller than p
at every lift of every rational residue-coordinate on this curve chart. -/
theorem mixed_curve_ambient_order_drop (i j : σ) (ij : i ≠ j) (a : σ → k)
    (F g m : MvPowerSeries σ k) (ord : (prepared p F).order=p)
    (pull : subst (centerVariable {i} j a) F=X j^p*g) (linear : X j ∣ m)
    (v : MvPowerSeries σ k) :
    let A := MvPowerSeries σ k
    let Q := LocalPolynomialOrder.center (maximalIdeal A) v
    algebraMap (Polynomial A) (Localization.AtPrime Q) (coverPolynomial p m g) ∉
      maximalIdeal (Localization.AtPrime Q)^p := by
  intro A Q high
  let : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  have large := ((LocalPolynomialOrder.cover_order_iff p m g v p).mp high).2.2
  obtain ⟨e,_,less,nz,all⟩ := curve_surviving_coefficient p i j ij a F g m ord pull linear
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at large
  have bound := large.trans (order_le (show coeff e (v^p-m*v+g)≠0 by rw [all]; exact nz))
  exact less.not_ge (by exact_mod_cast bound)


/-- The order drops for all translated ordinates as soon as the original
linear term has ordinary order at least p. Its order along the full curve
need only permit the displayed division to exponent p-1. -/
theorem curve_ambient_order_drop_of_linear_order (i j : σ) (ij : i ≠ j) (a : σ → k)
    (F g M m : MvPowerSeries σ k) (ord : (prepared p F).order=p) (highM : p ≤ M.order)
    (pull : subst (centerVariable {i} j a) F=X j^p*g)
    (linear : subst (centerVariable {i} j a) M=X j^(p-1)*m) (v : MvPowerSeries σ k) :
    let A := MvPowerSeries σ k
    let Q := LocalPolynomialOrder.center (maximalIdeal A) v
    algebraMap (Polynomial A) (Localization.AtPrime Q) (coverPolynomial p m g) ∉
      maximalIdeal (Localization.AtPrime Q)^p := by
  intro A Q high
  let : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  have large := ((LocalPolynomialOrder.cover_order_iff p m g v p).mp high).2.2
  obtain ⟨e,_,less,nz,all⟩ := curve_coefficient_of_vanishing p i j ij a F g m ord pull
    fun e _ axis v => divided_linear_axis_vanish p i j ij a M m highM linear e axis v
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at large
  have bound := large.trans (order_le (show coeff e (v^p-m*v+g)≠0 by rw [all]; exact nz))
  exact less.not_ge (by exact_mod_cast bound)

end Resolution.ArtinSchreier
