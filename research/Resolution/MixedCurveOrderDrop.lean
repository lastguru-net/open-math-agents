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

/-- A non-pth-power degree-p tangent term on the curve chart gives a
nonzero coefficient below degree p that survives every ordinate translation. -/
theorem curve_surviving_coefficient (i j : σ) (ij : i ≠ j) (a : σ → k)
    (F g m : MvPowerSeries σ k) (ord : (prepared p F).order=p)
    (pull : subst (centerVariable {i} j a) F=X j^p*g) (linear : X j ∣ m) :
    ∃ e : σ →₀ ℕ, e j=0 ∧ e.degree < p ∧ coeff e g ≠ 0 ∧
      ∀ v : MvPowerSeries σ k, coeff e (v^p-m*v+g)=coeff e g := by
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
  have degree : d.degree+d i=p+e.degree := by simpa [chartExponent] using congrArg Finsupp.degree eq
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
  have indiv : e ∉ Set.range (fun v : σ →₀ ℕ => p • v) := by
    rintro ⟨v,rfl⟩
    simp only [map_nsmul,nsmul_eq_mul] at pos less
    exact (Nat.not_dvd_of_pos_of_lt pos less) (dvd_mul_right _ _)
  refine ⟨e,zero,less,he,fun v => ?_⟩
  have vanish := X_dvd_iff.mp (linear.trans (dvd_mul_right m v)) e zero
  rw [map_add,map_sub,coeff_pow_off_multiples p v e indiv,vanish,sub_zero,zero_add]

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

end Resolution.ArtinSchreier
