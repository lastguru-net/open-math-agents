import research.Resolution.CurveCenterPersistence

/-! A change of exceptional coordinate in two consecutive curve charts
of constant positive order must take place in the overlap. -/
noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- At a point retaining the original order, the transformed series has
a nonzero pure transverse coefficient of that same degree. -/
theorem curve_transform_transverse_coefficient (i j : σ) (ij : i ≠ j) (a : σ → k)
    (m : ℕ) (f g : MvPowerSeries σ k) (ord : f.order=m)
    (pull : subst (centerVariable {i} j a) f=X j^m*g) (same : g.order=m) :
    coeff (Finsupp.single i m) g≠0 := by
  let b := centerDirection {i} a
  let F := subst (shearVariable j b) f
  have hj : j∉({i}:Finset σ) := by simpa using ij.symm
  rw [center_pullback {i} j hj] at pull
  have fo : F.order=m := (order_shear j b f).trans ord
  obtain ⟨⟨d,nz,deg⟩,_⟩ := order_eq_nat.mp fo
  obtain ⟨total,_,eq⟩ := (center_transform_order {i} j hj m F g fo pull).2 same d nz deg
  have ex := single_of_degree i deg (by simpa using total)
  exact ex ▸ (eq ▸ nz)

/-- When the next chart uses the other exceptional coordinate, its
slope is nonzero if both transforms preserve a positive order. -/
theorem curve_switch_slope_ne_zero (i j : σ) (ij : i≠j) (a b : σ → k)
    (m : ℕ) (pos : 0<m) (f g h : MvPowerSeries σ k) (ord : f.order=m)
    (first : subst (centerVariable {i} j a) f=X j^m*g) (mid : g.order=m)
    (second : subst (centerVariable {j} i b) g=X i^m*h) (last : h.order=m) : b j≠0 := by
  have nz := curve_transform_transverse_coefficient i j ij a m f g ord first mid
  obtain ⟨c,_,tan⟩ := curve_tangent_of_persistence j i ij.symm b m g h mid second last
  intro zero
  simp only [zero,neg_zero,map_zero,zero_mul,add_zero] at tan
  have eq := congrArg (MvPolynomial.coeff (Finsupp.single i m)) tan
  rw [coeff_initialPolynomial,mid,ENat.toNat_natCast,Finsupp.degree_single,if_pos rfl,
    MvPolynomial.coeff_C_mul,MvPolynomial.X_pow_eq_monomial,MvPolynomial.coeff_monomial] at eq
  have diff : Finsupp.single j m≠Finsupp.single i m := by
    intro same
    have := DFunLike.congr_fun same i
    exact pos.ne (by simpa [Finsupp.single_eq_of_ne ij] using this)
  exact nz (by simpa [diff,Ne.symm diff] using eq)

end Resolution.PointTransform
