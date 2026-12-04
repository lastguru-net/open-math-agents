import research.Resolution.CurveCenterPersistence
import research.Resolution.AdaptedOrderCoordinateCenter

/-! The first equimultiple curve blowup of a purely inseparable formal
cover. After cleaning at any rational direction over a perfect field,
persistence forces the residual tangent cone to be a multiple line of
order prime to the characteristic. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] [Fintype σ] in
theorem stripBoundary_empty (f : MvPowerSeries σ k) : stripBoundary ∅ f = f := by
  ext d
  change coeff (boundaryExponent ∅ f + d) f = coeff d f
  simp [boundaryExponent]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- At finite prepared order a mixed tangent monomial survives and has a
nonzero ordinary partial derivative. -/
theorem prepared_tangent_active (f : MvPowerSeries σ k) {m : ℕ} (ord : (prepared p f).order = m) :
    ∃ i, MvPolynomial.pderiv i (initialPolynomial (prepared p f)) ≠ 0 := by
  classical
  obtain ⟨⟨d,hd,deg⟩,_⟩ := order_eq_nat.mp ord
  have outside : ¬ ∀ i, p ∣ d i := by
    intro all
    obtain ⟨e,rfl⟩ := (multiple_iff p d).mpr all
    exact hd (coeff_prepared_multiple p f e)
  obtain ⟨i,ni⟩ := not_forall.mp outside
  have empty := stripBoundary_empty (prepared p f)
  have so : (stripBoundary ∅ (prepared p f)).order = m := by rwa [empty]
  have free : i ∉ (∅ : Finset σ) := Finset.notMem_empty i
  have act := (residual_tangent_derivative ∅ (prepared p f) m so i free).mpr
    ⟨d,deg,by rwa [empty],(CharP.cast_eq_zero_iff k p _).not.mpr ni⟩
  exact ⟨i,act⟩

/-- Before the first exceptional component, a nonzero prepared coefficient
has a nonzero ordinary derivative on its tangent form. -/
theorem formalOmega_empty (f : MvPowerSeries σ k) {m : ℕ} (ord : (prepared p f).order = m) :
    formalOmega p ∅ f = (m : ℕ∞)-1 := by
  classical
  obtain ⟨i,act⟩ := prepared_tangent_active p f ord
  have free : i ∉ (∅ : Finset σ) := Finset.notMem_empty i
  have so : (stripBoundary ∅ (prepared p f)).order = m := by rwa [stripBoundary_empty]
  change (if ∃ i ∉ (∅ : Finset σ), MvPolynomial.pderiv i (initialPolynomial (prepared p f)) ≠ 0 then
    (stripBoundary ∅ (prepared p f)).order-1 else _) = _
  rw [if_pos ⟨i,free,act⟩,so]

/-- Clean the strict transform after an arbitrary translation. The two
orders cannot increase. If residual order persists, the old tangent
form is a single linear factor to an exponent prime to p. -/
theorem prepared_curve_center (i j : σ) (ij : i ≠ j) (a : σ → k) (m : ℕ)
    (f g t : MvPowerSeries σ k) (ord : (prepared p f).order = m)
    (along : prepared p f ∈ Ideal.span (X '' (insert j ({i} : Set σ)))^m)
    (pull : subst (centerVariable {i} j a) (prepared p f) = X j^p*(g+t^p)) :
    formalResidualOrder p {j} g ≤ m ∧ formalOmega p {j} g ≤ formalOmega p ∅ f ∧
      (formalResidualOrder p {j} g = m → ¬p ∣ m ∧ ∃ c : k, c ≠ 0 ∧
        initialPolynomial (prepared p f) = MvPolynomial.C c *
          (MvPolynomial.X i+MvPolynomial.C (-a i)*MvPolynomial.X j)^m) := by
  let h := prepared p f
  let b := centerDirection {i} a
  let F := subst (shearVariable j b) h
  let H := prepared p F
  have hj : j ∉ ({i} : Finset σ) := by simpa using ij.symm
  have fixed : prepared p h = h := prepared_translate p f (rootPart p f)
  have ho : H.order = m := (prepared_order_shear p j b h).trans (by rw [fixed]; exact ord)
  have sheared := center_shear_mem ({i} : Finset σ) j b m h (by simpa using along)
  have all := (centerOrder_iff_ideal_power {i} j hj m F).mpr sheared
  have clean : CenterOrderAtLeast (insert j {i}) m H := by
    intro d hd
    apply all d
    have sub := support_prepared_subset_translate p F 0 hd
    change coeff d (F - (0 : MvPowerSeries σ k)^p) ≠ 0 at sub
    simpa only [zero_pow (Fact.out : p.Prime).ne_zero,sub_zero] using sub
  have high := (centerOrder_iff_ideal_power {i} j hj m H).mp clean
  rw [center_pullback {i} j hj] at pull
  have chart : subst (chartVariable {i} j) F = X j^p*(g+t^p) := pull
  have input : formalResidualOrder p ∅ F = m := by
    change (stripBoundary ∅ H).order = m
    rwa [stripBoundary_empty]
  have centre : stripBoundary ∅ H ∈ Ideal.span (X '' insert j ({i} : Set σ)) ^ m := by
    simpa [stripBoundary_empty] using high
  obtain ⟨bound,omegaLe,_⟩ := formalOmega_coordinateCenter p ∅ {i} j hj m F g t input (by simpa using centre) chart
  have source : formalOmega p ∅ F = formalOmega p ∅ f := (formalOmega_empty p F ho).trans (formalOmega_empty p f ord).symm
  refine ⟨bound,omegaLe.trans_eq source,?_⟩
  intro same
  have cleanup : prepared p (g+t^p) = prepared p g := by
    simpa only [add_sub_cancel_right] using (prepared_translate p (g+t^p) t).symm
  have tr := prepared_strict_transform p {i} j hj F (g+t^p) chart
  rw [cleanup] at tr
  obtain ⟨_,div⟩ := stripBoundary_coordinate_chart ∅ {i} j hj p m H (prepared p g)
    (by rwa [stripBoundary_empty]) (by rwa [stripBoundary_empty]) tr
  rw [stripBoundary_empty] at div
  have tangent := (center_transform_order {i} j hj m H _ ho div).2 same
  have pure (d : σ →₀ ℕ) (hd : coeff d H ≠ 0) (deg : d.degree = m) : d = Finsupp.single i m :=
    single_of_degree i deg (by simpa using (tangent d hd deg).1)
  obtain ⟨⟨v,hv,degree⟩,_⟩ := order_eq_nat.mp ho
  have prime : ¬p ∣ m := by
    intro dvd
    obtain ⟨e,eq⟩ := (multiple_iff p v).mpr fun u => by
      rw [pure v hv degree]
      by_cases ui : u = i
      · simpa [ui] using dvd
      · simp [Finsupp.single_eq_of_ne ui]
    exact hv (eq ▸ coeff_prepared_multiple p F e)
  refine ⟨prime,tangent_of_pure_sheared_terms i j ij a m h ord ?_⟩
  intro d hd deg
  apply pure d _ deg
  have off : d ∉ Set.range (fun e : σ →₀ ℕ => p • e) := by
    rintro ⟨e,rfl⟩
    apply prime
    rw [← deg,map_nsmul,nsmul_eq_mul]
    exact dvd_mul_right _ _
  rwa [show coeff d H = coeff d F from coeff_prepared_off_multiples p F d off]

end Resolution.Inseparable
