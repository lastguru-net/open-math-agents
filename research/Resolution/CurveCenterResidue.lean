import research.Resolution.PreparedCurveCenter

/-! A persistent direction of the first equimultiple curve blowup is
rational over the original perfect residue field. Its affine coordinate
is obtained by evaluating one derivative of the original tangent form. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform
variable {σ k K : Type*} [Field k] [Field K] [DecidableEq σ]

/-- The slope forced by a pure tangent form whenever its order is
invertible in the field. Evaluation is at the ith coordinate vector. -/
def curveSlope (i j : σ) (m : ℕ) (P : MvPolynomial σ k) : k :=
  let x (s : σ) : k := if s = i then 1 else 0
  (-MvPolynomial.eval x (MvPolynomial.pderiv j P)) / ((m : k)*MvPolynomial.eval x P)

theorem curveSlope_map (φ : k →+* K) (i j : σ) (m : ℕ) (P : MvPolynomial σ k) :
    curveSlope i j m (MvPolynomial.map φ P) = φ (curveSlope i j m P) := by
  let x (s : σ) : k := if s = i then 1 else 0
  have eq : (φ ∘ x) = fun s => if s = i then 1 else 0 := by
    ext1 s
    by_cases si : s = i <;> simp [x,si]
  simp only [curveSlope,map_div₀,map_neg,map_mul,map_natCast,MvPolynomial.pderiv_map,
    MvPolynomial.map_eval,show (φ ∘ fun s => if s = i then 1 else 0) = _ from eq]

theorem curveSlope_pure (i j : σ) (ij : i ≠ j) (m : ℕ) (mn : (m : k) ≠ 0)
    (a c : k) (cn : c ≠ 0) :
    curveSlope i j m (MvPolynomial.C c * (MvPolynomial.X i+MvPolynomial.C (-a)*MvPolynomial.X j)^m) = a := by
  simp only [curveSlope,MvPolynomial.pderiv_C_mul,MvPolynomial.pderiv_pow,map_add,
    MvPolynomial.pderiv_X_of_ne ij,MvPolynomial.pderiv_X_self,mul_one,zero_add,
    map_mul,map_pow,map_natCast,MvPolynomial.eval_X,MvPolynomial.eval_C,if_neg ij.symm,
    mul_zero,add_zero]
  field_simp
  simp

variable [Fintype σ] (φ : k →+* K) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
  [CharP K p] [PerfectField K]

/-- After extending the residue field, the only possible persistent
slope is still the image of the same scalar in the original field. If
p divides the order, or the slope differs, residual order strictly drops. -/
theorem prepared_curve_center_extension (i j : σ) (ij : i ≠ j) (a : σ → K) (m : ℕ)
    (f : MvPowerSeries σ k) (g t : MvPowerSeries σ K) (ord : (prepared p f).order = m)
    (along : prepared p f ∈ Ideal.span (X '' (insert j ({i} : Set σ)))^m)
    (pull : subst (centerVariable {i} j a) (map φ (prepared p f)) = X j^p*(g+t^p)) :
    formalOmega p {j} g ≤ formalOmega p ∅ f ∧ formalResidualOrder p {j} g ≤ m ∧
      ((p ∣ m ∨ a i ≠ φ (curveSlope i j m (initialPolynomial (prepared p f)))) →
        formalResidualOrder p {j} g < m) := by
  have hj : j ∉ ({i} : Finset σ) := by simpa using ij.symm
  have test := (centerOrder_iff_ideal_power {i} j hj m (prepared p f)).mpr (by simpa using along)
  have extTest : CenterOrderAtLeast (insert j {i}) m (map φ (prepared p f)) := by
    intro d hd
    apply test d
    rwa [coeff_map,map_ne_zero] at hd
  have mem := (centerOrder_iff_ideal_power {i} j hj m _).mp extTest
  obtain ⟨small,omegaLe,persist⟩ := prepared_curve_center p i j ij a m (map φ f) g t
    (by rwa [prepared_map_field,order_map_field]) (by simpa [prepared_map_field] using mem)
    (by rwa [prepared_map_field])
  rw [formalOmega_map_field] at omegaLe
  refine ⟨omegaLe,small,fun bad => lt_of_le_of_ne small fun same => ?_⟩
  obtain ⟨prime,c,cn,tangent⟩ := persist same
  rcases bad with div | wrong
  · exact prime div
  · apply wrong
    rw [prepared_map_field,initialPolynomial_map_field] at tangent
    rw [← curveSlope_map φ,tangent,curveSlope_pure i j ij m ((CharP.cast_eq_zero_iff K p m).not.mpr prime) _ _ cn]

end Resolution.Inseparable
