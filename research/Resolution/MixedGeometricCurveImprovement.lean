import research.Resolution.MixedCurveOrderDrop
import research.Resolution.CurveChartResidues
import research.Resolution.AlgebraicMixedCurveBlowup

/-! Order improvement at every prime over the closed point on either
base-direction chart of a mixed cover with a higher-order linear term. -/
noncomputable section
namespace Resolution.ArtinSchreier
open AlgebraicGeometry MvPowerSeries Resolution.Inseparable Resolution.PointTransform IsLocalRing
universe u v
variable {k : Type u} [Field k]

private theorem curve_base_division {K : Type v} [Field K] (φ : k →+* K)
    (i l : Fin 3) (il : i ≠ l) (v : Fin 3 → K) (n : ℕ) (f : TernarySeries k)
    (mem : f ∈ Ideal.span {X l,X i}^n) :
    ∃ g : TernarySeries K, subst (centerVariable {i} l v) (map φ f)=X l^n*g := by
  have mapped := Ideal.mem_map_of_mem (map (σ := Fin 3) φ) mem
  rw [Ideal.map_pow,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_X,map_X] at mapped
  have hj : l ∉ ({i} : Finset (Fin 3)) := by simpa using il.symm
  rw [center_pullback {i} l hj]
  apply exists_chart_division
  · exact hj
  · apply center_shear_mem
    simpa only [Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton] using mapped

set_option maxHeartbeats 800000 in
/-- Suppose both coefficients belong to the p-th power of the ideal of a
smooth coordinate curve and the prepared constant term has order exactly p.
On either base-direction chart the divided equation has order below p at
every prime over the origin, including nonclosed primes. -/
theorem mixed_curve_chart_all_primes (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : TernarySeries k) (i l : Fin 3) (il : i ≠ l)
    (ord : (prepared p F).order=p)
    (lin : M ∈ Ideal.span {X l,X i}^p) (con : F ∈ Ideal.span {X l,X i}^p) :
    let R := Polynomial (TernarySeries k)
    let a : R := Polynomial.C (X l)
    let D := affineBlowUpAlgebra (adaptedCurveCenter k i l) a
    let h := algebraMap R D
    ∃ y : D, h (coverPolynomial p M F)=(h a)^p*y ∧
      ∀ (q : Ideal D) [q.IsPrime], (maximalIdeal (TernarySeries k)).map (h.comp Polynomial.C) ≤ q →
        h Polynomial.X ∈ q →
        algebraMap D (Localization.AtPrime q) y ∉ maximalIdeal (Localization.AtPrime q)^p := by
  intro R a D h
  let J := adaptedCurveCenter k i l
  let : CharP (TernarySeries k) p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have la : (1:TernarySeries k)^(p-1)*M ∈ Ideal.span {X l,X i}^(p-1) := by
    simpa only [one_pow,one_mul] using (Ideal.pow_le_pow_right (by omega : p-1≤p) lin)
  have ca : (1:TernarySeries k)^p*F-0^p+1^(p-1)*M*0 ∈ Ideal.span {X l,X i}^p := by
    simpa [(Fact.out : p.Prime).ne_zero] using con
  have high : coverPolynomial p M F ∈ J^p := by
    unfold J adaptedCurveCenter
    simpa only [map_one,one_pow,one_mul] using
      (mixed_curve_blowup _ p M F (X l) (X i) 1 0 la ca).1
  have mem : a ∈ J := by rw [show J = _ from adapted_center_span i l]; exact Ideal.subset_span (by simp [a])
  obtain ⟨y,hy,test⟩ := blowup_chart_divided_order.{u,u} J a _ mem p high
  refine ⟨y,hy,curve_chart_all_primes_of_directions p i l il y ?_⟩
  intro K _ _ _ φ v
  let β := curveSubstitution φ i l v
  obtain ⟨g,hg⟩ := curve_base_division φ i l il v p F con
  obtain ⟨m0,hm0⟩ := curve_base_division φ i l il v p M lin
  let x : TernarySeries K := X l
  let m := x*m0
  have pred : x^(p-1)*x=x^p := by rw [← pow_succ,Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero]
  have hm : subst (centerVariable {i} l v) (map φ M)=x^(p-1)*m := by
    rw [hm0]; change x^p*m0=x^(p-1)*(x*m0); rw [← mul_assoc,pred]
  have ea : β a=Polynomial.C x := curveSubstitution_exceptional φ i l il v
  have xn : x ≠ 0 := by
    intro z
    have c := congrArg (coeff (Finsupp.single l 1) : TernarySeries K → K) z
    simp [x] at c
  have nz : β a ≠ 0 := ea ▸ Polynomial.C_ne_zero.mpr xn
  have cmp : β (coverPolynomial p M F)=(β a)^p*coverPolynomial p m g := by
    simp only [coverPolynomial,map_add,map_sub,map_mul,map_pow]
    change (curveSubstitution φ i l v Polynomial.X)^p-
      curveSubstitution φ i l v (Polynomial.C M)*curveSubstitution φ i l v Polynomial.X+
      curveSubstitution φ i l v (Polynomial.C F)=_
    rw [curveSubstitution_X,curveSubstitution_C,curveSubstitution_C,hm,hg,ea]
    change (Polynomial.C x*Polynomial.X)^p-Polynomial.C (x^(p-1)*m)*(Polynomial.C x*Polynomial.X)+
      Polynomial.C (x^p*g)=_
    simp only [map_mul,map_pow,mul_pow]
    have pp := congrArg (Polynomial.C : TernarySeries K →+* Polynomial (TernarySeries K)) pred
    simp only [map_mul,map_pow] at pp
    linear_combination -(Polynomial.C m*Polynomial.X)*pp
  have : IsDomain (TernarySeries K) := NoZeroDivisors.to_isDomain _
  obtain ⟨γ,comp,_,improved⟩ := test (Polynomial (TernarySeries K)) β _ nz
    (ea ▸ curveSubstitution_principal φ i l il v) cmp
  refine ⟨γ,comp,fun b => improved _ (mixed_curve_ambient_order_drop p i l il v _ g m ?_ hg ⟨m0,rfl⟩ b)⟩
  rwa [prepared_map_field,order_map_field]

end Resolution.ArtinSchreier
