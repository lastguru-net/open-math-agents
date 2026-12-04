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

/-- The transformed base coefficient is divisible along every geometric direction. -/
theorem curve_base_division {K : Type v} [Field K] (φ : k →+* K)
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
/-- The actual divided equation specializes to the divided mixed cover
in every direction, with the same chart element for all residue fields. -/
theorem mixed_curve_chart_directions (p : ℕ) [Fact p.Prime] [CharP k p]
    (M F : TernarySeries k) (i l : Fin 3) (il : i ≠ l)
    (lin : M ∈ Ideal.span {X l,X i}^(p-1)) (con : F ∈ Ideal.span {X l,X i}^p) :
    let R := Polynomial (TernarySeries k)
    let a : R := Polynomial.C (X l)
    let D := affineBlowUpAlgebra (adaptedCurveCenter k i l) a
    let h := algebraMap R D
    ∃ y : D, h (coverPolynomial p M F)=(h a)^p*y ∧
      ∀ (K : Type v) [Field K] (φ : k →+* K) (v : Fin 3 → K),
        ∃ (m g : TernarySeries K) (γ : D →+* Polynomial (TernarySeries K)),
          subst (centerVariable {i} l v) (map φ M)=(X l : TernarySeries K)^(p-1)*m ∧
          subst (centerVariable {i} l v) (map φ F)=(X l : TernarySeries K)^p*g ∧
          γ.comp h=curveSubstitution φ i l v ∧ γ y=coverPolynomial p m g := by
  intro R a D h
  let J := adaptedCurveCenter k i l
  let : CharP (TernarySeries k) p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have la : (1:TernarySeries k)^(p-1)*M ∈ Ideal.span {X l,X i}^(p-1) := by
    simpa only [one_pow,one_mul] using lin
  have ca : (1:TernarySeries k)^p*F-0^p+1^(p-1)*M*0 ∈ Ideal.span {X l,X i}^p := by
    simpa [(Fact.out : p.Prime).ne_zero] using con
  have high : coverPolynomial p M F ∈ J^p := by
    unfold J adaptedCurveCenter
    simpa only [map_one,one_pow,one_mul] using
      (mixed_curve_blowup _ p M F (X l) (X i) 1 0 la ca).1
  have mem : a ∈ J := by rw [show J = _ from adapted_center_span i l]; exact Ideal.subset_span (by simp [a])
  obtain ⟨y,hy,test⟩ := blowup_chart_divided_order.{u,v} J a _ mem p high
  refine ⟨y,hy,fun K _ φ v => ?_⟩
  let β := curveSubstitution φ i l v
  obtain ⟨g,hg⟩ := curve_base_division φ i l il v p F con
  obtain ⟨m,hm⟩ := curve_base_division φ i l il v (p-1) M lin
  let x : TernarySeries K := X l
  have pred : x^(p-1)*x=x^p := by rw [← pow_succ,Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero]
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
  obtain ⟨γ,comp,val,_⟩ := test (Polynomial (TernarySeries K)) β _ nz
    (ea ▸ curveSubstitution_principal φ i l il v) cmp
  exact ⟨m,g,γ,hm,hg,comp,val⟩

set_option maxHeartbeats 800000 in
/-- Suppose the mixed cover is equimultiple along the coordinate curve, the
linear term has ordinary order at least p, and the prepared constant has order p.
On either base-direction chart the divided equation has order below p at
every prime over the origin, including nonclosed primes. -/
theorem mixed_curve_chart_all_primes_of_linear_order (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : TernarySeries k) (i l : Fin 3) (il : i ≠ l)
    (ord : (prepared p F).order=p)
    (highM : p ≤ M.order) (lin : M ∈ Ideal.span {X l,X i}^(p-1)) (con : F ∈ Ideal.span {X l,X i}^p) :
    let R := Polynomial (TernarySeries k)
    let a : R := Polynomial.C (X l)
    let D := affineBlowUpAlgebra (adaptedCurveCenter k i l) a
    let h := algebraMap R D
    ∃ y : D, h (coverPolynomial p M F)=(h a)^p*y ∧
      ∀ (q : Ideal D) [q.IsPrime], (maximalIdeal (TernarySeries k)).map (h.comp Polynomial.C) ≤ q →
        h Polynomial.X ∈ q →
        algebraMap D (Localization.AtPrime q) y ∉ maximalIdeal (Localization.AtPrime q)^p := by
  intro R a D h
  obtain ⟨y,hy,test⟩ := mixed_curve_chart_directions.{u,u} p M F i l il lin con
  refine ⟨y,hy,curve_chart_all_primes_of_directions p i l il y ?_⟩
  intro K _ _ _ φ v
  obtain ⟨m,g,γ,hm,hg,comp,val⟩ := test K φ v
  refine ⟨γ,comp,fun b => not_mem_local_power_of_image γ _ y p ?_⟩
  rw [val]
  apply curve_ambient_order_drop_of_linear_order p i l il v _ g _ m _ _ hg hm b
  · rwa [prepared_map_field,order_map_field]
  · rwa [order_map_field]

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
  have inside : (Ideal.span {X l,X i} : Ideal (TernarySeries k)) ≤ maximalIdeal _ := by
    rw [maximalIdeal_eq_span_range_X]
    apply Ideal.span_mono
    rintro _ (rfl | eq)
    · exact Set.mem_range_self _
    · obtain rfl := Set.mem_singleton_iff.mp eq
      exact Set.mem_range_self _
  have bound := Ideal.pow_right_mono inside p lin
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at bound
  exact mixed_curve_chart_all_primes_of_linear_order p M F i l il ord bound
    (Ideal.pow_le_pow_right (by omega : p-1≤p) lin) con

end Resolution.ArtinSchreier
