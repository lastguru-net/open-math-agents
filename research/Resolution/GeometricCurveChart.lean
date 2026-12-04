import research.Resolution.ChartTransformOrder
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! The formal substitutions for the improving curve are realized by ring
maps on the actual affine blowup algebra. Their divided equation detects
the order in the local rings of that algebra. -/

noncomputable section
namespace Resolution.Inseparable
open AlgebraicGeometry MvPowerSeries PointTransform IsLocalRing
universe u v
variable {k : Type u} [Field k]

/-- The center in adapted coordinates in the polynomial ordinate ring. -/
def adaptedCurveCenter (k : Type*) [Field k] (i l : Fin 3) : Ideal (Polynomial (TernarySeries k)) :=
  ordinateCurveIdeal (Ideal.span {X l,X i}) 1 0

/-- The homomorphism taking the quotient of the second base coordinate by
the exceptional coordinate to a prescribed geometric direction. -/
def curveSubstitution {K : Type v} [Field K] (φ : k →+* K) (i l : Fin 3) (v : Fin 3 → K) :
    Polynomial (TernarySeries k) →+* Polynomial (TernarySeries K) :=
  let μ := (substAlgHom (R := K) (S := K) (curve_hasSubst i l v)).toRingHom.comp (map φ)
  Polynomial.eval₂RingHom (Polynomial.C.comp μ) (Polynomial.C (X l)*Polynomial.X)

theorem curveSubstitution_C {K : Type v} [Field K] (φ : k →+* K) (i l : Fin 3) (v : Fin 3 → K)
    (s : TernarySeries k) : curveSubstitution φ i l v (Polynomial.C s) =
      Polynomial.C (subst (centerVariable {i} l v) (map φ s)) := by
  unfold curveSubstitution
  simp only [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,substAlgHom_apply]

theorem curveSubstitution_X {K : Type v} [Field K] (φ : k →+* K) (i l : Fin 3) (v : Fin 3 → K) :
    curveSubstitution φ i l v Polynomial.X = Polynomial.C (X l)*Polynomial.X := Polynomial.eval₂_X _ _

theorem curveSubstitution_exceptional {K : Type v} [Field K] (φ : k →+* K) (i l : Fin 3) (il : i ≠ l) (v : Fin 3 → K) :
    curveSubstitution φ i l v (Polynomial.C (X l)) = Polynomial.C (X l) := by
  rw [curveSubstitution_C,map_X,subst_X (curve_hasSubst i l v)]
  simp [centerVariable,il.symm]

theorem curveSubstitution_transverse {K : Type v} [Field K] (φ : k →+* K) (i l : Fin 3) (v : Fin 3 → K) :
    curveSubstitution φ i l v (Polynomial.C (X i)) = Polynomial.C ((X i+C (v i))*X l) := by
  rw [curveSubstitution_C,map_X,subst_X (curve_hasSubst i l v)]
  simp [centerVariable]

theorem adapted_center_span (i l : Fin 3) :
    adaptedCurveCenter k i l = Ideal.span {Polynomial.X,Polynomial.C (X l),Polynomial.C (X i)} := by
  simp only [adaptedCurveCenter,ordinateCurveIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
    map_one,map_zero,one_mul,add_zero]
  rw [Ideal.span_insert Polynomial.X,sup_comm]

theorem curveSubstitution_principal {K : Type v} [Field K] (φ : k →+* K) (i l : Fin 3) (il : i ≠ l)
    (v : Fin 3 → K) : (adaptedCurveCenter k i l).map (curveSubstitution φ i l v) =
      Ideal.span {Polynomial.C (X l)} := by
  rw [adapted_center_span,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton,
    curveSubstitution_exceptional φ i l il,curveSubstitution_transverse,curveSubstitution_X]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (rfl|rfl|eq)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton_self _
    · obtain rfl := Set.mem_singleton_iff.mp eq
      rw [map_mul]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))

/-- In each actual affine blowup chart of an improving adapted curve, one
divided equation works over every geometric direction and every ordinate
on its fiber. Its order in the contracted local rings is strictly less
than the original multiplicity. -/
theorem improving_curve_chart (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (f : TernarySeries k) (j : Fin 3) (e : TernarySeries k ≃ₐ[k] TernarySeries k)
    (good : ImprovingCurveCoordinates.{u,v} p f j e)
    (i l : Fin 3) (ij : i ≠ j) (lj : l ≠ j) (il : i ≠ l) :
    let H := prepared p (e f)
    let R := Polynomial (TernarySeries k)
    let a : R := Polynomial.C (X l)
    let D := affineBlowUpAlgebra (adaptedCurveCenter k i l) a
    ∃ y : D, algebraMap R D (ArtinSchreier.coverPolynomial p 0 H) = (algebraMap R D a)^p*y ∧
      ∀ (K : Type v) [Field K] [CharP K p] [PerfectField K] (φ : k →+* K) (v : Fin 3 → K),
        ∃ (g : TernarySeries K) (γ : D →+* Polynomial (TernarySeries K)),
          γ.comp (algebraMap R D) = curveSubstitution φ i l v ∧
          γ y = ArtinSchreier.coverPolynomial p 0 g ∧ (prepared p g).order < p ∧
          ∀ b : TernarySeries K, let Q := LocalPolynomialOrder.center (maximalIdeal (TernarySeries K)) b
            algebraMap D (Localization.AtPrime (Q.comap γ)) y ∉ maximalIdeal (Localization.AtPrime (Q.comap γ))^p := by
  let H := prepared p (e f)
  let J := adaptedCurveCenter k i l
  let a : Polynomial (TernarySeries k) := Polynomial.C (X l)
  have pair : insert l ({i} : Finset (Fin 3)) = other j := by
    revert ij lj il
    fin_cases i <;> fin_cases l <;> fin_cases j <;> decide
  have along := good.1
  rw [← pair] at along
  have mh : H ∈ Ideal.span {X l,X i}^p := by
    simpa only [Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton] using
      (centerOrder_iff_ideal_power {i} l (by simpa using il.symm) p _).mp along
  have : CharP (TernarySeries k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have cert : (1 : TernarySeries k)^p*H-0^p ∈ Ideal.span {X l,X i}^p := by
    simpa [(Fact.out : p.Prime).ne_zero] using mh
  have high : ArtinSchreier.coverPolynomial p 0 H ∈ J^p := by
    unfold J adaptedCurveCenter
    simpa only [map_one,one_pow,one_mul] using ordinateCurveIdeal_equimultiple p _ _ _ H cert
  have mem : a ∈ J := by rw [show J = _ from adapted_center_span i l]; exact Ideal.subset_span (by simp [a])
  obtain ⟨y,hy,test⟩ := blowup_chart_divided_order.{u,v} J a _ mem p high
  refine ⟨y,hy,fun K _ _ _ φ v => ?_⟩
  let β := curveSubstitution φ i l v
  obtain ⟨g,pull,small,low⟩ := good.2 K φ i l ij lj il v
  have ea : β a = Polynomial.C (X l) := curveSubstitution_exceptional φ i l il v
  have xn : (X l : TernarySeries K) ≠ 0 := by
    intro z
    have c := congrArg (coeff (Finsupp.single l 1) : TernarySeries K → K) z
    simp at c
  have nz : β a ≠ 0 := ea ▸ (Polynomial.C_ne_zero.mpr xn)
  have cmp : β (ArtinSchreier.coverPolynomial p 0 H) =
      (β a)^p*ArtinSchreier.coverPolynomial p 0 g := by
    simp only [ArtinSchreier.coverPolynomial,map_zero,zero_mul,sub_zero,map_add,map_pow]
    change (curveSubstitution φ i l v Polynomial.X)^p + curveSubstitution φ i l v (Polynomial.C H) = _
    rw [curveSubstitution_X,curveSubstitution_C,pull,ea,map_mul,map_pow,mul_pow]
    ring
  have : IsDomain (TernarySeries K) := NoZeroDivisors.to_isDomain _
  obtain ⟨γ,comp,val,improved⟩ := test (Polynomial (TernarySeries K)) β _ nz
    (ea ▸ curveSubstitution_principal φ i l il v) cmp
  exact ⟨g,γ,comp,val,small,fun b => improved _ (low b)⟩

end Resolution.Inseparable
