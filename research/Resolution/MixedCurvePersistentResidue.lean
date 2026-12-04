import research.Resolution.MixedGeometricCurveImprovement
import research.Resolution.CurveCenterResidue

/-! When the initial linear term has ordinary order exactly p-1, a
geometric point retaining order p on a curve chart lies over a uniquely
specified base-field direction and has a uniquely specified rational ordinate. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable Resolution.PointTransform IsLocalRing
universe u v
variable {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Every geometric point retaining order p has the same two chart
coordinates, already defined over the ground field. -/
theorem persistent_mixed_curve_residue (M F : TernarySeries k) (i j : Fin 3) (ij : i ≠ j)
    (ord : M.order=(p-1:ℕ)) (along : F ∈ Ideal.span {X j,X i}^p) :
    let slope := curveSlope i j (p-1) (initialPolynomial M)
    ∃ b : k, ∀ (K : Type v) [Field K] [CharP K p] (φ : k →+* K) (a : Fin 3 → K)
      (m g z : TernarySeries K),
      subst (centerVariable {i} j a) (map φ M)=X j^(p-1)*m →
      subst (centerVariable {i} j a) (map φ F)=X j^p*g →
      (let Q := LocalPolynomialOrder.center (maximalIdeal (TernarySeries K)) z
       algebraMap _ (Localization.AtPrime Q) (coverPolynomial p m g) ∈ maximalIdeal (Localization.AtPrime Q)^p) →
      a i=φ slope ∧ constantCoeff z=φ b := by
  intro slope
  let d (_ : Fin 3) := slope
  obtain ⟨G,hG⟩ := curve_base_division (RingHom.id k) i j ij d p F along
  have div : subst (centerVariable {i} j d) F=X j^p*G := by simpa using hG
  let b := (frobeniusEquiv k p).symm (-constantCoeff G)
  have bp : b^p = -constantCoeff G := frobenius_apply_frobeniusEquiv_symm k p _
  refine ⟨b,fun K _ _ φ a m g z pm pf high => ?_⟩
  let : CharP (TernarySeries K) p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have data := (LocalPolynomialOrder.cover_order_iff p m g z p).mp high
  obtain ⟨_,mh,gh⟩ := data
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at mh gh
  have hj : j ∉ ({i}:Finset (Fin 3)) := by simpa using ij.symm
  have original := pm
  rw [center_pullback {i} j hj] at pm
  have baseOrd : (map φ M).order=(p-1:ℕ) := (order_map_field φ _).trans ord
  have same := le_antisymm (center_transform_order {i} j hj (p-1) _ m
    ((order_shear j _ _).trans baseOrd) pm).1 mh
  obtain ⟨c,cn,tangent⟩ := curve_tangent_of_persistence i j ij a (p-1) _ m baseOrd original same
  have hp := (Fact.out : p.Prime).one_lt
  have non : ¬ p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have direction : a i=φ slope := by
    change a i=φ (curveSlope i j (p-1) _)
    rw [← curveSlope_map φ,← initialPolynomial_map_field,tangent,
      curveSlope_pure i j ij _ ((CharP.cast_eq_zero_iff K p _).not.mpr non) _ _ cn]
  refine ⟨direction,?_⟩
  have V : (fun t => map φ (centerVariable {i} j d t))=centerVariable {i} j a := by
    funext t
    by_cases h : t=i
    · subst t; simp [centerVariable,d,direction]
    · simp [centerVariable,h]
  have mapped := congrArg (map φ) div
  rw [map_subst (curve_hasSubst i j d),V,pf,map_mul,map_pow,map_X] at mapped
  have xnz : (X j:TernarySeries K) ≠ 0 := by
    intro zero
    have := congrArg (coeff (Finsupp.single j 1) : TernarySeries K → K) zero
    simp at this
  have eq := mul_left_cancel₀ (pow_ne_zero p xnz) mapped
  have oneM : (1:ℕ∞) ≤ m.order := by rw [same]; exact_mod_cast (by omega : 1≤p-1)
  have oneG : (1:ℕ∞) ≤ (z^p-m*z+g).order :=
    (show (1:ℕ∞) ≤ (p:ℕ∞) by exact_mod_cast hp.le).trans gh
  have zero := one_le_order_iff_constCoeff_eq_zero.mp oneG
  rw [map_add,map_sub,map_pow,map_mul,one_le_order_iff_constCoeff_eq_zero.mp oneM,zero_mul,sub_zero,
    eq,constantCoeff_map] at zero
  have powers : (constantCoeff z)^p=(φ b)^p := by
    rw [← map_pow φ,bp,map_neg]; exact eq_neg_of_add_eq_zero_left zero
  exact frobenius_inj K p powers

end Resolution.ArtinSchreier
