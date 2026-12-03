import research.Resolution.CoordinateBlowupModel
import research.Resolution.HypersurfaceBlowupChart
import Mathlib.Algebra.MvPolynomial.Division

/-! Equations on coordinate blowups of affine hypersurfaces in any
dimension. The center may have positive dimension. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry MvPolynomial affineBlowUpAlgebra
variable {k σ : Type*} [Field k]

private theorem coordinate_chart_coefficient (S : Set σ) (j : σ) (p : MvPolynomial σ k) :
    coordinateSubspaceEquiv k S j (algebraMap (MvPolynomial σ k) _ p) = chartSubst k S j p := by
  let e := coordinateSubspaceEquiv k S j
  suffices eq : e.toRingHom.comp (algebraMap (MvPolynomial σ k) _) = (chartSubst k S j).toRingHom from
    RingHom.congr_fun eq p
  apply MvPolynomial.ringHom_ext
  · intro c
    change e (algebraMap (MvPolynomial σ k) _ (C c)) = chartSubst k S j (C c)
    rw [← algebraMap_eq,← IsScalarTower.algebraMap_apply]
    exact (e.commutes c).trans ((chartSubst k S j).commutes c).symm
  · intro i
    change coordinateSubspaceEquiv k S j (algebraMap (MvPolynomial σ k) _ (X i)) = chartSubst k S j (X i)
    by_cases h : i ∈ S ∧ i ≠ j
    · rw [coordinateSubspaceEquiv_algebraMap_X_of_mem _ _ _ h.1 h.2,chartSubst_X_of_mem _ _ _ h.1 h.2]
    · rw [coordinateSubspaceEquiv_algebraMap_X_of_not _ _ _ h,chartSubst_X_of_not _ _ _ h]

/-- Divide the substituted equation by its full power of the exceptional
coordinate. The resulting polynomial cuts out the actual chart of the
hypersurface blowup, with the indicated map from the original coefficients. -/
theorem coordinate_hypersurface_chart (S : Set σ) (j : σ) (hj : j ∈ S)
    (F G : MvPolynomial σ k) (n : ℕ) (transform : chartSubst k S j F = (X j)^n * G)
    (primitive : ¬ (X j : MvPolynomial σ k) ∣ G) :
    let q := Ideal.Quotient.mk (Ideal.span {F})
    let D := affineBlowUpAlgebra ((coordinateIdeal k S).map q) (q (X j))
    ∃ e : D ≃+* (MvPolynomial σ k ⧸ Ideal.span {G}), ∀ p : MvPolynomial σ k,
      e (algebraMap _ D (q p)) = Ideal.Quotient.mk _ (chartSubst k S j p) := by
  let P := MvPolynomial σ k
  let I := coordinateIdeal k S
  let B := affineBlowUpAlgebra I (X j)
  let e := (coordinateSubspaceEquiv k S j).toRingEquiv
  let a := algebraMap P B (X j)
  let H := e.symm G
  have ea : e a = X j := (coordinate_chart_coefficient S j (X j : P)).trans (chartSubst_X_self k S j)
  have eh : e H = G := e.apply_symm_apply _
  have div : algebraMap P B F = a^n * H := by
    apply e.injective
    rw [map_mul,map_pow,ea,eh,← transform]
    exact coordinate_chart_coefficient S j F
  have prime : Prime a := by
    apply (MulEquiv.prime_iff e).mp
    rw [ea]
    exact MvPolynomial.X_prime
  have : (Ideal.span {a}).IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  have reg : Ideal.Quotient.mk (Ideal.span {a}) H ∈ nonZeroDivisors _ := by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro hz
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    exact primitive ⟨e z,by rw [← eh,hz,map_mul,ea]⟩
  obtain ⟨d,hd⟩ := hypersurface_blowup_chart_equiv (X_mem_coordinateIdeal k S hj) F n H div reg
  have eqIdeal : Ideal.span {G} = (Ideal.span {H}).map e.toRingHom := by
    rw [Ideal.map_span,Set.image_singleton]
    exact congrArg (fun z => Ideal.span {z}) eh.symm
  let E := Ideal.quotientEquiv _ _ e eqIdeal
  refine ⟨d.symm.trans E,fun p => ?_⟩
  rw [RingEquiv.trans_apply,← hd,RingEquiv.symm_apply_apply]
  exact congrArg (Ideal.Quotient.mk _) (coordinate_chart_coefficient S j p)

end Resolution.Lipman
