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

/-- A polynomial presentation of the ambient blowup chart gives the
hypersurface chart, with the indicated map on coefficients. -/
theorem polynomial_hypersurface_chart (J : Ideal (MvPolynomial σ k)) (j : σ) (hj : X j∈J)
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) (axis : φ (X j)=X j)
    (E : affineBlowUpAlgebra J (X j) ≃ₐ[k] MvPolynomial σ k)
    (base : ∀ P : MvPolynomial σ k, E (algebraMap (MvPolynomial σ k) _ P)=φ P)
    (F G : MvPolynomial σ k) (n : ℕ) (transform : φ F=(X j)^n*G)
    (primitive : ¬ (X j : MvPolynomial σ k) ∣ G) :
    let q := Ideal.Quotient.mk (Ideal.span {F})
    let D := affineBlowUpAlgebra (J.map q) (q (X j))
    ∃ e : D ≃+* (MvPolynomial σ k ⧸ Ideal.span {G}), ∀ P : MvPolynomial σ k,
      e (algebraMap _ D (q P))=Ideal.Quotient.mk _ (φ P) := by
  let P := MvPolynomial σ k
  let B := affineBlowUpAlgebra J (X j)
  let e := E.toRingEquiv
  let a := algebraMap P B (X j)
  let H := e.symm G
  have ea : e a = X j := (base _).trans axis
  have eh : e H = G := e.apply_symm_apply _
  have div : algebraMap P B F = a^n * H := by
    apply e.injective
    rw [map_mul,map_pow,ea,eh,← transform]
    exact base F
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
  obtain ⟨d,hd⟩ := hypersurface_blowup_chart_equiv hj F n H div reg
  have eqIdeal : Ideal.span {G} = (Ideal.span {H}).map e.toRingHom := by
    rw [Ideal.map_span,Set.image_singleton]
    exact congrArg (fun z => Ideal.span {z}) eh.symm
  let quotient := Ideal.quotientEquiv _ _ e eqIdeal
  refine ⟨d.symm.trans quotient,fun p => ?_⟩
  rw [RingEquiv.trans_apply,← hd,RingEquiv.symm_apply_apply]
  exact congrArg (Ideal.Quotient.mk _) (base p)

/-- Divide the substituted equation by its full power of the exceptional
coordinate. The resulting polynomial cuts out the actual chart of the
hypersurface blowup, with the indicated map from the original coefficients. -/
theorem coordinate_hypersurface_chart (S : Set σ) (j : σ) (hj : j ∈ S)
    (F G : MvPolynomial σ k) (n : ℕ) (transform : chartSubst k S j F = (X j)^n * G)
    (primitive : ¬ (X j : MvPolynomial σ k) ∣ G) :
    let q := Ideal.Quotient.mk (Ideal.span {F})
    let D := affineBlowUpAlgebra ((coordinateIdeal k S).map q) (q (X j))
    ∃ e : D ≃+* (MvPolynomial σ k ⧸ Ideal.span {G}), ∀ p : MvPolynomial σ k,
      e (algebraMap _ D (q p)) = Ideal.Quotient.mk _ (chartSubst k S j p) :=
  polynomial_hypersurface_chart (coordinateIdeal k S) j (X_mem_coordinateIdeal k S hj)
    (chartSubst k S j) (chartSubst_X_self k S j) (coordinateSubspaceEquiv k S j)
    (coordinate_chart_coefficient S j) F G n transform primitive

end Resolution.Lipman
