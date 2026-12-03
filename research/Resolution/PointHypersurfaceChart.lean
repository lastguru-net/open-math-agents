import research.Resolution.CoordinateBlowupModel
import research.Resolution.ConicBlowupTransform
import research.Resolution.HypersurfaceBlowupChart
import Mathlib.Algebra.MvPolynomial.Division

/-! The local equation after blowing up a hypersurface in affine three-space at
the origin. The polynomial quotient presents the actual affine blowup chart. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry MvPolynomial
variable {k : Type*} [Field k]
private abbrev P (k : Type*) [Field k] := MvPolynomial (Fin 3) k
private abbrev origin (k : Type*) [Field k] := affineBlowUpAlgebra.coordinateIdeal k (Set.univ : Set (Fin 3))
private abbrev ambient (k : Type*) [Field k] := affineBlowUpAlgebra (origin k) (X 0)
private abbrev planeEquiv (k : Type*) [Field k] :=
  (affineBlowUpAlgebra.coordinateSubspaceEquiv k (Set.univ : Set (Fin 3)) 0).toRingEquiv

private theorem origin_eq : origin k = idealOfVars (Fin 3) k := by
  simp [origin, affineBlowUpAlgebra.coordinateIdeal, idealOfVars]

private theorem model_coefficient (p : P k) :
    planeEquiv k (algebraMap (P k) (ambient k) p) = firstBlowupSubstitution k p := by
  suffices eq : (planeEquiv k).toRingHom.comp (algebraMap (P k) (ambient k)) =
      firstBlowupSubstitution k from RingHom.congr_fun eq p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, firstBlowupSubstitution, eval₂Hom_C]
    rw [← algebraMap_eq, ← IsScalarTower.algebraMap_apply k (P k) (ambient k)]
    exact (affineBlowUpAlgebra.coordinateSubspaceEquiv k Set.univ (0 : Fin 3)).commutes a
  · intro i
    change affineBlowUpAlgebra.coordinateSubspaceEquiv k Set.univ (0 : Fin 3)
      (algebraMap (P k) (ambient k) (X i)) = firstBlowupSubstitution k (X i)
    fin_cases i
    · rw [affineBlowUpAlgebra.coordinateSubspaceEquiv_algebraMap_X_of_not _ _ _ (by simp)]
      simp [firstBlowupSubstitution]
    · rw [affineBlowUpAlgebra.coordinateSubspaceEquiv_algebraMap_X_of_mem _ _ _ (Set.mem_univ _) (by decide)]
      simpa [firstBlowupSubstitution] using mul_comm (X 1 : P k) (X 0)
    · rw [affineBlowUpAlgebra.coordinateSubspaceEquiv_algebraMap_X_of_mem _ _ _ (Set.mem_univ _) (by decide)]
      simpa [firstBlowupSubstitution] using mul_comm (X 2 : P k) (X 0)

/-- Dividing the pullback equation by the exceptional parameter, with nonzero
restriction on its plane, gives a presentation of the blowup of the hypersurface
itself. On the coefficients of the surface, the isomorphism is the chart substitution. -/
theorem point_hypersurface_chart (F G : P k) (n : ℕ)
    (pullback : firstBlowupSubstitution k F = (X 0)^n * G)
    (nonzero : exceptionalPlaneRestriction k G ≠ 0) :
    let q := Ideal.Quotient.mk (Ideal.span {F})
    let D := affineBlowUpAlgebra ((idealOfVars (Fin 3) k).map q) (q (X 0))
    ∃ e : D ≃+* (P k ⧸ Ideal.span {G}), ∀ p : P k,
      e (algebraMap _ D (q p)) = Ideal.Quotient.mk _ (firstBlowupSubstitution k p) := by
  rw [← origin_eq]
  let e := planeEquiv k
  let a := algebraMap (P k) (ambient k) (X 0)
  have ea : e a = X 0 := (model_coefficient (X 0 : P k)).trans (by simp [firstBlowupSubstitution])
  have ha : X (R := k) (0 : Fin 3) ∈ origin k := affineBlowUpAlgebra.X_mem_coordinateIdeal _ _ (Set.mem_univ _)
  let H := e.symm G
  have eh : e H = G := e.apply_symm_apply _
  have div : algebraMap (P k) (ambient k) F = a^n * H := by
    apply e.injective
    rw [model_coefficient, map_mul, map_pow,ea,eh,pullback]
  have prime : Prime a := by
    apply (MulEquiv.prime_iff e).mp
    rw [ea]
    exact MvPolynomial.X_prime
  have primeIdeal : (Ideal.span {a}).IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  have nz : Ideal.Quotient.mk (Ideal.span {a}) H ≠ 0 := by
    intro zero
    obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp zero)
    apply nonzero
    rw [← eh,hv,map_mul,ea,map_mul]
    simp [exceptionalPlaneRestriction]
  have reg : Ideal.Quotient.mk (Ideal.span {a}) H ∈ nonZeroDivisors _ := by
    exact mem_nonZeroDivisors_iff_ne_zero.mpr nz
  obtain ⟨d,hd⟩ := hypersurface_blowup_chart_equiv ha F n H div reg
  have eqIdeal : Ideal.span {G} = (Ideal.span {H}).map e.toRingHom := by
    rw [Ideal.map_span,Set.image_singleton]
    exact congrArg (fun z => Ideal.span {z}) eh.symm
  let change := Ideal.quotientEquiv _ _ e eqIdeal
  refine ⟨d.symm.trans change, fun p => ?_⟩
  rw [RingEquiv.trans_apply, ← hd, RingEquiv.symm_apply_apply]
  change Ideal.Quotient.mk _ (e (algebraMap (P k) (ambient k) p)) = _
  rw [model_coefficient]

end Resolution.Lipman
