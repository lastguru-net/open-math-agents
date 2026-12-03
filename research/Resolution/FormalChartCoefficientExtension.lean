import research.Resolution.BlowupCoefficientExtension
import research.Resolution.FinitePowerSeriesBaseChange
import research.Resolution.FormalDoubleLineStepRing

/-! Finite extension of the coefficient field on the actual blowup chart of
a formal hypersurface. All direction coordinates are preserved. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
open scoped TensorProduct

set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- The ground-field structure inherited from the formal surface. -/
@[instance_reducible] def chartAlgebra (F : Series k) : Algebra k (surfaceChart k F) :=
  ((algebraMap (Surface k F) (surfaceChart k F)).comp (algebraMap k (Surface k F))).toAlgebra

/-- Extending scalars on the first chart is the first chart of the
coefficientwise extended equation. The original functions, direction
ratios, and extension-field constants have their specified images. -/
theorem finite_surface_chart_extension [FiniteDimensional k K] (F : Series k) :
    let F' := MvPowerSeries.map (algebraMap k K) F
    let j := surfaceChartMap k F
    let j' := surfaceChartMap K F'
    letI := chartAlgebra k F
    ∃ E : ((surfaceChart k F) ⊗[k] K) ≃+* surfaceChart K F',
      (∀ s : Series k, E (j (coeffMap k s) ⊗ₜ[k] 1) = j' (coeffMap K (MvPowerSeries.map (algebraMap k K) s))) ∧
      (∀ i : Fin 3, E (j (ratio k i) ⊗ₜ[k] 1) = j' (ratio K i)) ∧
      (∀ c : K, E (1 ⊗ₜ[k] c) = j' (coeffMap K (C c))) := by
  let F' := MvPowerSeries.map (algebraMap k K) F
  let A := Surface k F
  let S := Surface K F'
  let π := surfaceProjection k F
  let σ := surfaceProjection K F'
  let I := (maximalIdeal (Series k)).map π
  let J := (maximalIdeal (Series K)).map σ
  let a := π (X 0)
  let b := σ (X 0)
  let D := surfaceChart k F
  let T := surfaceChart K F'
  let j := surfaceChartMap k F
  let j' := surfaceChartMap K F'
  obtain ⟨e,he⟩ := finite_hypersurface_base_change (K := K) F
  change (A ⊗[k] K) ≃+* S at e
  let ρ := MvPowerSeries.map (algebraMap k K) (σ := Fin 3)
  let ψ : A →+* S := Ideal.quotientMap (Ideal.span {F'}) ρ (by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact Ideal.mem_span_singleton_self F')
  let : Algebra A S := ψ.toAlgebra
  have val (s : Series k) : algebraMap A S (π s) = σ (MvPowerSeries.map (algebraMap k K) s) := rfl
  let e' : (A ⊗[k] K) ≃ₐ[A] S := { e with
    commutes' := fun x => by
      obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective x
      change e (π s ⊗ₜ[k] 1) = σ (ρ s)
      simpa [ρ] using he s 1 }
  have comp : (algebraMap A S).comp π = σ.comp (MvPowerSeries.map (algebraMap k K)) := RingHom.ext val
  have center : I.map (algebraMap A S) = J := by
    change ((maximalIdeal (Series k)).map π).map _ = _
    rw [Ideal.map_map,comp,← Ideal.map_map]
    apply congrArg (Ideal.map σ)
    rw [maximalIdeal_eq_span_range_X,maximalIdeal_eq_span_range_X,Ideal.map_span,← Set.range_comp]
    congr 2
    funext i
    exact map_X _ i
  have same : algebraMap A S a = b := by simpa [a,b] using val (X 0)
  let B := affineBlowUpAlgebra (I.map (algebraMap A S)) (algebraMap A S a)
  obtain ⟨g,hg⟩ := affineBlowUpAlgebra.exists_equiv_over (a := algebraMap A S a) (b := b) (J := J)
    (RingEquiv.refl S) (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem π (variable_mem k 0)))
    (by simpa using center) same
  let : Algebra k D := chartAlgebra k F
  obtain ⟨u,hu⟩ := affine_chart_coefficient_extension k K A S e' I a
  let E := u.trans g
  let f := E.toRingHom.comp (algebraMap D (D ⊗[k] K))
  have base (x : A) : f (algebraMap A D x) = algebraMap S T (algebraMap A S x) := by
    change g (u (algebraMap A D x ⊗ₜ[k] 1)) = _
    rw [hu]
    have one : e' (1 ⊗ₜ[k] (1 : K)) = 1 := map_one e'
    rw [one,map_one,one_mul, AlgHom.commutes,IsScalarTower.algebraMap_apply A S B]
    exact hg _
  have cf (s : Series k) : f (j (coeffMap k s)) = j' (coeffMap K (MvPowerSeries.map (algebraMap k K) s)) := by
    rw [show j (coeffMap k s) = _ from surfaceChartMap_coeff k F s,base,val, surfaceChartMap_coeff]
  refine ⟨E,cf,?_,?_⟩
  · intro i
    change f (j (ratio k i)) = j' (ratio K i)
    have t : f (j (parameter k)) = j' (parameter K) := by simpa [parameter] using cf (X 0)
    have reg : j' (parameter K) ∈ nonZeroDivisors T := by
      change surfaceChartMap K F' (coeffMap K (X 0)) ∈ _
      rw [surfaceChartMap_coeff]
      exact affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
    apply (mul_cancel_left_mem_nonZeroDivisors reg).mp
    rw [← t,← map_mul,← map_mul,parameter_mul_ratio,cf,t,← map_mul,parameter_mul_ratio,map_X]
  · intro c
    change g (u (1 ⊗ₜ[k] c)) = _
    rw [hu,map_one,mul_one,hg]
    have hc : e' (1 ⊗ₜ[k] c) = σ (C c) := by
      change e (1 ⊗ₜ[k] c) = σ (C c)
      simpa [σ,F'] using he 1 c
    rw [RingEquiv.refl_apply,hc,surfaceChartMap_coeff]

end Resolution.Lipman.FormalPointChart
