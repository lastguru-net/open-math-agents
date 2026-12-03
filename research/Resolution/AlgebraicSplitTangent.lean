import research.Resolution.SplitTangentResolution
import research.Resolution.CompletedLocalHypersurface

/-! A split transverse quadratic tangent can be tested in the original
algebraic local ring before passing to the completion. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory IsLocalRing
open Lipman Lipman.FormalPointChart
universe u

/-- A hypersurface in a regular local threefold has a split transverse
tangent when its defining equation agrees with the product of two parameters
modulo the cube of the maximal ideal. -/
theorem hasSplitTransverseTangent_of_algebraic_equation (k R : Type u) [Field k] [PerfectField k]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra k R] [FiniteDimensional k (ResidueField R)]
    (x : Fin 3 → R) (gen : Ideal.span (Set.range x) = maximalIdeal R) (dim : ringKrullDim R = 3)
    (f : R) [IsLocalRing (R ⧸ Ideal.span {f})] (jet : f-x 1*x 2 ∈ maximalIdeal R^3)
    [IsDomain (AdicCompletion (maximalIdeal (R ⧸ Ideal.span {f})) (R ⧸ Ideal.span {f}))] :
    HasSplitTransverseTangent (R ⧸ Ideal.span {f}) := by
  let I := maximalIdeal R
  let J := Ideal.span {f}
  let B := AdicCompletion I R
  let K := ResidueField R
  let : PerfectField K := Algebra.IsAlgebraic.perfectField k (L := ResidueField R)
  obtain ⟨e,_,_,vars⟩ := completed_local_coordinates k R x gen dim
  let F := e.symm (algebraMap R B f)
  have ideals : Ideal.span {F} = (J.map (algebraMap R B)).map e.symm.toRingHom := by
    rw [Ideal.map_map,Ideal.map_span,Set.image_singleton]
    rfl
  have E : AdicCompletion (maximalIdeal (R ⧸ J)) (R ⧸ J) ≃+* Surface K F := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective]
    exact (adicCompletionQuotientRingEquiv I J).symm.trans (Ideal.quotientEquiv _ _ e.symm ideals)
  let : IsDomain (Surface K F) := E.symm.injective.isDomain E.symm.toRingHom
  refine ⟨K,inferInstance,inferInstance,F,MvPowerSeries.X,⟨E⟩,inferInstance,(MvPowerSeries.maximalIdeal_eq_span_range_X _ _).symm,?_⟩
  let ι := algebraMap R B
  have lead := Ideal.mem_map_of_mem e.symm.toRingHom (Ideal.mem_map_of_mem ι jet)
  have mB : (maximalIdeal R).map ι = maximalIdeal B := AdicCompletion.maximalIdeal_eq_map.symm
  rw [Ideal.map_pow,mB,Ideal.map_pow,map_maximalIdeal_of_surjective _ e.symm.surjective] at lead
  change e.symm (ι (f-x 1*x 2)) ∈ _ at lead
  have param (i : Fin 3) : e.symm (ι (x i)) = MvPowerSeries.X i := e.symm_apply_eq.mpr (vars i).symm
  simpa only [map_sub,map_mul,param] using lead

end Resolution
