import research.Resolution.FormalSplitNode
import research.Resolution.GlobalFormalSurfaceResolution

/-! Resolution for normal surface hypersurfaces with a nondegenerate
binary tangent form in formal coordinates over their perfect residue fields. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory IsLocalRing MvPowerSeries
open Lipman Lipman.FormalPointChart
universe u

/-- At the given local ring, the completion is a normal surface hypersurface
whose binary quadratic part has nonzero discriminant. -/
def HasNormalBinaryTangent (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : PerfectField K) (F : Series K) (q : BinaryQuadratic K),
    Nonempty (AdicCompletion (maximalIdeal A) A ≃+* Surface K F) ∧ IsDomain (Surface K F) ∧
    IsIntegrallyClosed (Surface K F) ∧ q.disc ≠ 0 ∧ F-q.eval (X 1) (X 2) ∈ maximalIdeal (Series K)^3

/-- Such surface points admit a global resolution over the ground field,
including when the two tangent planes are conjugate. -/
theorem hasResolution_of_normal_binary_tangents (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (models : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → HasNormalBinaryTangent (X.presheaf.stalk x)) :
    Scheme.HasResolution s := by
  apply hasResolution_of_formal_surface_depth k s
  intro x hx
  obtain ⟨K,_,_,F,q,E,_,_,nd,jet⟩ := models x hx
  obtain ⟨n,done⟩ := q.finite_depth_of_binary_tangent nd F jet
  exact ⟨n,K,inferInstance,F,E,done⟩

end Resolution
