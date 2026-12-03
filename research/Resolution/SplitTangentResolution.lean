import research.Resolution.FormalSplitNode
import research.Resolution.GlobalFormalSurfaceResolution

/-! Resolution for analytically irreducible surface singularities with
two distinct tangent planes over their residue field. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory IsLocalRing
open Lipman Lipman.FormalPointChart
universe u

/-- A completed surface hypersurface is a domain and its tangent cone is
the union of two distinct planes over its perfect coefficient field. -/
def HasSplitTransverseTangent (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : PerfectField K) (F : Series K) (p : Fin 3 → Series K),
    Nonempty (AdicCompletion (maximalIdeal A) A ≃+* Surface K F) ∧ IsDomain (Surface K F) ∧
    Ideal.span (Set.range p) = maximalIdeal (Series K) ∧ F-p 1*p 2 ∈ maximalIdeal (Series K)^3

/-- The tangent planes alone suffice to resolve such surface singularities.
Neither their higher coefficients nor a blowup bound need be supplied. -/
theorem hasResolution_of_split_transverse_tangents (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (models : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → HasSplitTransverseTangent (X.presheaf.stalk x)) :
    Scheme.HasResolution s := by
  apply hasResolution_of_split_A_points k s
  intro x hx
  obtain ⟨K,_,_,F,p,⟨E⟩,domain,span,jet⟩ := models x hx
  obtain ⟨n,⟨M⟩⟩ := split_tangent_normal_form F p span jet
  exact ⟨K,inferInstance,inferInstance,n+1,⟨E.trans M⟩⟩

/-- A product with the affine line gives the corresponding resolution for a
threefold with singular curves. -/
theorem hasResolution_affineLine_of_split_transverse_tangents (k : Type u) [Field k] [PerfectField k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (models : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → HasSplitTransverseTangent (X.presheaf.stalk x)) :
    Scheme.HasResolution ((𝔸(ULift.{u} (Fin 1); X) ↘ X) ≫ s) :=
  hasResolution_affineSpace _ s (hasResolution_of_split_transverse_tangents k s models)

end Resolution
