import FormalConjectures.Wikipedia.ResolutionOfSingularities
import research.Resolution.Cases.NormalReduction

/-! The curve case and the normalization reduction for resolution of singularities. -/

open AlgebraicGeometry CategoryTheory

namespace Resolution

universe u

/-- The target in dimension at most one, over a perfect field of any characteristic. -/
theorem hasResolution_dim_le_one (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX]
    (hdim : topologicalKrullDim X ≤ 1) : Scheme.HasResolution sX :=
  curveModel k sX hdim

/-- Reduction of the original statement to normal surfaces and threefolds. -/
theorem hasResolution_of_normal_cases (k : Type u) [Field k] [PerfectField k]
    (resolve : ∀ {N : Scheme.{u}} (s : N ⟶ Spec (.of k)) [IsIntegral N]
      [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s],
      (∀ y : N, IsIntegrallyClosed (N.presheaf.stalk y)) →
      1 < topologicalKrullDim N → topologicalKrullDim N ≤ 3 → Scheme.HasResolution s)
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX]
    [QuasiCompact sX] [IsSeparated sX] (hdim : topologicalKrullDim X ≤ 3) :
    Scheme.HasResolution sX :=
  of_normal_dim_two_or_three k (fun s => resolve s) sX hdim

end Resolution
