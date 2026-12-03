import research.Resolution.Cases.TargetCases
import research.Resolution.Cases.CharacteristicZero

/-! Resolution in characteristic zero and reduction of the full target to normal
surfaces and threefolds in positive characteristic. -/

open AlgebraicGeometry CategoryTheory

namespace Resolution

universe u

/-- The characteristic-zero case with the exact upstream definition and no dimension bound. -/
theorem hasResolution_char_zero (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX] : Scheme.HasResolution sX :=
  characteristicZeroModel k sX

/-- It suffices to construct smooth resolutions of normal surfaces and threefolds
in positive characteristic. -/
theorem full_target_of_normal_positive_characteristic
    (resolve : ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [CharP k p] [Fact p.Prime]
      {N : Scheme.{u}} (s : N ⟶ Spec (.of k)) [IsIntegral N]
      [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s],
      (∀ y : N, IsIntegrallyClosed (N.presheaf.stalk y)) →
      1 < topologicalKrullDim N → topologicalKrullDim N ≤ 3 → Scheme.HasResolution s) :
    type_of% @AlgebraicGeometry.resolution_of_singularities_of_topologicalKrullDim_le_three.{u} := by
  intro k hk hperf X sX hi hl hq hs hdim
  obtain ⟨p, cp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with prime | rfl
  · have : Fact p.Prime := ⟨prime⟩
    exact hasResolution_of_normal_cases k (fun s => resolve k p s) sX hdim
  · have : CharZero k := CharP.charP_to_charZero k
    exact hasResolution_char_zero k sX

end Resolution
