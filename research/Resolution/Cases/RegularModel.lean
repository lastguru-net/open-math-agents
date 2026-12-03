import Hironaka.Algebra.RegularSmooth.RegularSmoothEquiv
import Hironaka.Algebra.Local.Regular
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.Morphisms.Proper

open AlgebraicGeometry CategoryTheory

namespace Resolution

universe u

/-- Convert a proper regular model that is an isomorphism on dense opens into
the integral, smooth, birational model used in the resolution target. -/
theorem of_regular_model (k : Type u) [Field k] [PerfectField k] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX] [IsIntegral X]
    (π : Y ⟶ X) [IsProper π] [IsRegular Y] (U : X.Opens)
    (hU : Dense (U : Set X)) (hV : Dense (π ⁻¹' (U : Set X))) [IsIso (π ∣_ U)] :
    IsIntegral Y ∧ IsProper π ∧ Smooth (π ≫ sX) ∧ Scheme.BirationalOver π (𝟙 X) := by
  let V := π ⁻¹ᵁ U
  have : Nonempty U.toScheme := hU.nonempty.to_subtype
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : IsIntegral V.toScheme := IsIntegral.of_isIso (inv (π ∣_ U))
  have : IrreducibleSpace (V : Set Y) := inferInstanceAs (IrreducibleSpace V.toScheme)
  have hI : IsIrreducible (V : Set Y) := IsIrreducible.of_subtype
  have : IrreducibleSpace Y := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set Y)
    rw [← hV.closure_eq]
    exact hI.closure)
  have : IsReduced Y := by
    apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro y
    have : IsRegularLocalRing (Y.presheaf.stalk y) := IsRegular.isRegularAt y
    infer_instance
  refine ⟨isIntegral_of_irreducibleSpace_of_isReduced _, inferInstance,
    (Scheme.smooth_iff_isRegular _).mpr inferInstance, ?_⟩
  refine ⟨⟨V, hV, U, hU, asIso (π ∣_ U)⟩, ?_⟩
  change (π ∣_ U) ≫ U.ι ≫ 𝟙 X = V.ι ≫ π
  rw [Category.comp_id, morphismRestrict_ι]

end Resolution
