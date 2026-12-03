import research.Resolution.Cases.RegularModel
import research.Resolution.Cases.Singularity.Curves.Resolution

open AlgebraicGeometry CategoryTheory

namespace Resolution

universe u

/-- An integral variety over a perfect field admits a smooth resolution in
dimension at most one. A finite normalization supplies the regular model. -/
theorem curveModel (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    [IsIntegral X] (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    (hdim : topologicalKrullDim X ≤ 1) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
      IsIntegral Y ∧ IsProper π ∧ Smooth (π ≫ sX) ∧ Scheme.BirationalOver π (𝟙 X) := by
  let π := Singularity.Curves.normalizationHom X
  have h : Singularity.IsResolution π :=
    Singularity.Curves.isResolution_normalizationHom sX hdim
  obtain ⟨U, hU, iso⟩ := h.isIso_over
  have reg : IsRegular _ := ⟨h.regular⟩
  have prop : IsProper π := h.proper
  have hdense : Dense (U : Set X) := by
    apply U.isOpen.dense
    refine ⟨genericPoint X, ?_⟩
    rw [hU]
    exact Singularity.isRegularLocalRing_of_isField (Field.toIsField X.functionField)
  refine ⟨_, π, of_regular_model k sX π U hdense ?_⟩
  simpa only [hU] using h.dense

end Resolution
