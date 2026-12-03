import research.Resolution.Cases.NormalModel
import research.Resolution.Cases.CurveModel

open AlgebraicGeometry CategoryTheory Singularity.Curves

namespace Resolution

universe u

/-- Resolving a proper birational modification resolves its target. -/
theorem compose_model {X Y Z S : Scheme.{u}} (sX : X ⟶ S) (π : Y ⟶ X) [IsProper π]
    (hπ : Scheme.BirationalOver π (𝟙 X)) (f : Z ⟶ Y) [IsProper f] [IsIntegral Z]
    [Smooth (f ≫ π ≫ sX)] (hf : Scheme.BirationalOver f (𝟙 Y)) :
    ∃ (W : Scheme.{u}) (g : W ⟶ X), IsIntegral W ∧ IsProper g ∧ Smooth (g ≫ sX) ∧
      Scheme.BirationalOver g (𝟙 X) := by
  refine ⟨Z, f ≫ π, inferInstance, inferInstance, by simpa only [Category.assoc] using
    (inferInstance : Smooth (f ≫ π ≫ sX)), ?_⟩
  apply Scheme.BirationalOver.trans (sY := π) _ hπ
  obtain ⟨e, he⟩ := hf
  refine ⟨e, ?_⟩
  simpa only [Scheme.PartialIso.IsOver, Category.assoc, Category.id_comp] using
    congrArg (· ≫ π) he

/-- It suffices to resolve normal integral varieties of dimension two or three.
Normalization is finite and birational and does not increase dimension. -/
theorem of_normal_dim_two_or_three (k : Type u) [Field k] [PerfectField k]
    (resolve : ∀ {N : Scheme.{u}} (s : N ⟶ Spec (.of k)) [IsIntegral N]
      [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s],
      (∀ y : N, IsIntegrallyClosed (N.presheaf.stalk y)) →
      1 < topologicalKrullDim N → topologicalKrullDim N ≤ 3 →
      ∃ (Y : Scheme.{u}) (g : Y ⟶ N), IsIntegral Y ∧ IsProper g ∧ Smooth (g ≫ s) ∧
        Scheme.BirationalOver g (𝟙 N))
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX]
    [QuasiCompact sX] [IsSeparated sX] (hdim : topologicalKrullDim X ≤ 3) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsIntegral Y ∧ IsProper π ∧ Smooth (π ≫ sX) ∧
      Scheme.BirationalOver π (𝟙 X) := by
  let ν := normalizationHom X
  let N := (genericHom X).normalization
  have : IsFinite ν := isFinite_normalizationHom X sX
  have hN : topologicalKrullDim N ≤ 3 := (dim_le_of_locallyQuasiFinite ν).trans hdim
  have H := normalization_birational sX
  by_cases h : topologicalKrullDim N ≤ 1
  · obtain ⟨Y, g, hi, hp, hs, hb⟩ := curveModel k (ν ≫ sX) h
    exact compose_model sX ν H g hb
  · obtain ⟨Y, g, hi, hp, hs, hb⟩ := resolve (ν ≫ sX) normalization_normal (lt_of_not_ge h) hN
    exact compose_model sX ν H g hb

end Resolution
