import research.Resolution.Cases.TargetCases
import research.Resolution.NormalSingularLocus

/-! Integral subvarieties contained in the singular locus of a normal
threefold admit proper smooth birational models over the base field. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory Topology
universe u

/-- Every integral locally closed subvariety of the singular locus of a
normal threefold has a resolution over its perfect ground field. -/
theorem hasResolution_of_singular_subvariety_of_normal_threefold
    (k : Type u) [Field k] [PerfectField k] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsIntegral X]
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (dim : topologicalKrullDim X ≤ 3)
    (i : Y ⟶ X) [IsImmersion i] [IsIntegral Y]
    (singular : ∀ y : Y, ¬ IsRegularLocalRing (X.presheaf.stalk (i y))) : Scheme.HasResolution (i ≫ s) := by
  let Z := {x : X // ¬ IsRegularLocalRing (X.presheaf.stalk x)}
  let f : Y → Z := fun y => ⟨i y, singular y⟩
  have emb : IsInducing f := (IsInducing.of_comp_iff IsInducing.subtypeVal).mp i.isEmbedding.isInducing
  apply hasResolution_dim_le_one k
  exact emb.topologicalKrullDim_le.trans (singular_locus_dim_of_normal k s normal 1 (dim.trans_eq (by decide)))

end Resolution
