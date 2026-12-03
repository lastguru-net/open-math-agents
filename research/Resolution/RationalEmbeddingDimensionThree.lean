import research.Resolution.HilbertDoublePointResolution
import research.Resolution.TwoGeneratorJetLength
import research.Resolution.TwoLinearBlowupCharts

/-! Resolution of rational surface singularities of embedding dimension
three over an infinite perfect field of positive characteristic. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u

/-- A normal algebraic surface over an infinite perfect field of positive
characteristic admits a resolution if its singular local rings are rational
and their maximal ideals have three minimal generators. -/
theorem hasResolution_of_rational_surface_embedding_dimension_three (k : Type u) [Field k]
    [Infinite k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (dim : topologicalKrullDim X ≤ 2) (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (points : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) →
      let A := X.presheaf.stalk x
      Lipman.NormalModelH1Vanishes A ∧ (maximalIdeal A).spanFinrank = 3) : Scheme.HasResolution s := by
  let := LocallyOfFiniteType.isLocallyNoetherian s
  apply hasResolution_of_rational_surface_two_lengths k p s dim normal
  intro x sing
  let A := X.presheaf.stalk x
  obtain ⟨g,hg⟩ := exists_essFiniteType_stalk_map k s x
  let := g.toAlgebra
  have : Algebra.EssFiniteType k A := hg
  have : IsIntegrallyClosed A := normal x
  have dx := ringKrullDim_singular_stalk_of_normal_surface dim x (normal x) sing
  obtain ⟨rat,edim⟩ := points x sing
  obtain ⟨a,b,red⟩ := Lipman.exists_two_generator_rational_reduction k dx rat
  exact ⟨rat,(Lipman.square_jet_length A).trans (by rw [edim]; decide),
    Lipman.cube_jet_length_lt_ten edim a b (by simpa using red 1)⟩

end Resolution
