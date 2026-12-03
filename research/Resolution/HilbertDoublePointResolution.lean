import research.Resolution.HilbertDoublePoint
import research.Resolution.PositiveSurfaceAnalyticNormality
import research.Resolution.NormalSingularLocus
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Resolution for rational surface singularities with the Hilbert function
of a double point. The hypotheses are expressed in the algebraic stalks. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u

private theorem perfect_residue_of_closed_point (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (x : X) (closed : IsClosed {x}) :
    PerfectField (ResidueField (X.presheaf.stalk x)) := by
  let K := X.residueField x
  have := isClosed_singleton_iff_isClosedImmersion.mp closed
  let g := X.fromSpecResidueField x ≫ s
  have fin : IsFinite g := (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace (f := g)).mpr inferInstance
  obtain ⟨f,eq⟩ := Spec.map_surjective g
  have h := (IsFinite.SpecMap_iff f).mp (eq ▸ fin)
  let := f.hom.toAlgebra
  have : Module.Finite k K := h
  exact Algebra.IsAlgebraic.perfectField k (L := K)

/-- A normal surface over a perfect field of prime characteristic has a
resolution if every singular stalk is rational and its quotients by the
n-th powers of its maximal ideal have lengths n². -/
theorem hasResolution_of_rational_surface_square_lengths (k : Type u) [Field k] [PerfectField k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s] (dim : topologicalKrullDim X ≤ 2)
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (points : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) →
      let A := X.presheaf.stalk x
      Lipman.NormalModelH1Vanishes A ∧ ∀ n : ℕ, Module.length A (A ⧸ (maximalIdeal A)^n) = (n : ℕ∞)^2) :
    Scheme.HasResolution s := by
  let := LocallyOfFiniteType.isLocallyNoetherian s
  apply hasResolution_of_algebraic_rational_double_points_charP k p s
  intro x sing
  let A := X.presheaf.stalk x
  have closed := (finite_closed_singular_locus_of_normal_surface k s normal dim).2 x sing
  have : PerfectField (ResidueField A) := perfect_residue_of_closed_point k s x closed
  let g : k →+* A := (X.presheaf.germ ⊤ x trivial).hom.comp (Lipman.baseToGlobal s)
  have : CharP A p := charP_of_injective_ringHom g.injective p
  obtain ⟨rat,hilb⟩ := points x sing
  exact ⟨normal x,rat,Lipman.formal_double_point_of_square_lengths A p hilb⟩

end Resolution
