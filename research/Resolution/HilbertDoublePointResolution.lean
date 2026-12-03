import research.Resolution.HilbertDoublePoint
import research.Resolution.QuadraticKernelFromTwoJets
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

/-- On a normal algebraic surface, the two smallest nontrivial
infinitesimal neighborhoods already suffice to detect a formal double
point. This includes double tangent lines in characteristic two. -/
theorem Lipman.formal_double_point_of_two_lengths (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A] (p : ℕ) [Fact p.Prime] [CharP A p]
    [PerfectField (ResidueField A)] (fin : (frobenius A p).Finite) (dim : ringKrullDim A = 2)
    (four : Module.length A (A ⧸ (maximalIdeal A)^2) = 4) (small : Module.length A (A ⧸ (maximalIdeal A)^3) < 10) :
    let B := AdicCompletion (maximalIdeal A) A
    ∃ (K : Type u) (_ : Field K) (_ : PerfectField K) (F : FormalPointChart.Series K)
      (q : TernaryConicCoefficients K), Nonempty (B ≃+* FormalPointChart.Surface K F) ∧
      MvPowerSeries.truncTotal 3 F = q.equation ∧ planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by
  let B := AdicCompletion (maximalIdeal A) A
  let := isNoetherianRing_adicCompletion (maximalIdeal A)
  have : IsDomain B := (normal_surface_completion_of_finite_frobenius A p fin dim).1
  obtain ⟨K,_,_,_,f,onto,coeff⟩ := complete_three_parameter_jets A p four
  have dimension : ringKrullDim B = 2 := (FormalPointChart.ringKrullDim_adicCompletion A).trans dim
  obtain ⟨F,ord,ker⟩ := quadratic_kernel_of_two_jets dimension f onto
    (by exact_mod_cast (coeff 2).trans four) (by exact_mod_cast (coeff 3).trans_lt small)
  exact ⟨K,inferInstance,inferInstance,F,formal_conic_of_quadratic_kernel f onto F ord ker⟩

/-- A normal rational surface admits a resolution if the quotients by the
square and cube of the maximal ideal at each singular point have lengths
four and at most nine, respectively. -/
theorem hasResolution_of_rational_surface_two_lengths (k : Type u) [Field k] [PerfectField k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s] (dim : topologicalKrullDim X ≤ 2)
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (points : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) →
      let A := X.presheaf.stalk x
      Lipman.NormalModelH1Vanishes A ∧ Module.length A (A ⧸ (maximalIdeal A)^2) = 4 ∧
        Module.length A (A ⧸ (maximalIdeal A)^3) < 10) : Scheme.HasResolution s := by
  let := LocallyOfFiniteType.isLocallyNoetherian s
  apply hasResolution_of_algebraic_rational_double_points_charP k p s
  intro x sing
  let A := X.presheaf.stalk x
  have closed := (finite_closed_singular_locus_of_normal_surface k s normal dim).2 x sing
  have : PerfectField (ResidueField A) := perfect_residue_of_closed_point k s x closed
  obtain ⟨g,hg⟩ := exists_essFiniteType_stalk_map k s x
  let := g.toAlgebra
  have : Algebra.EssFiniteType k A := hg
  have : CharP A p := charP_of_injective_ringHom g.injective p
  have : IsIntegrallyClosed A := normal x
  have dx := ringKrullDim_singular_stalk_of_normal_surface dim x (normal x) sing
  obtain ⟨rat,four,small⟩ := points x sing
  exact ⟨normal x,rat,Lipman.formal_double_point_of_two_lengths A p
    (Lipman.finite_frobenius_of_essFiniteType k A p) dx four small⟩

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
  apply hasResolution_of_rational_surface_two_lengths k p s dim normal
  intro x sing
  obtain ⟨rat,len⟩ := points x sing
  exact ⟨rat,(len 2).trans (by decide),(len 3).trans_lt (by decide)⟩

end Resolution
