import research.Resolution.HomeomorphismCohomology
import research.Resolution.ExceptionalLayerSections

/-! The associated graded sheaves of the exceptional ideal on the underlying
exceptional divisor, including their global sections and first cohomology. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace IsLocalRing
  Scheme.IdealSheafData
universe u

variable {X : Scheme.{u}} {A : Type u} [CommRing A] (p : X ⟶ Spec (.of A)) (I : Ideal A)

/-- The d-th thickening of the closed fiber defined by the extended ideal. -/
abbrev thickening (d : ℕ) := (extendedBaseIdeal p (I^d)).subscheme

/-- Identify the underlying space of the divisor with that of its thickening. -/
def thickeningTopIso (n : ℕ) : TopCat.of (thickening p I 1) ≅ TopCat.of (thickening p I (n+1)) :=
  let le : 1 ≤ n+1 := Nat.succ_le_succ (Nat.zero_le n)
  let i := inclusion (extendedBaseIdeal_mono p (Ideal.pow_le_pow_right (I := I) le))
  TopCat.isoOfHomeo ((thickening_inclusion_isHomeomorph p I le one_ne_zero).homeomorph i)

/-- The order-n ideal on the (n+1)-st thickening, with base coefficients. -/
def exceptionalLayerModule (n : ℕ) : moduleSheaf (thickening p I (n+1)) A :=
  let J := extendedBaseIdeal p (I^(n+1))
  let j := inclusion (extendedBaseIdeal_mono p (Ideal.pow_le_pow_right (I := I) (Nat.le_succ n)))
  kernel (modulePullback j (globalCoefficient J.subscheme (J.subschemeι.appTop.hom.comp (baseToGlobal p))))

/-- The order-n functions modulo order n+1, regarded as a sheaf on the
underlying divisor. The coefficient ring acts by pullback from the base. -/
def exceptionalGradedSheaf (n : ℕ) : moduleSheaf (thickening p I 1) A :=
  (pushModulesOfContinuous (X := thickening p I (n+1)) (Y := thickening p I 1)
    (thickeningTopIso p I n).symm.hom A).obj (exceptionalLayerModule p I n)

private theorem graded_H1_zero_of_layer (n : ℕ)
    (van : ∀ z : firstCohomology (thickening p I (n+1)) A (exceptionalLayerModule p I n), z = 0) :
    ∀ z : firstCohomology (thickening p I 1) A (exceptionalGradedSheaf p I n), z = 0 :=
  homeomorphism_H1_zero (X := thickening p I (n+1)) (Y := thickening p I 1) (thickeningTopIso p I n).symm
    (exceptionalLayerModule p I n) van

/-- The order-n graded sheaf inherits the vanishing for the inclusion
of thickenings, specialized to the canonical coefficients from the base. -/
private theorem graded_H1_zero_of_restriction (n : ℕ)
    (van : let E := (extendedBaseIdeal p (I^(n+1))).subscheme
      let j := inclusion (extendedBaseIdeal_mono p (Ideal.pow_le_pow_right (I := I) (Nat.le_succ n)))
      ∀ a : A →+* Γ(E,⊤), ∀ z : firstCohomology E A (kernel (modulePullback j (globalCoefficient E a))), z = 0) :
    ∀ z : firstCohomology (thickening p I 1) A (exceptionalGradedSheaf p I n), z = 0 :=
  graded_H1_zero_of_layer p I n (van ((extendedBaseIdeal p (I^(n+1))).subschemeι.appTop.hom.comp (baseToGlobal p)))

variable [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A] [IsNoetherianRing A]

/-- Every graded sheaf on the exceptional divisor of a rational point blowup
has vanishing first cohomology. -/
theorem exceptional_graded_sheaf_H1 (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A) (n : ℕ) :
    let m := maximalIdeal A
    let π := affineBlowupMap m
    ∀ z : firstCohomology (thickening π m 1) A (exceptionalGradedSheaf π m n), z = 0 := by
  exact graded_H1_zero_of_restriction (affineBlowupMap (maximalIdeal A)) (maximalIdeal A) n
    (exceptional_layer_H1_zero (A := A) (B := A) k dim rat (Nat.le_succ n))

/-- Global sections of the graded sheaves on the exceptional divisor recover
the graded pieces of the maximal ideal as modules over the local ring. -/
theorem exceptional_graded_sheaf_sections (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A) (n : ℕ) :
    let m := maximalIdeal A
    let π := affineBlowupMap m
    let E := thickening π m 1
    let L : Ideal (A ⧸ m^(n+1)) := (m^n).map (Ideal.Quotient.mk _)
    Nonempty ((exceptionalGradedSheaf π m n).obj.obj (op (⊤ : E.Opens)) ≃ₗ[A] ↥L) := by
  exact exceptional_layer_sections k dim rat n

end Resolution.Lipman
