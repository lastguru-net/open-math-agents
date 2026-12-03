import FormalConjectures.Wikipedia.ResolutionOfSingularities
import research.Resolution.OrdinaryDoublePoint
import research.Resolution.PointBlowupCohomology
import research.Resolution.Cases.RegularModel

/-! The upstream resolution predicate for an integral variety regular away
from a single closed point with smooth projective quadratic tangent cone. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry IsLocalRing MvPowerSeries CategoryTheory TopologicalSpace Scheme.IdealSheafData
open Lipman Lipman.FormalPointChart
universe u

/-- An integral variety over a perfect field with at most one ordinary
surface double point admits a proper smooth birational model. The completed
equation at the closed point may have a different (perfect) coefficient field. -/
theorem hasResolution_of_ordinary_double_point (k : Type u) [Field k] [PerfectField k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX]
    (x : X) (closed : IsClosed {x}) (away : ∀ y : X, y ≠ x → IsRegularLocalRing (X.presheaf.stalk y))
    (K : Type u) [Field K] [PerfectField K] (F : Series K) (q : TernaryConicCoefficients K)
    (e : AdicCompletion (R := X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x) ≃+* Surface K F)
    (initial : truncTotal 3 F = q.equation) (smooth : q.form.radical = ⊥) : Scheme.HasResolution sX := by
  let := LocallyOfFiniteType.isLocallyNoetherian sX
  by_cases generic : genericPoint X = x
  · have regular : IsRegular X := ⟨fun y => by
      by_cases hy : y = x
      · rw [← generic] at hy
        subst y
        change IsRegularLocalRing X.functionField
        infer_instance
      · exact away y hy⟩
    let := (Scheme.smooth_iff_isRegular sX).mpr regular
    exact Scheme.hasResolution_of_smooth sX
  let I := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
  have dense : Dense (I.support.compl : Set X) := by
    apply IsOpen.dense I.support.compl.isOpen
    refine ⟨genericPoint X,?_⟩
    rw [Closeds.coe_compl,coe_support_vanishingIdeal]
    exact generic
  obtain ⟨integ,bir⟩ := integral_blowup_of_dense_complement I dense
  have prop := blowUp.isProper_π I
  have reg : IsRegular (blowUp I) :=
    ⟨regular_global_blowup_of_ordinary_double_point x closed away K F q e initial smooth⟩
  exact ⟨_,blowUpπ I,integ,prop,(Scheme.smooth_iff_isRegular (blowUpπ I ≫ sX)).mpr reg,bir⟩

end Resolution
