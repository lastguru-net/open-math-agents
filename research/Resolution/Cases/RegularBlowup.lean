import research.Resolution.Cases.RegularModel
import Hironaka.Scheme.BlowUp.Transform.StrictTransform
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Hironaka.Scheme.BlowUp.Glue.BlowUp

open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData

namespace Resolution

universe u

/-- An invertible ideal cuts out a closed set with dense complement. -/
theorem dense_compl_support_of_invertible {X : Scheme.{u}} [IsLocallyNoetherian X]
    {I : X.IdealSheafData} (h : I.IsInvertible) : Dense (I.support.compl : Set X) := by
  have heq := coe_support_saturate (⊥ : X.IdealSheafData) I
  rw [saturate_bot_of_isInvertible h, support_bot, Closeds.coe_top, ← Set.compl_eq_univ_sdiff] at heq
  exact dense_iff_closure_eq.mpr heq.symm

/-- A blow-up with regular source and center disjoint from a dense open yields
exactly the proper smooth birational model required in the target. -/
theorem of_regular_blowUp (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX] [IsIntegral X]
    (D : X.IdealSheafData) (hdense : Dense (D.support.compl : Set X)) [IsRegular D.blowUp] :
    IsIntegral D.blowUp ∧ IsProper D.blowUpπ ∧ Smooth (D.blowUpπ ≫ sX) ∧
      Scheme.BirationalOver D.blowUpπ (𝟙 X) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have := blowUp.isProper_π D
  have : IsLocallyNoetherian D.blowUp := LocallyOfFiniteType.isLocallyNoetherian D.blowUpπ
  have := blowUp.isIso_π_restrict_compl_support D
  apply of_regular_model k sX D.blowUpπ D.support.compl hdense
  have h := dense_compl_support_of_invertible (blowUp.isInvertible_comap_π D)
  change Dense ((↑(D.comap D.blowUpπ).support : Set D.blowUp)ᶜ) at h
  change Dense (D.blowUpπ ⁻¹' (D.support : Set X)ᶜ)
  simpa only [support_comap, Closeds.coe_preimage, Set.preimage_compl] using h

end Resolution
