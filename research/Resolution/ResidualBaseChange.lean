/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
import Hironaka.Scheme.BlowUp.Descent
import Hironaka.Scheme.BlowUp.FlatColon
import Hironaka.Scheme.IdealSheaf.StalkLe
import research.Resolution.PointBlowupStalk

/-! Pullback of the residual ideal from a point blowup to the blowup
of its local ring. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Scheme.IdealSheafData
universe u

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}}

/-- Extending an ideal from the coefficient ring is pullback of its
associated ideal sheaf on the spectrum. -/
theorem extendedBaseIdeal_eq_comap (p : X ⟶ Spec (.of A)) (M : Ideal A) :
    extendedBaseIdeal p M = (specIdealSheaf M).comap p := by
  apply Scheme.IdealSheafData.ext
  funext W
  rw [ideal_comap_specIdealSheaf]
  change ((M.map (baseToGlobal p)).map (sectionRes (le_top : W.val ≤ ⊤))) = M.map (sectionsHom p W.val)
  rw [Ideal.map_map]
  rfl

/-- Pullback along a morphism inducing isomorphisms on stalks commutes
with taking the ideal quotient on locally Noetherian schemes. -/
theorem colon_comap_of_stalk_iso [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : Y ⟶ X)
    (iso : ∀ y, IsIso (f.stalkMap y)) (D E : X.IdealSheafData) :
    (D.colon E).comap f = (D.comap f).colon (E.comap f) := by
  apply ext_stalkIdeal
  intro y
  rw [stalkIdeal_comap,stalkIdeal_colon_of_isLocallyNoetherian,stalkIdeal_colon_of_isLocallyNoetherian,
    stalkIdeal_comap,stalkIdeal_comap]
  exact colon_map_equiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv _ _

/-- The global residual ideal at exponent d on the blowup of a reduced
closed point. -/
abbrev pointResidualIdeal (x : X) (closed : IsClosed {x}) (I : X.IdealSheafData) (d : ℕ) :=
  let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
  let π := blowUpπ C
  (I.comap π).colon ((C^d).comap π)

/-- Pulling a global ideal through the point-blowup square extends its
stalk at the center to the actual local blowup. -/
theorem point_blowup_comap_square {x : X} {closed : IsClosed {x}}
    (I : X.IdealSheafData) :
    let A := X.presheaf.stalk x
    let m := maximalIdeal A
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    ∀ (φ : affineBlowup m ⟶ blowUp C),
      IsPullback φ (affineBlowupMap m) (blowUpπ C) (X.fromSpecStalk x) →
        (I.comap (blowUpπ C)).comap φ = extendedBaseIdeal (affineBlowupMap m) (I.stalkIdeal x) := by
  intro A m C φ H
  rw [← Scheme.IdealSheafData.comap_comp, H.w, Scheme.IdealSheafData.comap_comp,
    comap_fromSpecStalk_eq_specIdealSheaf,extendedBaseIdeal_eq_comap]

/-- Pullback identifies the global weak transform with the local one on
the point-blowup square; the exponent is arbitrary. -/
theorem point_residual_comap_square [IsLocallyNoetherian X] (x : X) (closed : IsClosed {x})
    (I : X.IdealSheafData) (d : ℕ) :
    let A := X.presheaf.stalk x
    let m := maximalIdeal A
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    ∀ (φ : affineBlowup m ⟶ blowUp C),
      IsPullback φ (affineBlowupMap m) (blowUpπ C) (X.fromSpecStalk x) →
      (pointResidualIdeal x closed I d).comap φ = residualIdealSheaf (affineBlowupMap m) (I.stalkIdeal x) (m^d) := by
  intro A m C φ H
  have : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))
  have : IsProper (affineBlowupMap m) := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have := LocallyOfFiniteType.isLocallyNoetherian (affineBlowupMap m)
  have := blowUp.isProper_π C
  have := LocallyOfFiniteType.isLocallyNoetherian (blowUpπ C)
  unfold pointResidualIdeal residualIdealSheaf
  rw [colon_comap_of_stalk_iso φ (isIso_stalkMap_of_isPullback_fromSpecStalk H),
    point_blowup_comap_square (x := x) (closed := closed) I φ H,
    point_blowup_comap_square (x := x) (closed := closed) (C^d) φ H,stalkIdeal_pow,point_ideal_stalk]

end Resolution.Lipman
