import research.Resolution.Cases.RegularBlowup
import Hironaka.Resolution.Algebraic.Hir64.MainTheoremI

open AlgebraicGeometry CategoryTheory

namespace Resolution

universe u

/-- Hironaka's weak form gives an integral smooth resolution over a field of
characteristic zero, with LeftToSolve's relative birationality condition. -/
theorem characteristicZeroModel (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX] : ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsIntegral Y ∧ IsProper π ∧
      Smooth (π ≫ sX) ∧ Scheme.BirationalOver π (𝟙 X) := by
  let Xk : AlgScheme k := MorphismProperty.Over.mk ⊤ sX ⟨inferInstance, inferInstance⟩
  have : IsIntegral Xk.left := ‹IsIntegral X›
  obtain ⟨D, hdense, _, hreg⟩ : ∃ D : X.IdealSheafData, Dense (D.support.compl : Set X) ∧
      IsIso (D.blowUpπ ∣_ D.support.compl) ∧ IsRegular D.blowUp :=
    exists_dense_isIso_restrict_isRegular_blowUp Xk
  exact ⟨D.blowUp, D.blowUpπ, @of_regular_blowUp k _ _ X sX _ _ D hdense hreg⟩

end Resolution
