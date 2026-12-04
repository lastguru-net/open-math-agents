import research.Resolution.ScaledCoverNormality
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Integral

/-! Localizing a normal monic cover at a base prime preserves normality
for the actual equation over the localized coefficient ring. -/
noncomputable section
namespace Resolution
open Polynomial
open scoped TensorProduct

/-- Adjoining a root over a new base is tensoring the original monic
algebra with that base. This form uses the usual coefficient map. -/
def adjoinRoot_base_equiv {R L : Type*} [CommRing R] [CommRing L] [Algebra R L] (G : R[X]) :
    L ⊗[R] AdjoinRoot G ≃+* AdjoinRoot (G.map (algebraMap R L)) := by
  let i := (Algebra.TensorProduct.includeRight : R →ₐ[R] L ⊗[R] R).toRingHom
  let e := (Algebra.TensorProduct.rid R L L).toRingEquiv
  have cmp : e.toRingHom.comp i=algebraMap R L := by
    ext1 x
    change x • (1:L) = _
    rw [Algebra.smul_def,mul_one]
  have eq : (G.map i).map e.toRingHom=G.map (algebraMap R L) := by rw [Polynomial.map_map,cmp]
  exact (AdjoinRoot.tensorAlgEquiv (R := R) (T := L) G (G.map i) rfl).toRingEquiv.trans
    (AdjoinRoot.mapRingEquiv e _ _ (eq ▸ Associated.refl _))

/-- Normality of the localized equation follows directly from normality
of the original cover and injectivity of its base coefficient map. -/
theorem normal_adjoinRoot_localize {R : Type*} [CommRing R] [IsDomain R]
    (G : R[X]) (inj : Function.Injective (AdjoinRoot.of G)) (P : Ideal R) [P.IsPrime]
    [IsDomain (AdjoinRoot G)] [IsIntegrallyClosed (AdjoinRoot G)] :
    let L := Localization.AtPrime P
    IsDomain (AdjoinRoot (G.map (algebraMap R L))) ∧ IsIntegrallyClosed (AdjoinRoot (G.map (algebraMap R L))) := by
  let L := Localization.AtPrime P
  let B := AdjoinRoot G
  let D := L ⊗[R] B
  let S := Algebra.algebraMapSubmonoid B P.primeCompl
  let : Algebra B D := Algebra.TensorProduct.rightAlgebra
  have safe : S ≤ nonZeroDivisors B := by
    rintro _ ⟨x,h,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (fun eq => h ((inj (eq.trans (map_zero (AdjoinRoot.of G)).symm)) ▸ P.zero_mem))
  let : IsDomain D := IsLocalization.isDomain_of_le_nonZeroDivisors D safe
  let : IsIntegrallyClosed D := isIntegrallyClosed_of_isLocalization D S safe
  let E := adjoinRoot_base_equiv (L := L) G
  exact ⟨E.symm.injective.isDomain E.symm.toRingHom, IsIntegrallyClosed.of_equiv E⟩

end Resolution
