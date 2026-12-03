import research.Resolution.AffineBlowupFlatBaseChange
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.TensorProduct.Maps

/-! Extension of the coefficient field on an affine blowup chart. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry
open scoped TensorProduct

/-- Extending scalars on a blowup chart gives the chart over the extended
ring. The equivalence specifies both the blowup functions and the constants
from the extension field. -/
theorem affine_chart_coefficient_extension (k K A S : Type*) [Field k] [Field K]
    [Algebra k K] [CommRing A] [CommRing S] [Algebra k A] [Algebra A S]
    (e : (A ⊗[k] K) ≃ₐ[A] S) (I : Ideal A) (a : A) :
    let D := affineBlowUpAlgebra I a
    letI : Algebra k D := ((algebraMap A D).comp (algebraMap k A)).toAlgebra
    let D' := affineBlowUpAlgebra (I.map (algebraMap A S)) (algebraMap A S a)
    ∃ E : (D ⊗[k] K) ≃+* D', ∀ (z : D) (c : K), E (z ⊗ₜ[k] c) =
      algebraMap S D' (e (1 ⊗ₜ[k] c)) * affineBlowUpAlgebra.baseChangeHom S a I z := by
  let D := affineBlowUpAlgebra I a
  let : Algebra k D := ((algebraMap A D).comp (algebraMap k A)).toAlgebra
  let : IsScalarTower k A D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module.Flat A S := Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  let α := (Algebra.TensorProduct.cancelBaseChange k A A D K).symm
  let β := Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[A] D) e
  let γ := Algebra.TensorProduct.comm A D S
  let δ := AlgEquiv.ofBijective (affineBlowUpAlgebra.tensorHom S a I)
    (affineBlowUpAlgebra.tensorHom_bijective_of_flat S a I)
  refine ⟨α.toRingEquiv.trans (β.toRingEquiv.trans (γ.toRingEquiv.trans δ.toRingEquiv)), ?_⟩
  intro z c
  change δ (γ (β (α (z ⊗ₜ[k] c)))) = _
  rw [show α (z ⊗ₜ[k] c) = z ⊗ₜ[A] (1 ⊗ₜ[k] c) from
    Algebra.TensorProduct.cancelBaseChange_symm_tmul ..]
  exact affineBlowUpAlgebra.tensorHom_tmul S a I (e (1 ⊗ₜ[k] c)) z

end Resolution.Lipman
