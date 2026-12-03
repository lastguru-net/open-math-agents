import research.Resolution.NormalityDescent
import research.Resolution.FormalCoordinateCharts
import research.Resolution.RegularLocalNormality
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Test the normality of a blowup chart on the completed local rings at
closed singular points over the center. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry IsLocalRing

private theorem normal_localization_on_basicOpen {D : Type*} [CommRing D] [IsDomain D] (t : D)
    (S : Type*) [CommRing S] [IsDomain S] [Algebra D S] [IsLocalization.Away t S] [IsIntegrallyClosed S]
    (p : Ideal D) [p.IsPrime] (openAt : t ∉ p) :
    IsIntegrallyClosed (Localization.AtPrime p) := by
  let M := Submonoid.powers t
  let N := p.primeCompl
  let T := Localization.AtPrime p
  have le : M ≤ N := Submonoid.powers_le.mpr openAt
  let := IsLocalization.localizationAlgebraOfSubmonoidLe S T M N le
  let := IsLocalization.localization_isScalarTower_of_submonoid_le S T M N le
  let := IsLocalization.isLocalization_of_submonoid_le S T M N le
  have nd : N.map (algebraMap D S) ≤ nonZeroDivisors S := by
    rintro x ⟨y,hy,rfl⟩
    apply mem_nonZeroDivisors_of_ne_zero
    intro zero
    have h : M ≤ nonZeroDivisors D := le.trans p.primeCompl_le_nonZeroDivisors
    exact hy ((IsLocalization.injective S h (zero.trans (map_zero _).symm)).symm ▸ p.zero_mem)
  exact isIntegrallyClosed_of_isLocalization T _ nd

/-- Over a normal domain, analytic normality at the closed singular points
of a blowup chart over its center suffices for the entire chart to be normal.
Only the affine chart is assumed Noetherian. -/
theorem normal_chart_of_analytic_normality_on_fiber {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (I : Ideal A) (a : A) (na : a ≠ 0) [IsNoetherianRing (affineBlowUpAlgebra I a)]
    (analytic : ∀ (p : Ideal (affineBlowUpAlgebra I a)) [p.IsMaximal],
      algebraMap A (affineBlowUpAlgebra I a) a ∈ p → ¬ IsRegularLocalRing (Localization.AtPrime p) →
      let L := Localization.AtPrime p
      IsDomain (AdicCompletion (R := L) (maximalIdeal L) L) ∧ IsIntegrallyClosed (AdicCompletion (R := L) (maximalIdeal L) L)) :
    IsDomain (affineBlowUpAlgebra I a) ∧ IsIntegrallyClosed (affineBlowUpAlgebra I a) := by
  let D := affineBlowUpAlgebra I a
  let S := Localization.Away a
  have nz := Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero na)
  let : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors _ nz
  let : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization S _ nz
  let : IsDomain D := Subtype.val_injective.isDomain (algebraMap D S)
  let t : D := algebraMap A D a
  let : IsLocalization.Away t S := affineBlowUpAlgebra.isLocalization_away
  refine ⟨inferInstance,IsIntegrallyClosed.of_localization_maximal ?_⟩
  intro p _ hp
  by_cases through : t ∈ p
  · by_cases reg : IsRegularLocalRing (Localization.AtPrime p)
    · exact Singularity.Algebra.isIntegrallyClosed_of_isRegularLocalRing _
    · obtain ⟨domain,norm⟩ := @analytic p hp through reg
      let L := Localization.AtPrime p
      let : IsNoetherianRing L := IsLocalization.isNoetherianRing p.primeCompl L inferInstance
      exact (normal_of_completed_local_ring L).2
  · exact normal_localization_on_basicOpen t S p through

end Resolution.Lipman
