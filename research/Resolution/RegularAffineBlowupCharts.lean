import research.Resolution.PointBlowupStalk
import research.Resolution.Cases.RegularModel
import FormalConjectures.Wikipedia.ResolutionOfSingularities

/-! A finite ideal with regular affine charts on its blowup supplies a
proper, smooth, birational model over a perfect field. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
universe u

/-- A regular blowup of an integral affine variety is a resolution over
the original perfect field. -/
theorem hasResolution_of_regular_affine_blowup {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] (k : Type u) [Field k] [PerfectField k] (s : Spec (.of A) ⟶ Spec (.of k))
    [LocallyOfFiniteType s] (I : Ideal A) (ne : I ≠ ⊥) [IsRegular (affineBlowUp I)] : Scheme.HasResolution s := by
  obtain ⟨a,ma,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let π := affineBlowupMap I
  have := affineBlowup_integral I ⟨a,ma⟩ na
  have : IsProper π := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have bir := affineBlowup_birational I ⟨a,ma⟩ na
  obtain ⟨φ,H⟩ := (affineBlowUp.isBlowUp I).exists_isPullback_of_flat (𝟙 (Spec (.of A)))
    (π₁ := π) (by simpa using Lipman.affineBlowupMap_isBlowUp I)
  have := H.isIso_fst_of_isIso
  have regular : IsRegular (affineBlowup I) := ⟨fun z => by
    have : IsRegularLocalRing ((affineBlowUp I).presheaf.stalk (φ z)) := IsRegular.isRegularAt (φ z)
    exact IsRegularLocalRing.of_ringEquiv (asIso (φ.stalkMap z)).commRingCatIsoToRingEquiv⟩
  exact ⟨_,π,inferInstance,inferInstance,(Scheme.smooth_iff_isRegular (π ≫ s)).mpr regular,bir⟩

/-- It suffices to check the chart rings indexed by any generating set of
a nonzero ideal in an integral affine variety. -/
theorem hasResolution_of_regular_affine_blowup_charts {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] (k : Type u) [Field k] [PerfectField k] (s : Spec (.of A) ⟶ Spec (.of k))
    [LocallyOfFiniteType s] (I : Ideal A) (ne : I ≠ ⊥) (T : Set A) (gen : Ideal.span T = I)
    (charts : ∀ a ∈ T, IsRegularRing (affineBlowUpAlgebra I a)) : Scheme.HasResolution s := by
  have reg (z : affineBlowUp I) : IsRegularLocalRing ((affineBlowUp I).presheaf.stalk z) := by
    obtain ⟨⟨b,hb⟩,y,rfl⟩ := affineBlowUp.exists_mem_opensRange_chart_of_span_eq I T gen z
    have := charts b hb
    let j := affineBlowUp.chart I ⟨b,gen ▸ Ideal.subset_span hb⟩
    exact IsRegularLocalRing.of_ringEquiv ((Spec.stalkIso (.of (affineBlowUpAlgebra I b)) y).commRingCatIsoToRingEquiv.symm.trans
      (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv.symm)
  have : IsRegular (affineBlowUp I) := ⟨reg⟩
  exact hasResolution_of_regular_affine_blowup k s I ne

end Resolution
