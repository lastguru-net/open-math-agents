import research.Resolution.QuadraticPointNormalModels
import research.Resolution.GlobalFormalSurfaceResolution
import research.Resolution.RationalPointBlowup

/-! Termination for algebraic rational surface double points assuming analytic
normality of rational surface local rings essentially of finite type. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing MvPowerSeries FormalPointChart
universe u

variable (k : Type u) [Field k]

/-- Analytic normality for two-dimensional rational local rings over a fixed
field. The assumption concerns completions of individual algebraic rings. -/
def RationalSurfaceAnalyticNormality : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra k A] [Algebra.EssFiniteType k A],
    ringKrullDim A = 2 → NormalModelH1Vanishes A →
      IsDomain (AdicCompletion (maximalIdeal A) A) ∧ IsIntegrallyClosed (AdicCompletion (maximalIdeal A) A)

private def rationalAlgebraicModels (K : Type u) [Field K] : Set (Series K) :=
  {F | ∃ (A : Type u) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A)
    (_ : IsDomain A) (_ : IsIntegrallyClosed A) (_ : Algebra k A) (_ : Algebra.EssFiniteType k A),
    ringKrullDim A = 2 ∧ NormalModelH1Vanishes A ∧ Nonempty (AdicCompletion (maximalIdeal A) A ≃+* Surface K F)}

private theorem algebraic_blowup_stalk (A : Type u) [CommRing A] [IsNoetherianRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] (I : Ideal A) (p : affineBlowUp I) :
    let L := (affineBlowUp I).presheaf.stalk p
    ∃ (g : k →+* L), g.EssFiniteType := by
  obtain ⟨a,mem⟩ := affineBlowUp.exists_mem_opensRange_chart I p
  obtain ⟨z,rfl⟩ := Scheme.Hom.mem_opensRange.mp mem
  let D : Type u := affineBlowUpAlgebra I a
  change PrimeSpectrum D at z
  let M := Localization.AtPrime z.asIdeal
  let E := (openChartStalk (affineBlowUp.chart I a) z).symm
  let : Algebra.FiniteType A D := Subalgebra.fg_iff_finiteType.mp (affineBlowUpAlgebra_fg (IsNoetherian.noetherian I) a)
  have f : (algebraMap k A).EssFiniteType := RingHom.essFiniteType_algebraMap.mpr inferInstance
  have g : (algebraMap A D).EssFiniteType := RingHom.essFiniteType_algebraMap.mpr inferInstance
  have h : (algebraMap D M).EssFiniteType :=
    RingHom.essFiniteType_algebraMap.mpr (Algebra.EssFiniteType.of_isLocalization D M z.asIdeal.primeCompl)
  exact ⟨_,((f.comp g).comp h).comp ((RingHom.FiniteType.of_surjective _ E.surjective).essFiniteType)⟩

/-- Rational cohomology and analytic normality give a finite bound on all
successive point blowups of an algebraic rational surface double point.
Normality of each later blowup is deduced from rationality. -/
theorem finite_depth_of_algebraic_rational_double_point (analytic : RationalSurfaceAnalyticNormality k)
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra k A] [Algebra.EssFiniteType k A] (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A)
    (K : Type u) [Field K] [PerfectField K] (F : Series K) (e : AdicCompletion (maximalIdeal A) A ≃+* Surface K F)
    (q : TernaryConicCoefficients K) (jet : truncTotal 3 F = q.equation)
    (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) : ∃ n, RegularFormalFibers n K F := by
  apply regular_fibers_of_normal_quadratic_models (rationalAlgebraicModels k) _ _ K F _ q jet nz
  · intro K' field perf H h
    obtain ⟨B,_,_,_,_,_,_,_,dimB,ratB,⟨E⟩⟩ := h
    obtain ⟨domain,normal⟩ := analytic B dimB ratB
    exact ⟨E.symm.injective.isDomain E.symm.toRingHom,IsIntegrallyClosed.of_equiv E⟩
  · intro K' field perf H h p hp L K'' field' perf' G iso
    obtain ⟨B,_,_,_,_,_,_,_,dimB,ratB,⟨E⟩⟩ := h
    obtain ⟨z,_,sz,⟨C⟩⟩ := algebraic_point_of_singular_formal_fiber B K' H E p hp
    let T := (affineBlowUp (maximalIdeal B)).presheaf.stalk z
    let D := C.trans iso.some
    have facts := rational_surface_blowup k dimB ratB
    rw [affine_blowup_scheme_eq] at facts
    obtain ⟨normal,ratT⟩ := facts z
    have ne : maximalIdeal B ≠ ⊥ := fun h =>
      (by decide : (0 : WithBot ℕ∞) ≠ 2) ((ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr h)).symm.trans dimB)
    obtain ⟨t,mt,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    have intg := Resolution.affineBlowup_integral (maximalIdeal B) ⟨t,mt⟩ nt
    rw [affine_blowup_scheme_eq] at intg
    let : IsIntegral (affineBlowUp (maximalIdeal B)) := intg
    let : IsNoetherianRing T := blowup_stalk_noetherian _ z
    obtain ⟨g,fg⟩ := algebraic_blowup_stalk k B (maximalIdeal B) z
    exact ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,normal,g.toAlgebra,fg,
      dimension_two_of_singular_formal_surface sz G D,ratT,⟨D⟩⟩
  · intro G iso
    exact ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      dim,rat,⟨e.trans iso.some⟩⟩

end Resolution.Lipman
