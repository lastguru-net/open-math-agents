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

private theorem essFiniteType_to_prime_stalk {D S : Type u} [CommRing D] [CommRing S]
    (q : Ideal D) [q.IsPrime] (E : Localization.AtPrime q ≃+* S) :
    (E.toRingHom.comp (algebraMap D (Localization.AtPrime q))).EssFiniteType := by
  apply RingHom.EssFiniteType.comp
  · rw [RingHom.essFiniteType_algebraMap]
    exact Algebra.EssFiniteType.of_isLocalization _ q.primeCompl
  · exact (RingHom.FiniteType.of_surjective E.toRingHom E.surjective).essFiniteType

private theorem algebraic_blowup_stalk (A : Type u) [CommRing A] [IsNoetherianRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] (I : Ideal A) (p : affineBlowUp I) :
    let L := (affineBlowUp I).presheaf.stalk p
    ∃ (g : k →+* L), g.EssFiniteType := by
  obtain ⟨a,mem⟩ := affineBlowUp.exists_mem_opensRange_chart I p
  obtain ⟨z,rfl⟩ := Scheme.Hom.mem_opensRange.mp mem
  let D : Type u := affineBlowUpAlgebra I a
  change PrimeSpectrum D at z
  let : z.asIdeal.IsPrime := z.isPrime
  let M := Localization.AtPrime z.asIdeal
  let E := (openChartStalk (affineBlowUp.chart I a) z).symm
  let : Algebra.FiniteType A D := (Subalgebra.fg_iff_finiteType _).mp (affineBlowUpAlgebra_fg (IsNoetherian.noetherian I) a)
  have f : (algebraMap k A).EssFiniteType := RingHom.essFiniteType_algebraMap.mpr inferInstance
  have g : (algebraMap A D).EssFiniteType := RingHom.essFiniteType_algebraMap.mpr inferInstance
  let t := E.toRingHom.comp (algebraMap D M)
  have last : t.EssFiniteType := essFiniteType_to_prime_stalk z.asIdeal E
  exact ⟨t.comp ((algebraMap A D).comp (algebraMap k A)),(f.comp g).comp last⟩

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

namespace Resolution
open AlgebraicGeometry CategoryTheory IsLocalRing MvPowerSeries
open Lipman Lipman.FormalPointChart
universe u

/-- The extra local data of an algebraic rational surface double point.
Analytic normality follows from the separate ground-field hypothesis. -/
def IsAlgebraicRationalDoublePoint (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  IsIntegrallyClosed A ∧ NormalModelH1Vanishes A ∧
  ∃ (K : Type u) (_ : Field K) (_ : PerfectField K) (F : Series K) (q : TernaryConicCoefficients K),
    Nonempty (AdicCompletion (maximalIdeal A) A ≃+* Surface K F) ∧ truncTotal 3 F = q.equation ∧
    planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0

/-- A stalk of a scheme locally of finite type over a field is essentially
of finite type over the ground field. -/
theorem exists_essFiniteType_stalk_map (k : Type u) [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (x : X) :
    ∃ g : k →+* X.presheaf.stalk x, g.EssFiniteType := by
  let p : PrimeSpectrum k := s x
  let : p.asIdeal.IsPrime := p.isPrime
  let Z := Localization.AtPrime p.asIdeal
  let η := (Spec.stalkIso (.of k) p).commRingCatIsoToRingEquiv.symm
  let g := (s.stalkMap x).hom.comp (η.toRingHom.comp (algebraMap k Z))
  exact ⟨g,(Lipman.essFiniteType_to_prime_stalk p.asIdeal η).comp (LocallyOfFiniteType.stalkMap s x)⟩

/-- Over a perfect field with analytically normal rational surface local rings,
a variety with algebraic rational double points admits a resolution. -/
theorem hasResolution_of_algebraic_rational_double_points (k : Type u) [Field k] [PerfectField k]
    (analytic : RationalSurfaceAnalyticNormality k) {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (models : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → IsAlgebraicRationalDoublePoint (X.presheaf.stalk x)) :
    Scheme.HasResolution s := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  apply hasResolution_of_formal_surface_depth k s
  intro x hx
  obtain ⟨normal,rat,K,_,_,F,q,⟨E⟩,eq,nz⟩ := models x hx
  obtain ⟨g,hg⟩ := exists_essFiniteType_stalk_map k s x
  let := g.toAlgebra
  have : Algebra.EssFiniteType k (X.presheaf.stalk x) := hg
  obtain ⟨n,d⟩ := finite_depth_of_algebraic_rational_double_point k analytic _ (dimension_two_of_singular_formal_surface hx F E)
    rat K F E q eq nz
  exact ⟨n,K,inferInstance,F,⟨E⟩,d⟩

end Resolution
