import research.Resolution.LocalSurfaceIdealDivision
import research.Resolution.PointBlowupDomination
import research.Resolution.NormalComparisonDiagram
import research.Resolution.BlowupModelExtension

/-! Every proper birational model of a regular local surface is dominated by
a finite sequence of point blowups. This proves the regular local surface
case of Stacks 0AHI and gives its zero bound for first cohomology. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Scheme.IdealSheafData
universe u

/-- A finite sequence of these point blowups preserves normality and
quasi-compactness when the starting scheme is normal and quasi-compact. -/
theorem normal_point_blowups_normal {S X Y : Scheme.{u}} [CompactSpace X]
    {q : X ⟶ S} {h : Y ⟶ S} (seq : NormalPointBlowups q h)
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    CompactSpace Y ∧ ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y) := by
  induction seq with
  | start => exact ⟨inferInstance,normal⟩
  | @step B p earlier _ _ normalB x closed _ dim ih =>
    have := ih.1
    obtain ⟨_,proper,_,norm⟩ := normal_surface_point_blowup normalB x closed dim
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds B)
    exact ⟨QuasiCompact.compactSpace_of_compactSpace (blowUpπ C),norm⟩

variable {A : Type u} [CommRing A] [IsDomain A]

/-- Stalks of the spectrum of an integrally closed domain are integrally closed. -/
theorem normal_spec_stalk [IsIntegrallyClosed A] (x : Spec (.of A)) : IsIntegrallyClosed ((Spec (.of A)).presheaf.stalk x) := by
  have : x.asIdeal.IsPrime := x.isPrime
  have : IsIntegrallyClosed (Localization.AtPrime x.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ x.asIdeal.primeCompl x.asIdeal.primeCompl_le_nonZeroDivisors
  exact IsIntegrallyClosed.of_equiv (Spec.stalkIso (.of A) x).commRingCatIsoToRingEquiv.symm

variable [IsRegularLocalRing A]

/-- Every nonzero ideal on the spectrum of a two-dimensional regular
local ring becomes principal at every stalk on a finite point-blowup
sequence. The source stays normal. -/
theorem principalize_regular_local_surface (dim : ringKrullDim A = 2) (J : Ideal A) (nonzero : J ≠ ⊥) :
    ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (h : Y ⟶ Spec (.of A)), IsProper h ∧
      NormalPointBlowups (𝟙 _) h ∧ (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) ∧
      ∀ y : Y, (J.map (Spec.preimage (Y.fromSpecStalk y ≫ h)).hom).IsPrincipal := by
  classical
  obtain ⟨a,K,n,_,contain,factor⟩ := factor_ideal_on_regular_local_surface dim J nonzero
  let X := Spec (.of A)
  let I := specIdealSheaf K
  let x : X := closedPoint A
  have hx (z : X) (hz : z ∈ I.support) : z = x := by
    have zK : K ≤ z.asIdeal := (specIdealSheaf_support K).le hz
    have : z.asIdeal.IsPrime := z.isPrime
    exact PrimeSpectrum.ext (le_antisymm (le_maximalIdeal z.isPrime.ne_top) (Ideal.IsPrime.le_of_pow_le (contain.trans zK)))
  have finite : (I.support : Set X).Finite := (Set.finite_singleton x).subset (fun z hz => hx z hz)
  let _ : Fintype I.support := finite.fintype
  have cl : IsClosed ({x} : Set X) := x.isClosed_singleton_iff_isMaximal.mpr (maximalIdeal.isMaximal A)
  let e := (stalkClosedPointIso (.of A)).commRingCatIsoToRingEquiv
  have reg : IsRegularLocalRing (X.presheaf.stalk x) := IsRegularLocalRing.of_ringEquiv e.symm
  have ds : ringKrullDim (X.presheaf.stalk x) = 2 := (ringKrullDim_eq_of_ringEquiv e).trans dim
  have := Singularity.Algebra.isIntegrallyClosed_of_isRegularLocalRing A
  obtain ⟨Y,h,iy,ph,_,seq,invI⟩ := principalize_finite_surface_ideal normal_spec_stalk I
    (fun z hz => hx z hz ▸ cl) (fun z hz => hx z hz ▸ reg) (fun z hz => hx z hz ▸ ds)
  obtain ⟨r,fac⟩ := (affineBlowupMap_isBlowUp K).exists_lift h invI
  refine ⟨Y,iy,h,ph,seq,(normal_point_blowups_normal seq normal_spec_stalk).2,fun y => ?_⟩
  have pr := principal_at_stalk_of_blowup K r y
  rw [fac] at pr
  obtain ⟨b,gen⟩ := pr.principal
  rw [factor,Ideal.map_mul,Ideal.map_span,Set.image_singleton,gen,Ideal.span_singleton_mul_span_singleton]
  infer_instance

/-- Domination for arbitrary proper birational models of a regular local
surface; the model to be dominated need not be normal. -/
theorem dominate_regular_local_surface_model (dim : ringKrullDim A = 2) {M : Scheme.{u}} [IsIntegral M]
    (q : M ⟶ Spec (.of A)) [IsProper q] (bir : Scheme.BirationalOver q (𝟙 _)) :
    ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (r : Y ⟶ M), IsProper r ∧
      Scheme.BirationalOver r (𝟙 M) ∧ NormalPointBlowups (𝟙 (Spec (.of A))) (r ≫ q) := by
  let L := FractionRing A
  have : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
  obtain ⟨g,_,w⟩ := genericPoint_on_birationalModel q bir L
  obtain ⟨J,ne,_,lift⟩ := exists_ideal_dominating_proper_model (IsFractionRing.injective A L) q g w
  obtain ⟨Y,iy,h,proper,seq,norm,pr⟩ := principalize_regular_local_surface dim J ne
  have bh := normal_point_blowups_birational seq
  obtain ⟨v,compat⟩ := exists_fraction_generic_equiv h bh L
  obtain ⟨r,_,eq⟩ := lift h v compat norm pr
  have : IsProper (r ≫ q) := eq ▸ proper
  exact ⟨Y,iy,r,IsProper.of_comp r q,birational_over_of_composite r q bir (eq ▸ bh),eq ▸ seq⟩

/-- On every proper normal birational model of a two-dimensional regular
local ring, all first cohomology classes of the structure sheaf vanish. -/
theorem regular_local_surface_model_H1_zero (dim : ringKrullDim A = 2) {M : Scheme.{u}} [IsIntegral M]
    (q : M ⟶ Spec (.of A)) [IsProper q] (bir : Scheme.BirationalOver q (𝟙 _))
    (normal : ∀ x : M, IsIntegrallyClosed (M.presheaf.stalk x)) :
    ∀ e : firstCohomology M A (structureModule M (baseToGlobal q)), e = 0 := by
  obtain ⟨Y,iy,r,proper,b,seq⟩ := dominate_regular_local_surface_model dim q bir
  exact H1_zero_of_domination_by_point_blowups q r b normal seq

/-- The boundedness condition used in Lipman's finite separable transfer
holds for every two-dimensional regular local ring. -/
theorem regular_local_surface_bounded_H1 (dim : ringKrullDim A = 2) : HasBoundedModelH1 A :=
  bounded_model_H1_of_point_blowup_domination (fun {_} _ q _ bir _ => dominate_regular_local_surface_model dim q bir)

end Resolution.Lipman
