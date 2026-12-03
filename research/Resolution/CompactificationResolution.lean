import research.Resolution.AffineProjectiveClosure
import research.Resolution.VarietyDimension
import research.Resolution.SmoothPullbackResolution

/-! Resolution for proper integral varieties in dimension at most three
implies resolution for varieties admitting a compactification in this
dimension, in particular all affine varieties. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory
universe u

/-- It suffices to resolve proper varieties for any integral variety admitting
an immersion into a proper scheme. This includes all quasi-projective varieties. -/
theorem hasResolution_of_immersion_into_proper (k : Type u) [Field k] [PerfectField k]
    (resolve : ∀ {Z : Scheme.{u}} [IsIntegral Z] (r : Z ⟶ Spec (.of k)) [IsProper r],
      topologicalKrullDim Z ≤ 3 → Scheme.HasResolution r)
    {X P : Scheme.{u}} [IsIntegral X] (q : P ⟶ Spec (.of k)) [IsProper q] (i : X ⟶ P)
    [IsImmersion i] [QuasiCompact i] (dim : topologicalKrullDim X ≤ 3) : Scheme.HasResolution (i ≫ q) := by
  have := Lipman.image_integral_of_integral_source i
  let r := i.imageι ≫ q
  have : IsProper r := inferInstanceAs (IsProper (i.imageι ≫ q))
  have dz : topologicalKrullDim i.image ≤ 3 :=
    (dimension_eq_of_open_immersion k r i.toImage).symm.le.trans dim
  have h := hasResolution_of_smooth_pullback k i.toImage r (resolve r dz)
  simpa only [r,Scheme.Hom.toImage_imageι_assoc] using h

/-- The affine case of the target over a fixed perfect field follows from
the proper case over that same field, keeping the bound three. -/
theorem hasResolution_affine_of_proper (k A : Type u) [Field k] [PerfectField k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (dim : ringKrullDim A ≤ 3)
    (resolve : ∀ {Z : Scheme.{u}} [IsIntegral Z] (r : Z ⟶ Spec (.of k)) [IsProper r],
      topologicalKrullDim Z ≤ 3 → Scheme.HasResolution r) :
    Scheme.HasResolution (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  obtain ⟨Y,_,q,j,_,_,_,comp⟩ := exists_proper_compactification_of_affine k A
  have d : topologicalKrullDim (Spec (.of A)) ≤ 3 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).le.trans dim
  rw [← comp]
  apply hasResolution_of_smooth_pullback k j q
  exact resolve q ((dimension_eq_of_open_immersion k q j).symm.le.trans d)

end Resolution
