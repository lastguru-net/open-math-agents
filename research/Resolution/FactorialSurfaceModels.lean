import research.Resolution.SmoothSurfacePointModels
import research.Resolution.FactorialSurfaceIdeals

/-! Principalization and resolution of modifications of factorial smooth affine surfaces. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
universe u
variable {A k : Type u} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  [IsNoetherianRing A] [Field k] [PerfectField k]

/-- Every nonzero ideal on a smooth affine factorial variety of dimension
at most two is principalized by a finite sequence of closed point blowups. -/
theorem principalize_factorial_surface (s : Spec (.of A) ⟶ Spec (.of k)) [Smooth s]
    (dim : ringKrullDim A ≤ 2) (J : Ideal A) (nonzero : J ≠ ⊥) :
    ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (h : Y ⟶ Spec (.of A)), IsProper h ∧
      NormalPointBlowups (𝟙 _) h ∧ (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) ∧
      ∀ y : Y, (J.map (Spec.preimage (Y.fromSpecStalk y ≫ h)).hom).IsPrincipal := by
  classical
  obtain ⟨a,K,_,_,factor,deep⟩ := factor_ideal_avoiding_height_one J nonzero
  obtain ⟨finite,points⟩ := finite_support_of_surface_residual dim K deep
  let I := specIdealSheaf K
  let X := Spec (.of A)
  have hsupp := specIdealSheaf_support K
  have fin : (I.support : Set X).Finite := hsupp ▸ finite
  let _ : Fintype I.support := fin.fintype
  have closed (z : X) (hz : z ∈ I.support) : IsClosed {z} :=
    z.isClosed_singleton_iff_isMaximal.mpr (points z (hsupp ▸ hz)).1
  have dimStalk (z : X) (hz : z ∈ I.support) : ringKrullDim (X.presheaf.stalk z) = 2 := by
    have pr : z.asIdeal.IsPrime := z.isPrime
    calc ringKrullDim (X.presheaf.stalk z)
        = ringKrullDim (Localization.AtPrime z.asIdeal) :=
          ringKrullDim_eq_of_ringEquiv (Spec.stalkIso (.of A) z).commRingCatIsoToRingEquiv
      _ = (z.asIdeal.height : WithBot ℕ∞) := IsLocalization.AtPrime.ringKrullDim_eq_height z.asIdeal _
      _ = 2 := by rw [(points z (hsupp ▸ hz)).2]; rfl
  have reg := (Scheme.smooth_iff_isRegular s).mp inferInstance
  obtain ⟨Y,h,iy,ph,_,seq,invI⟩ := principalize_finite_surface_ideal normal_spec_stalk I
    closed (fun z _ => reg.isRegularAt z) dimStalk
  obtain ⟨r,fac⟩ := (affineBlowupMap_isBlowUp K).exists_lift h invI
  refine ⟨Y,iy,h,ph,seq,(normal_point_blowups_normal seq normal_spec_stalk).2,fun y => ?_⟩
  have pr := principal_at_stalk_of_blowup K r y
  rw [fac] at pr
  obtain ⟨b,gen⟩ := pr.principal
  rw [factor,Ideal.map_mul,Ideal.map_span,Set.image_singleton,gen,Ideal.span_singleton_mul_span_singleton]
  infer_instance

/-- Every proper birational model of a smooth factorial affine surface over
a perfect field has a proper smooth birational resolution. -/
theorem hasResolution_factorial_surface_model (s : Spec (.of A) ⟶ Spec (.of k)) [Smooth s]
    (dim : ringKrullDim A ≤ 2) {M : Scheme.{u}} [IsIntegral M] (f : M ⟶ Spec (.of A))
    [IsProper f] (bir : Scheme.BirationalOver f (𝟙 _)) : Scheme.HasResolution (f ≫ s) := by
  let L := FractionRing A
  have : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
  obtain ⟨g,_,w⟩ := genericPoint_on_birationalModel f bir L
  obtain ⟨J,ne,_,lift⟩ := exists_ideal_dominating_proper_model (IsFractionRing.injective A L) f g w
  obtain ⟨Y,iy,h,ph,seq,norm,pr⟩ := principalize_factorial_surface s dim J ne
  have bh := normal_point_blowups_birational seq
  obtain ⟨v,compat⟩ := exists_fraction_generic_equiv h bh L
  obtain ⟨r,_,eq⟩ := lift h v compat norm pr
  have : IsProper (r ≫ f) := eq ▸ ph
  have smooth := (smooth_point_blowup_sequence seq s (by simpa using (inferInstance : Smooth s))).2
  exact ⟨Y,r,iy,IsProper.of_comp r f,by rwa [← Category.assoc,eq],birational_over_of_composite r f bir (eq ▸ bh)⟩

end Resolution.Lipman
