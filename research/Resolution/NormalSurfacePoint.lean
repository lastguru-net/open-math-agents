import research.Resolution.ResidualFactorization
import research.Resolution.PointBlowupCohomology
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! Normality of the blowup at a regular surface point, and pullback
of exceptional invertible ideals along dominant maps of integral schemes. -/
noncomputable section

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
universe u

variable {X Y : Scheme.{u}}

/-- On integral schemes a dominant quasi-compact morphism preserves
invertibility of an ideal sheaf. A local generator stays nonzero. -/
theorem invertible_comap_of_dominant [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] [QuasiCompact f] {J : X.IdealSheafData}
    (hJ : J.IsInvertible) : (J.comap f).IsInvertible := fun y => by
  obtain ⟨U,hu,a,ha,gen⟩ := hJ (f y)
  obtain ⟨V,hv⟩ := exists_affineOpens_mem y
  obtain ⟨s,inc,hs⟩ := V.2.exists_basicOpen_le (V := f ⁻¹ᵁ U.1) ⟨y,hu⟩ hv
  let W := Y.affineBasicOpen s
  have i : W.1 ≤ f ⁻¹ᵁ U.1 := inc
  have : Nonempty U.1 := ⟨⟨f y,hu⟩⟩
  have : Nonempty W.1 := ⟨⟨y,hs⟩⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  let φ := (f.appLE U.1 W.1 i).hom
  have inj : Function.Injective φ := (map_injective_of_isIntegral Y (homOfLE i)).comp (f.app_injective U.1)
  have nonzero : φ a ≠ 0 := fun h => mem_nonZeroDivisors_iff_ne_zero.mp ha (inj (h.trans (map_zero φ).symm))
  refine ⟨W,hs,φ a,mem_nonZeroDivisors_iff_ne_zero.mpr nonzero,?_⟩
  rw [ideal_comap_of_le J f U W i,gen,Ideal.map_span,Set.image_singleton]

private theorem normal_at_generization [IsIntegral X] {z w : X} (gen : z ⤳ w)
    [IsIntegrallyClosed (X.presheaf.stalk w)] : IsIntegrallyClosed (X.presheaf.stalk z) := by
  let A := X.presheaf.stalk w
  let f := X.fromSpecStalk w
  obtain ⟨q,rfl⟩ := Scheme.range_fromSpecStalk.ge gen
  have H : IsPullback f (𝟙 _) (𝟙 X) f := IsPullback.of_vert_isIso ⟨by simp⟩
  have := isIso_stalkMap_of_isPullback_fromSpecStalk H q
  let e := (asIso (f.stalkMap q) ≪≫ Spec.stalkIso A q).commRingCatIsoToRingEquiv
  have : q.asIdeal.IsPrime := q.isPrime
  have : IsIntegrallyClosed (Localization.AtPrime q.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ q.asIdeal.primeCompl q.asIdeal.primeCompl_le_nonZeroDivisors
  exact IsIntegrallyClosed.of_equiv e.symm

/-- A point blowup with closed regular two-dimensional center preserves
normality. It is integral, proper and dominant. -/
theorem normal_surface_point_blowup [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (normal : ∀ t : X, IsIntegrallyClosed (X.presheaf.stalk t)) (x : X) (closed : IsClosed {x})
    [IsRegularLocalRing (X.presheaf.stalk x)] (dim : ringKrullDim (X.presheaf.stalk x) = 2) :
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    let p := blowUpπ C
    IsIntegral (blowUp C) ∧ IsProper p ∧ IsDominant p ∧
      ∀ z : blowUp C, IsIntegrallyClosed ((blowUp C).presheaf.stalk z) := by
  intro C p
  have dense := point_ideal_dense_complement x closed dim
  have integ : IsIntegral (blowUp C) := (integral_blowup_of_dense_complement C dense).1
  have proper : IsProper p := blowUp.isProper_π C
  have : CompactSpace (blowUp C) := QuasiCompact.compactSpace_of_compactSpace p
  refine ⟨integ,proper,⟨dense.mono (fun _ h => exists_π_eq_of_notMem_support C h)⟩,fun z => ?_⟩
  by_cases above : p z = x
  · obtain ⟨w,hw,cw⟩ := isClosed_closure.exists_closed_singleton
      (show (closure ({z} : Set (blowUp C))).Nonempty from ⟨z,subset_closure (Set.mem_singleton _)⟩)
    have zw : z ⤳ w := specializes_iff_mem_closure.mpr hw
    have wx : p w = x := (zw.map p.continuous).mem_closed closed above
    have := (global_point_blowup_regular_over_center x closed dim w cw wx).1
    have := Singularity.Algebra.isIntegrallyClosed_of_isRegularLocalRing ((blowUp C).presheaf.stalk w)
    exact normal_at_generization zw
  · have nz : p z ∉ C.support := by
      change p z ∉ (C.support : Set X)
      rwa [coe_support_vanishingIdeal]
    have := stalkMap_isIso_off_blowup_center C z nz
    have := normal (p z)
    exact IsIntegrallyClosed.of_equiv (asIso (p.stalkMap z)).commRingCatIsoToRingEquiv
end Resolution.Lipman
