import research.Resolution.AlgebraicPointFiber
import research.Resolution.PointBlowupStalk
import research.Resolution.ResidualFactorization

/-! One ordinary double point is resolved by blowing up its reduced center.
The smooth tangent-conic criterion works in characteristic two as well. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries CategoryTheory TopologicalSpace Scheme.IdealSheafData
universe u

/-- A ternary quadratic form with trivial radical cannot be a double line. -/
theorem nondouble_of_radical_bot {k : Type u} [Field k] (q : TernaryConicCoefficients k)
    (smooth : q.form.radical = ⊥) : ¬ q.IsDoubleLine := by
  rintro ⟨j,l,h⟩
  have le : l.ker ≤ q.form.radical := by
    intro w hw
    change l w = 0 at hw
    exact QuadraticMap.mem_radical_iff'.mpr ⟨by simp [h,hw],fun v => by simp [h,hw]⟩
  have inj := LinearMap.ker_eq_bot.mp (le_bot_iff.mp (smooth ▸ le))
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp at dim

/-- The whole exceptional fiber of a formal surface ordinary double point
is regular after one blowup. -/
theorem regular_formal_fiber_of_ordinary_double_point (k : Type u) [Field k] [PerfectField k]
    (F : Series k) (q : TernaryConicCoefficients k) (initial : truncTotal 3 F = q.equation)
    (smooth : q.form.radical = ⊥) : RegularFormalFibers 0 k F := by
  intro p hp
  obtain ⟨w,nw,rad,_⟩ := nondouble_singular_direction_on_fiber k F q initial (nondouble_of_radical_bot q smooth) p hp
  exact nw (by simpa only [smooth,Submodule.mem_bot] using rad)

/-- An algebraic ordinary double point has regular stalks at every point
of the exceptional fiber on the blowup of its local ring. -/
theorem regular_point_blowup_of_ordinary_double_point (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (k : Type u) [Field k] [PerfectField k] (F : Series k) (q : TernaryConicCoefficients k)
    (e : AdicCompletion (maximalIdeal A) A ≃+* Surface k F) (initial : truncTotal 3 F = q.equation)
    (smooth : q.form.radical = ⊥) : RegularPointBlowupFibers 0 A :=
  regular_point_blowup_fibers_of_formal 0 A k F e (regular_formal_fiber_of_ordinary_double_point k F q initial smooth)

/-- Regularity above the closed center on the blowup of the local ring
implies regularity everywhere above that point on the global blowup. -/
theorem regular_over_global_point_of_local_blowup {X : Scheme.{u}} (x : X) (closed : IsClosed {x})
    (reg : RegularPointBlowupFibers 0 (X.presheaf.stalk x)) :
    let I := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    ∀ z : blowUp I, blowUpπ I z = x → IsRegularLocalRing ((blowUp I).presheaf.stalk z) := by
  intro I z above
  let A := X.presheaf.stalk x
  let m := maximalIdeal A
  have := flat_fromSpecStalk x
  have localModel : IsBlowUp (I.comap (X.fromSpecStalk x)) (affineBlowUp.π m) := by
    rw [comap_fromSpecStalk_eq_specIdealSheaf,point_ideal_stalk x closed]
    exact affineBlowUp.isBlowUp m
  obtain ⟨φ,H⟩ := (blowUp.isBlowUp I).exists_isPullback_of_flat (X.fromSpecStalk x) localModel
  obtain ⟨w,hw,hc⟩ := Scheme.exists_preimage_of_isPullback H z (closedPoint A)
    (above.trans Scheme.fromSpecStalk_closedPoint.symm)
  have overClosed : m ≤ (affineBlowUp.π m w).asIdeal := by rw [hc]; exact le_rfl
  have := reg w overClosed
  have := isIso_stalkMap_of_isPullback_fromSpecStalk H w
  have regular : IsRegularLocalRing ((blowUp I).presheaf.stalk (φ w)) :=
    IsRegularLocalRing.of_ringEquiv (asIso (φ.stalkMap w)).commRingCatIsoToRingEquiv.symm
  exact hw ▸ regular

/-- On a scheme regular away from one closed ordinary double point, the
blowup of that point has regular local rings everywhere. -/
theorem regular_global_blowup_of_ordinary_double_point {X : Scheme.{u}} [IsLocallyNoetherian X]
    (x : X) (closed : IsClosed {x}) (away : ∀ y : X, y ≠ x → IsRegularLocalRing (X.presheaf.stalk y))
    (k : Type u) [Field k] [PerfectField k] (F : Series k) (q : TernaryConicCoefficients k)
    (e : AdicCompletion (R := X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x) ≃+* Surface k F)
    (initial : truncTotal 3 F = q.equation) (smooth : q.form.radical = ⊥) :
    let I := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    ∀ z : blowUp I, IsRegularLocalRing ((blowUp I).presheaf.stalk z) := by
  intro I z
  by_cases hx : blowUpπ I z = x
  · exact regular_over_global_point_of_local_blowup x closed
      (regular_point_blowup_of_ordinary_double_point _ k F q e initial smooth) z hx
  · have outside : blowUpπ I z ∉ I.support := by
      change blowUpπ I z ∉ (I.support : Set X)
      rwa [coe_support_vanishingIdeal]
    have := stalkMap_isIso_off_blowup_center I z outside
    have := away _ hx
    exact IsRegularLocalRing.of_ringEquiv (asIso ((blowUpπ I).stalkMap z)).commRingCatIsoToRingEquiv

end Resolution.Lipman.FormalPointChart
