/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
import research.Resolution.ResidualBaseChange

/-! Factorization of the global transform and its behavior away from the
center (Stacks 0AHH). The stalk criterion for support is from
resolutionorg/hironaka, Scheme/IdealSheaf/Order/Basic, revision 29f3df9. -/

noncomputable section
namespace AlgebraicGeometry.Scheme.IdealSheafData
open IsLocalRing
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) {x : X}

/-- A point lies in the support `V(I)` exactly when the stalk ideal is proper, i.e. contained in
the maximal ideal of `𝒪_{X,x}`: every section of `I` over an affine neighbourhood is a non-unit at
`x` (Mathlib's `mem_zeroLocus_iff` and `Scheme.mem_basicOpen`). -/
theorem mem_support_iff_stalkIdeal_le_maximalIdeal :
    x ∈ I.support ↔ I.stalkIdeal x ≤ maximalIdeal (X.presheaf.stalk x) := by
  obtain ⟨U, hxU⟩ := exists_affineOpens_mem x
  rw [mem_support_iff_of_mem hxU, mem_zeroLocus_iff, stalkIdeal_eq_map_germ I U hxU,
    Ideal.map_le_iff_le_comap]
  constructor
  · intro h f hf
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => h f hf ((Scheme.mem_basicOpen X f x hxU).mpr hu)
  · intro h f hf hxf
    have := h hf
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff] at this
    exact this ((Scheme.mem_basicOpen X f x hxU).mp hxf)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Scheme.IdealSheafData
universe u
variable {X Y : Scheme.{u}}

/-- Extension of ideal sheaves commutes with products and powers. -/
theorem ideal_comap_product (I J : X.IdealSheafData) (f : Y ⟶ X) :
    (I*J).comap f = I.comap f * J.comap f := by
  apply ext_stalkIdeal
  intro y
  rw [stalkIdeal_comap,stalkIdeal_mul,Ideal.map_mul,stalkIdeal_mul,stalkIdeal_comap,stalkIdeal_comap]

theorem ideal_comap_power (I : X.IdealSheafData) (f : Y ⟶ X) (d : ℕ) :
    (I^d).comap f = (I.comap f)^d := by
  apply ext_stalkIdeal
  intro y
  rw [stalkIdeal_comap,stalkIdeal_pow,Ideal.map_pow,stalkIdeal_pow,stalkIdeal_comap]

/-- Every power of the exceptional ideal is invertible. -/
theorem exceptional_power_invertible (C : X.IdealSheafData) (d : ℕ) :
    ((C^d).comap (blowUpπ C)).IsInvertible := by
  rw [ideal_comap_power]
  induction d with
  | zero => simpa only [pow_zero,Scheme.IdealSheafData.one_eq_top] using (isInvertible_top (X := blowUp C))
  | succ d ih =>
    rw [pow_succ]
    exact ih.mul (blowUp.isInvertible_comap_π C)

theorem stalkMap_isIso_off_blowup_center (C : X.IdealSheafData) (z : blowUp C)
    (hz : blowUpπ C z ∉ C.support) : IsIso ((blowUpπ C).stalkMap z) := by
  let O := C.support.compl
  let p := blowUpπ C
  let j := (p ⁻¹ᵁ O).ι
  let w : (p ⁻¹ᵁ O).toScheme := ⟨z,hz⟩
  have : IsIso (p ∣_ O) := blowUp.isIso_π_restrict_compl_support C
  have : IsOpenImmersion (j ≫ p) := by
    change IsOpenImmersion ((p ⁻¹ᵁ O).ι ≫ p)
    rw [← morphismRestrict_ι]
    infer_instance
  have iso : IsIso ((j ≫ p).stalkMap w) := inferInstance
  have : IsIso (p.stalkMap (j w) ≫ j.stalkMap w) :=
    (Scheme.Hom.stalkMap_comp j p w) ▸ iso
  exact IsIso.of_isIso_comp_right (p.stalkMap (j w)) (j.stalkMap w)

/-- Away from the center, the stalk of the exceptional factor is the unit ideal. -/
theorem exceptional_power_stalk_off_center (x : X) (closed : IsClosed {x}) (d : ℕ) :
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    let p := blowUpπ C
    ∀ z, p z ≠ x → ((C^d).comap p).stalkIdeal z = ⊤ := by
  intro C p z hz
  have outside : p z ∉ C.support := by
    change p z ∉ (C.support : Set X)
    rwa [coe_support_vanishingIdeal]
  rw [stalkIdeal_comap,stalkIdeal_pow,stalkIdeal_eq_top_of_notMem_support C outside,Ideal.top_pow,Ideal.map_top]

/-- Away from the center the weak transform agrees stalkwise with the
pullback of the original ideal, along an isomorphism of local rings. -/
theorem point_residual_stalk_off_center [IsLocallyNoetherian X] (x : X) (closed : IsClosed {x})
    (I : X.IdealSheafData) (d : ℕ) :
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    let p := blowUpπ C
    ∀ z, p z ≠ x → (pointResidualIdeal x closed I d).stalkIdeal z = (I.comap p).stalkIdeal z ∧
      IsIso (p.stalkMap z) := by
  intro C p z hz
  have := blowUp.isProper_π C
  have := LocallyOfFiniteType.isLocallyNoetherian p
  refine ⟨?_,stalkMap_isIso_off_blowup_center C z ?_⟩
  · change ((I.comap p).colon ((C^d).comap p)).stalkIdeal z = _
    rw [stalkIdeal_colon_of_isLocallyNoetherian,exceptional_power_stalk_off_center x closed d z hz]
    exact Submodule.colon_univ
  · change p z ∉ (C.support : Set X)
    rwa [coe_support_vanishingIdeal]

/-- Equality of pullbacks implies equality of the original stalk ideals
at each point where the stalk map is an isomorphism. -/
private theorem stalk_eq_of_comap_eq (φ : Y ⟶ X) {D E : X.IdealSheafData} (h : D.comap φ = E.comap φ)
    (w : Y) [IsIso (φ.stalkMap w)] : D.stalkIdeal (φ w) = E.stalkIdeal (φ w) := by
  have eq := congrArg (fun K : Y.IdealSheafData => K.stalkIdeal w) h
  simp only [stalkIdeal_comap] at eq
  have inv (I : Ideal (X.presheaf.stalk (φ w))) : (I.map (φ.stalkMap w).hom).comap (φ.stalkMap w).hom = I :=
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso _)
  exact (inv _).symm.trans ((congrArg (Ideal.comap (φ.stalkMap w).hom) eq).trans (inv _))

/-- The factorization on the local blowup extends to the global blowup
because the exceptional factor is a unit away from the center. -/
theorem global_weak_transform_factorization [IsLocallyNoetherian X] (x : X) (closed : IsClosed {x})
    (I : X.IdealSheafData) (d : ℕ) :
    let m := maximalIdeal (X.presheaf.stalk x)
    let q := affineBlowupMap m
    let M := I.stalkIdeal x
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    let p := blowUpπ C
    residualIdealSheaf q M (m^d) * extendedBaseIdeal q (m^d) = extendedBaseIdeal q M →
      pointResidualIdeal x closed I d * (C^d).comap p = I.comap p := by
  intro m q M C p localFactor
  obtain ⟨φ,H,_,iso⟩ := point_blowup_stalk_square x closed
  apply ext_stalkIdeal
  intro z
  by_cases hz : p z = x
  · obtain ⟨w,hw,-⟩ := Scheme.exists_preimage_of_isPullback H z (closedPoint (X.presheaf.stalk x))
      (hz.trans Scheme.fromSpecStalk_closedPoint.symm)
    change φ w = z at hw
    have comap : (pointResidualIdeal x closed I d * (C^d).comap p).comap φ = (I.comap p).comap φ := by
      rw [ideal_comap_product,point_residual_comap_square x closed I d φ H,
        point_blowup_comap_square (x := x) (closed := closed) (C^d) φ H,stalkIdeal_pow,point_ideal_stalk,
        point_blowup_comap_square (x := x) (closed := closed) I φ H]
      exact localFactor
    exact hw ▸ stalk_eq_of_comap_eq φ comap w
  · rw [stalkIdeal_mul,exceptional_power_stalk_off_center x closed d z hz,Ideal.mul_top]
    exact (point_residual_stalk_off_center x closed I d z hz).1

end Resolution.Lipman
