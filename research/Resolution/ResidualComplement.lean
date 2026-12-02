import research.Resolution.ResidualFactorization
import research.Resolution.ResidualFiber

/-! Identification of the unchanged support points off the exceptional fiber. -/
noncomputable section

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Scheme.IdealSheafData
universe u

variable {X : Scheme.{u}}

private theorem injective_blowup_off_support (C : X.IdealSheafData) {z w : blowUp C}
    (outside : blowUpπ C z ∉ C.support) (eq : blowUpπ C z = blowUpπ C w) : z = w := by
  let p := blowUpπ C
  let O := C.support.compl
  let j := (p ⁻¹ᵁ O).ι
  let u : (p ⁻¹ᵁ O).toScheme := ⟨z,outside⟩
  let v : (p ⁻¹ᵁ O).toScheme := ⟨w,show blowUpπ C w ∉ C.support from eq ▸ outside⟩
  have : IsIso (p ∣_ O) := blowUp.isIso_π_restrict_compl_support C
  have : IsOpenImmersion (j ≫ p) := by
    change IsOpenImmersion ((p ⁻¹ᵁ O).ι ≫ p)
    rw [← morphismRestrict_ι]
    infer_instance
  exact congrArg j ((j ≫ p).isOpenEmbedding.injective (show (j ≫ p) u = (j ≫ p) v from eq))

/-- Off the blown-up point the residual support maps bijectively to the
original support, preserving each local length. An originally closed
regular surface point lifts to another closed regular surface point. -/
theorem residual_complement_equiv [IsLocallyNoetherian X] (x : X) (closed : IsClosed {x})
    (I : X.IdealSheafData) (d : ℕ) :
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    let p := blowUpπ C
    let G := pointResidualIdeal x closed I d
    let B := {z : blowUp C | z ∈ G.support ∧ p z ≠ x}
    let T := {y : X | y ∈ I.support ∧ y ≠ x}
    ∃ e : B ≃ T, ∀ z, (e z).val = p z.val ∧ stalkColength G z.val = stalkColength I (e z).val ∧
      (IsClosed ({(e z).val} : Set X) → IsClosed ({z.val} : Set (blowUp C))) ∧
      (IsRegularLocalRing (X.presheaf.stalk (e z).val) → IsRegularLocalRing ((blowUp C).presheaf.stalk z.val)) ∧
      ringKrullDim ((blowUp C).presheaf.stalk z.val) = ringKrullDim (X.presheaf.stalk (e z).val) := by
  intro C p G B T
  have outside {z : blowUp C} (h : p z ≠ x) : p z ∉ C.support := by
    change p z ∉ (C.support : Set X)
    rwa [coe_support_vanishingIdeal]
  have supp (z : blowUp C) (h : p z ≠ x) : z ∈ G.support ↔ p z ∈ I.support := by
    have H := (point_residual_stalk_off_center x closed I d z h).1
    rw [mem_support_iff_stalkIdeal_le_maximalIdeal, H, ← mem_support_iff_stalkIdeal_le_maximalIdeal,support_comap]
    rfl
  let f (z : B) : T := ⟨p z.val,(supp _ z.property.2).mp z.property.1,z.property.2⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun z w h => Subtype.ext (injective_blowup_off_support C (outside z.property.2) (congrArg Subtype.val h))
    · intro y
      have out : y.val ∉ C.support := by
        change y.val ∉ (C.support : Set X)
        rw [coe_support_vanishingIdeal]
        exact y.property.2
      obtain ⟨z,hz⟩ := exists_π_eq_of_notMem_support C out
      have hx : p z ≠ x := hz ▸ y.property.2
      exact ⟨⟨z,(supp _ hx).mpr (hz ▸ y.property.1),hx⟩,Subtype.ext hz⟩
  let e := Equiv.ofBijective f bij
  refine ⟨e,fun z => ?_⟩
  have ⟨st,iso⟩ := point_residual_stalk_off_center x closed I d z.val z.property.2
  let r := (asIso (p.stalkMap z.val)).commRingCatIsoToRingEquiv
  have len : stalkColength G z.val = stalkColength (I.comap p) z.val :=
    congrArg (fun J : Ideal ((blowUp C).presheaf.stalk z.val) =>
      Module.length ((blowUp C).presheaf.stalk z.val) ((blowUp C).presheaf.stalk z.val ⧸ J)) st
  have reg (h : IsRegularLocalRing (X.presheaf.stalk (p z.val))) : IsRegularLocalRing ((blowUp C).presheaf.stalk z.val) :=
    IsRegularLocalRing.of_ringEquiv r
  refine ⟨rfl,len.trans (stalkColength_comap p I z.val),?_,reg,
    (ringKrullDim_eq_of_ringEquiv r).symm⟩
  intro h
  have eq : p ⁻¹' ({p z.val} : Set X) = {z.val} := by
    ext w
    exact ⟨fun eq => (injective_blowup_off_support C (outside z.property.2) (show p w = p z.val from eq).symm).symm,
      fun eq => (show w = z.val from eq) ▸ rfl⟩
  exact eq ▸ h.preimage p.continuous

end Resolution.Lipman
