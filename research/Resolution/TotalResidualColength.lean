import research.Resolution.ResidualComplement
import research.Resolution.ClosedSupportColength

/-! A surface point blowup strictly decreases the total residual colength
of a finitely supported ideal (the induction step of Stacks 0AHH). -/
noncomputable section

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Scheme.IdealSheafData
universe u

private def partitionSupport {B : Type u} (S : Set B) (P : B → Prop) :
    {z : B | z ∈ S ∧ P z} ⊕ {z : B | z ∈ S ∧ ¬ P z} ≃ S := by
  classical
  exact {
    toFun := Sum.elim (fun z => ⟨z.val,z.property.1⟩) (fun z => ⟨z.val,z.property.1⟩)
    invFun := fun z => if h : P z.val then Sum.inl ⟨z.val,z.property,h⟩ else Sum.inr ⟨z.val,z.property,h⟩
    left_inv := fun z => by cases z with
      | inl z => simp [z.property.2]
      | inr z => simp [z.property.2]
    right_inv := fun z => by by_cases h : P z.val <;> simp [h] }

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

private theorem unchanged_sum {O T P : Type*} [Fintype O] [Fintype P]
    (e : O ≃ T) (old : P ≃ T) (a : O → ℕ∞) (b : T → ℕ∞)
    (same : ∀ z, a z = b (e z)) :
    ∑ z, a z = ∑ y, b (old y) := by
  let _ : Fintype T := Fintype.ofEquiv _ old
  calc
    (∑ z, a z) = ∑ z, b (e z) := Finset.sum_congr rfl fun z _ => same z
    _ = ∑ t, b t := e.sum_comp b
    _ = ∑ y, b (old y) := (old.sum_comp b).symm

/-- At any of the support points, the global blowup factors the ideal into
an invertible exceptional factor and another ideal supported at finitely many
closed regular surface points. Its total colength is strictly smaller. -/
theorem point_blowup_decreases_total_colength (I : X.IdealSheafData) [Fintype I.support]
    (closed : ∀ y ∈ I.support, IsClosed ({y} : Set X))
    (regular : ∀ y ∈ I.support, IsRegularLocalRing (X.presheaf.stalk y))
    (dim : ∀ y ∈ I.support, ringKrullDim (X.presheaf.stalk y) = 2) (x : I.support) :
    let C := vanishingIdeal (⟨{x.val},closed x.val x.property⟩ : Closeds X)
    let p := blowUpπ C
    ∃ G E : (blowUp C).IdealSheafData, G*E = I.comap p ∧ E.IsInvertible ∧
      (∀ z ∈ G.support, IsClosed ({z} : Set (blowUp C)) ∧ IsRegularLocalRing ((blowUp C).presheaf.stalk z) ∧
        ringKrullDim ((blowUp C).presheaf.stalk z) = 2) ∧
      ∃ _ : Fintype G.support,
        (∑ z : G.support, stalkColength G z.val) < ∑ y : I.support, stalkColength I y.val := by
  classical
  let cx := closed x.val x.property
  let C := vanishingIdeal (⟨{x.val},cx⟩ : Closeds X)
  let p := blowUpπ C
  have := regular x.val x.property
  obtain ⟨n,contains⟩ := maximalIdeal_pow_le_of_closed_support I closed x.val
  have small := (mem_support_iff_stalkIdeal_le_maximalIdeal I x.val).mp x.property
  obtain ⟨d,_,_,factor,onFiber,ff,strict⟩ := global_point_residual_fiber_decreases x.val cx (dim _ x.property) I contains small
  let G := pointResidualIdeal x.val cx I d
  let F := {z : blowUp C | z ∈ G.support ∧ p z = x.val}
  let O := {z : blowUp C | z ∈ G.support ∧ p z ≠ x.val}
  let T := {y : X | y ∈ I.support ∧ y ≠ x.val}
  obtain ⟨e,he⟩ := residual_complement_equiv x.val cx I d
  let old : {y : I.support // y ≠ x} ≃ T := {
    toFun := fun y => ⟨y.val.val,y.val.property,fun h => y.property (Subtype.ext h)⟩
    invFun := fun y => ⟨⟨y.val,y.property.1⟩,fun h => y.property.2 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let fo : Fintype O := Fintype.ofEquiv _ (old.trans e.symm)
  let parts : F ⊕ O ≃ G.support := partitionSupport (G.support : Set (blowUp C)) (fun z => p z = x.val)
  let allPoints : Fintype G.support := Fintype.ofEquiv _ parts
  refine ⟨G,(C^d).comap p,factor,exceptional_power_invertible C d,?_,allPoints,?_⟩
  · intro z hz
    by_cases h : p z = x.val
    · exact onFiber ⟨z,hz,h⟩
    · let v : O := ⟨z,hz,h⟩
      have ⟨_,_,cl,reg,ds⟩ := he v
      exact ⟨cl (closed _ (e v).property.1),reg (regular _ (e v).property.1),ds.trans (dim _ (e v).property.1)⟩
  · let rest := ∑ y : {y : I.support // y ≠ x}, stalkColength I y.val.val
    have same (z : O) : stalkColength G z.val = stalkColength I (e z).val := (he z).2.1
    have unchanged : (∑ z : O, stalkColength G z.val) = rest :=
      unchanged_sum e old (fun z : O => stalkColength G z.val) (fun y : T => stalkColength I y.val) same
    have finiteRest : rest ≠ ⊤ := ENat.sum_ne_top.mpr (fun y _ =>
      stalkColength_ne_top_of_closed_support I closed y.val.val ((mem_support_iff_stalkIdeal_le_maximalIdeal I y.val.val).mp y.val.property))
    calc
      (∑ z : G.support, stalkColength G z.val) = ∑ z : F ⊕ O, stalkColength G (parts z).val :=
        (parts.sum_comp (fun z : G.support => stalkColength G z.val)).symm
      _ = (∑ z : F, stalkColength G z.val) + ∑ z : O, stalkColength G z.val :=
        Fintype.sum_sum_type _
      _ = (∑ z : F, stalkColength G z.val) + rest := congrArg _ unchanged
      _ < stalkColength I x.val + rest := (ENat.add_lt_add_iff_right finiteRest).mpr strict
      _ = ∑ y : I.support, stalkColength I y.val := (Fintype.sum_eq_add_sum_subtype_ne (fun y : I.support => stalkColength I y.val) x).symm

end Resolution.Lipman
