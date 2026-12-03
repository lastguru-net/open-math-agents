import research.Resolution.ProjectiveFinitePoints
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.KrullDimension

/-! Two affine neighborhoods cover a proper model over a local ring when
the closed fiber has dimension at most one and finite point sets on the
model have affine neighborhoods. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Order

/-- Removing the generic points of all components decreases dimension by
at least one on a closed subset. Every chain can be extended by a component. -/
theorem closed_dimension_drop {T : Type*} [TopologicalSpace T] [QuasiSober T]
    {C : Set T} (hc : IsClosed C) (miss : ∀ x ∈ genericPoints T, x ∉ C)
    (n : ℕ) (dim : topologicalKrullDim T ≤ (n+1 : ℕ)) : topologicalKrullDim C ≤ (n : ℕ) := by
  change (⨆ p : LTSeries (IrreducibleCloseds C), (p.length : WithBot ℕ∞)) ≤ _
  apply iSup_le
  intro p
  let f := IrreducibleCloseds.map (Subtype.val : C → T) continuous_subtype_val
  have mono : StrictMono f := IrreducibleCloseds.map_strictMono_of_isInducing Topology.IsInducing.subtypeVal
  let L := f p.last
  obtain ⟨D,hD,le⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible (L : Set T) L.isIrreducible
  let comp : irreducibleComponents T := ⟨D,hD⟩
  let d : IrreducibleCloseds T := ⟨D,hD.1,isClosed_of_mem_irreducibleComponents _ hD⟩
  have inside : (L : Set T) ⊆ C := closure_minimal (by rintro _ ⟨x,_,rfl⟩; exact x.property) hc
  have strict : L < d := lt_of_le_not_ge le (fun h => miss _ (genericPoints.ofComponent comp).property
    (inside (h (genericPoints.isGenericPoint_ofComponent comp).mem)))
  let q := (p.map f mono).snoc d strict
  have h := (LTSeries.length_le_krullDim q).trans dim
  change ((p.length+1 : ℕ) : WithBot ℕ∞) ≤ ((n+1 : ℕ) : WithBot ℕ∞) at h
  exact_mod_cast Nat.le_of_succ_le_succ (show p.length+1 ≤ n+1 by exact_mod_cast h)

/-- A zero-dimensional Noetherian sober space has finitely many points. -/
theorem finite_of_dimension_nonpos (T : Type*) [TopologicalSpace T] [T0Space T] [QuasiSober T]
    [NoetherianSpace T] (dim : topologicalKrullDim T ≤ 0) : Finite T := by
  have finite := genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (α := T))
  apply Set.finite_univ_iff.mp (finite.subset ?_)
  intro x _
  let L : IrreducibleCloseds T := ⟨closure {x}, isIrreducible_singleton.closure,isClosed_closure⟩
  let C := irreducibleComponent x
  have hc := irreducibleComponent_mem_irreducibleComponents x
  let D : IrreducibleCloseds T := ⟨C,hc.1,isClosed_of_mem_irreducibleComponents _ hc⟩
  have sub : L ≤ D := closure_minimal (Set.singleton_subset_iff.mpr mem_irreducibleComponent) D.isClosed
  have eq : L = D := le_antisymm sub ((krullDim_nonpos_iff_forall_isMax.mp dim) L sub)
  change (L : Set T) ∈ irreducibleComponents T
  rw [eq]
  exact hc

/-- An open containing the entire closed fiber of a closed morphism to a
local spectrum contains the whole source. -/
theorem open_eq_top_of_contains_closed_fiber {A : Type*} [CommRing A] [IsLocalRing A]
    {X : Scheme} (p : X ⟶ Spec (.of A)) (closed : IsClosedMap p) (U : X.Opens)
    (fiber : ∀ x, p x = IsLocalRing.closedPoint A → x ∈ U) : U = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  by_contra hx
  obtain ⟨y,hy,eq⟩ := (IsLocalRing.specializes_closedPoint (p x)).mem_closed
    (closed _ U.isOpen.isClosed_compl) (show p x ∈ p '' (U : Set X)ᶜ from ⟨x,hx,rfl⟩)
  exact hy (fiber y eq)

variable {A : Type*} [CommRing A] [IsLocalRing A] {X : Scheme}

/-- On a proper local model of relative closed fiber dimension at most one,
two opens from any family covering finite point sets cover the entire model. -/
theorem two_opens_of_closed_fiber_curve [NoetherianSpace X] (p : X ⟶ Spec (.of A)) [IsProper p]
    (P : X.Opens → Prop) (aff : ∀ (S : Set X), S.Finite → ∃ U : X.Opens, P U ∧ S ⊆ U)
    (dim : topologicalKrullDim {x : X | p x = IsLocalRing.closedPoint A} ≤ 1) :
    ∃ U V : X.Opens, P U ∧ P V ∧ U ⊔ V = ⊤ := by
  classical
  let F := {x : X | p x = IsLocalRing.closedPoint A}
  have cf : IsClosed F := (IsLocalRing.isClosed_singleton_closedPoint (R := A)).preimage p.continuous
  have : QuasiSober F := cf.isClosedEmbedding_subtypeVal.quasiSober
  have fg := genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (α := F))
  obtain ⟨U,hU,inside⟩ := aff _ (fg.image (Subtype.val : F → X))
  let C := {x : F | x.val ∉ U}
  have cc : IsClosed C := (U.isOpen.preimage continuous_subtype_val).isClosed_compl
  have : QuasiSober C := cc.isClosedEmbedding_subtypeVal.quasiSober
  have zero := closed_dimension_drop cc (fun x hx => fun h => h (inside ⟨x,hx,rfl⟩)) 0 dim
  have : Finite C := finite_of_dimension_nonpos C zero
  obtain ⟨V,hV,rest⟩ := aff _ (Set.finite_range (fun x : C => x.val.val))
  refine ⟨U,V,hU,hV,open_eq_top_of_contains_closed_fiber p p.isClosedMap _ ?_⟩
  intro x hx
  by_cases hu : x ∈ U
  · exact Or.inl hu
  · exact Or.inr (rest ⟨⟨⟨x,hx⟩,hu⟩,rfl⟩)

/-- A proper model with a closed fiber of dimension at most one can be
covered by two affine opens if each finite set has an affine neighborhood. -/
theorem two_affines_of_closed_fiber_curve [NoetherianSpace X] (p : X ⟶ Spec (.of A)) [IsProper p]
    (aff : ∀ (S : Set X), S.Finite → ∃ U : X.Opens, IsAffineOpen U ∧ S ⊆ U)
    (dim : topologicalKrullDim {x : X | p x = IsLocalRing.closedPoint A} ≤ 1) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ :=
  two_opens_of_closed_fiber_curve p IsAffineOpen aff dim

end Resolution.Lipman
