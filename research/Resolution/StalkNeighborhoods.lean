import research.Resolution.LocalizeModification

/-! An inclusion of opens over a local scheme holds over a neighborhood
of the point, by finiteness of the irreducible components of a locally closed set. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u

variable {X Z T : Scheme.{u}} [NoetherianSpace Z] (x : X)
    {p : Z ⟶ X} {j : T ⟶ Z} {h : T ⟶ Spec (X.presheaf.stalk x)}
    (sq : IsPullback j h p (X.fromSpecStalk x))

omit [NoetherianSpace Z] in
include sq in
theorem range_localized_scheme (z : Z) : z ∈ Set.range j ↔ p z ⤳ x := by
  constructor
  · rintro ⟨t,rfl⟩
    have eq : p (j t) = X.fromSpecStalk x (h t) := congrArg (fun (a : T ⟶ X) => a t) sq.w
    exact eq ▸ Scheme.range_fromSpecStalk.le (Set.mem_range_self (h t))
  · intro hz
    obtain ⟨v,hv⟩ := Scheme.range_fromSpecStalk.ge hz
    obtain ⟨t,ht,_⟩ := Scheme.exists_preimage_of_isPullback sq z v hv.symm
    exact ⟨t,ht⟩

include sq in
/-- Inclusion of restrictions of opens to the local scheme at x can be spread over
an open neighborhood of x, even when the morphism to the base is not closed. -/
theorem open_le_near_stalk (V W : Z.Opens) (le : j ⁻¹ᵁ V ≤ j ⁻¹ᵁ W) :
    ∃ U : X.Opens, x ∈ U ∧ V ⊓ p ⁻¹ᵁ U ≤ W := by
  let D : Set V := {z | z.val ∉ W}
  have closed : IsClosed D := (W.isOpen.preimage continuous_subtype_val).isClosed_compl
  have : QuasiSober V := V.isOpenEmbedding'.quasiSober
  have : QuasiSober D := closed.isClosedEmbedding_subtypeVal.quasiSober
  have : NoetherianSpace V := V.isOpenEmbedding'.isInducing.noetherianSpace
  have : NoetherianSpace D := NoetherianSpace.set D
  let c (z : D) : Z := z.val.val
  let φ (i : irreducibleComponents D) := p (c (genericPoints.ofComponent i).val)
  let E := ⋃ i, closure ({φ i} : Set X)
  have : Finite (irreducibleComponents D) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  have closedE : IsClosed E := isClosed_iUnion_of_finite (fun _ => isClosed_closure)
  refine ⟨⟨Eᶜ,closedE.isOpen_compl⟩,?_,?_⟩
  · change x ∉ E
    intro mem
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp mem
    let z := (genericPoints.ofComponent i).val
    have gen : p (c z) ⤳ x := specializes_iff_mem_closure.mpr hi
    obtain ⟨t,ht⟩ := (range_localized_scheme x sq (c z)).mpr gen
    have tv : j t ∈ V := ht.symm ▸ z.val.property
    have tw : j t ∈ W := le (show t ∈ j ⁻¹ᵁ V from tv)
    exact z.property (show c z ∈ W from ht ▸ tw)
  · intro z hz
    by_contra hzW
    let d : D := ⟨⟨z,hz.1⟩,hzW⟩
    let i : irreducibleComponents D := ⟨irreducibleComponent d,irreducibleComponent_mem_irreducibleComponents d⟩
    have sp := (genericPoints.isGenericPoint_ofComponent i).specializes (y := d) mem_irreducibleComponent
    have cont : Continuous (fun y : D => p (c y)) := p.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact hz.2 (Set.mem_iUnion.mpr ⟨i,specializes_iff_mem_closure.mp (sp.map cont)⟩)

end Resolution.Lipman
