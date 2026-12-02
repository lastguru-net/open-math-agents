import research.Resolution.SurfaceModelDimension
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! A proper birational morphism from an integral Noetherian surface has
only finitely many values with infinite fiber, all closed. Over a normal
base every finite fiber is a singleton. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
universe u

private theorem maximal_generic_of_no_specializations {T : Type*} [TopologicalSpace T] [QuasiSober T]
    (x : T) (h : ∀ t : T, t ⤳ x → t = x) : x ∈ genericPoints T := by
  let C : irreducibleComponents T := ⟨irreducibleComponent x,irreducibleComponent_mem_irreducibleComponents x⟩
  let g := genericPoints.ofComponent C
  have eq : g.val = x := h _ ((genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent)
  exact eq ▸ g.property

private theorem chain_of_infinite {T : Type*} [TopologicalSpace T] [T0Space T] [QuasiSober T] [NoetherianSpace T]
    (inf : ¬ Finite T) : ∃ a b : T, a ⤳ b ∧ a ≠ b := by
  by_contra! all
  apply inf
  apply Set.finite_univ_iff.mp ((genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (α := T))).subset ?_)
  exact fun x _ => maximal_generic_of_no_specializations x fun t => all t x

attribute [local instance] specializationOrder in
private theorem no_three_points {T : Type*} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    (dim : topologicalKrullDim T ≤ 1) {a b c : T} (ab : a ⤳ b) (bc : b ⤳ c)
    (ne : a ≠ b) (ne' : b ≠ c) : False := by
  have hba : b < a := lt_of_le_of_ne ab ne.symm
  have hcb : c < b := lt_of_le_of_ne bc ne'.symm
  let L : LTSeries T := RelSeries.fromListIsChain [c,b,a] (List.cons_ne_nil _ _)
    (List.IsChain.cons_cons hcb (List.isChain_pair.mpr hba))
  have h : krullDim T ≤ 1 := (krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := T))).symm.le.trans dim
  exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) ((LTSeries.length_le_krullDim L).trans h)

private theorem endpoints_of_curve_chain {T : Type*} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    (dim : topologicalKrullDim T ≤ 1) {a b : T} (ab : a ⤳ b) (ne : a ≠ b) :
    a ∈ genericPoints T ∧ IsClosed ({b} : Set T) := by
  refine ⟨maximal_generic_of_no_specializations a (fun t h => by_contra fun tn => no_three_points dim h ab tn ne),?_⟩
  apply closure_subset_iff_isClosed.mp
  intro t ht
  exact by_contra fun h => no_three_points dim ab (specializes_iff_mem_closure.mpr ht) ne (Ne.symm h)

variable {Z X : Scheme.{u}} [IsIntegral Z] [IsIntegral X] (r : Z ⟶ X)

omit [IsIntegral Z] [IsIntegral X] in
/-- Fibers over an open on which the morphism restricts to an isomorphism
have at most one point. -/
theorem fiber_subsingleton_of_restrict_iso (U : X.Opens) [IsIso (r ∣_ U)] (x : X) (hx : x ∈ U) :
    (r ⁻¹' {x}).Subsingleton := by
  intro y hy z hz
  have h1 : r y = x := hy
  have h2 : r z = x := hz
  let y' : r ⁻¹ᵁ U := ⟨y,show r y ∈ U from h1 ▸ hx⟩
  let z' : r ⁻¹ᵁ U := ⟨z,show r z ∈ U from h2 ▸ hx⟩
  have he : (r ∣_ U) y' = (r ∣_ U) z' := Subtype.ext
    ((morphismRestrict_base_coe r U y').trans ((h1.trans h2.symm).trans (morphismRestrict_base_coe r U z').symm))
  exact congrArg Subtype.val ((asIso (r ∣_ U)).hom.homeomorph.injective he)

/-- The values with infinite fiber form a finite set of closed points.
A nontrivial specialization in such a fiber must run from a generic point
to a closed point of the exceptional subset of the source. -/
theorem infinite_surface_fibers_finite_closed [IsProper r] [NoetherianSpace Z] (bir : Scheme.BirationalOver r (𝟙 _))
    (dim : topologicalKrullDim Z ≤ 2) :
    {x : X | ¬ (r ⁻¹' {x}).Finite}.Finite ∧ ∀ x : X, ¬ (r ⁻¹' {x}).Finite → IsClosed ({x} : Set X) := by
  classical
  obtain ⟨U,dense,iso⟩ := exists_dense_isIso_restriction r bir
  let C : Set Z := (r ⁻¹ᵁ U : Set Z)ᶜ
  have closed : IsClosed C := (r ⁻¹ᵁ U).isOpen.isClosed_compl
  have : QuasiSober C := closed.isClosedEmbedding_subtypeVal.quasiSober
  have sur := Scheme.surjective_of_birationalOver_id r bir
  have nonempty : Nonempty (r ⁻¹ᵁ U) := by
    obtain ⟨x,hx⟩ := dense.nonempty
    obtain ⟨z,rfl⟩ := sur x
    exact ⟨⟨z,hx⟩⟩
  have dc : topologicalKrullDim C ≤ 1 := by
    apply closed_dimension_drop closed _ 1 dim
    intro x hx
    rw [genericPoints_eq_singleton] at hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact fun h => h (((genericPoint_spec Z).mem_open_set_iff (r ⁻¹ᵁ U).isOpen).mpr (by simpa using nonempty))
  let f : C → X := fun z => r z.val
  have witness (x : X) (inf : ¬ (r ⁻¹' {x}).Finite) :
      x ∈ f '' genericPoints C ∧ IsClosed ({x} : Set X) := by
    have out : x ∉ U := fun hu => inf (fiber_subsingleton_of_restrict_iso r U x hu).finite
    have : NoetherianSpace (r.fiber x) := (r.fiberι x).isEmbedding.isInducing.noetherianSpace
    have big : ¬ Finite (r.fiber x) := fun h => inf ((r.fiberHomeo x).finite_iff.mp h)
    obtain ⟨y,z,yz,ne⟩ := chain_of_infinite big
    let g := r.fiberHomeo x
    let y' : C := ⟨(g y).val,fun h => out ((g y).property ▸ h)⟩
    let z' : C := ⟨(g z).val,fun h => out ((g z).property ▸ h)⟩
    have sp : y' ⤳ z' := Topology.IsInducing.subtypeVal.specializes_iff.mp (yz.map (r.fiberι x).continuous)
    have neq : y' ≠ z' := fun eq => ne (g.injective (Subtype.ext (congrArg (Subtype.val : C → Z) eq)))
    obtain ⟨gen,cl⟩ := endpoints_of_curve_chain dc sp neq
    refine ⟨⟨y',gen,(g y).property⟩,?_⟩
    have c1 := closed.isClosedEmbedding_subtypeVal.isClosedMap _ cl
    have c2 := r.isClosedMap _ c1
    simpa only [Set.image_singleton,show r z'.val = x from (g z).property] using c2
  exact ⟨((genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (α := C))).image f).subset
    (fun x hx => (witness x hx).1),fun x h => (witness x h).2⟩

end Resolution.Lipman
