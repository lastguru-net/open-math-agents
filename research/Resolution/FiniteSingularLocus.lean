import Hironaka.Algebra.RegularSmooth.RegularSmoothEquiv
import Mathlib.AlgebraicGeometry.Noetherian

/-! A closed locus on which all local rings have the same finite dimension
consists of closed points. On a Noetherian scheme it is finite. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory TopologicalSpace Order IsLocalRing
universe u

attribute [local instance] specializationOrder in
theorem finite_closed_of_constant_stalk_dimension {X : Scheme.{u}} [NoetherianSpace X]
    (Z : Set X) (closed : IsClosed Z) (n : ℕ)
    (dim : ∀ x ∈ Z, ringKrullDim (X.presheaf.stalk x) = n) :
    Z.Finite ∧ ∀ x ∈ Z, IsClosed ({x} : Set X) := by
  have height (x : X) (hx : x ∈ Z) : coheight x = (n : ℕ∞) := by
    have H := dim x hx
    rw [ringKrullDim_stalk_eq_coheight] at H
    exact WithBot.coe_injective H
  have unique {x y : X} (hx : x ∈ Z) (sp : x ⤳ y) : x = y := by
    by_contra ne
    have strict := coheight_strictAnti (lt_of_le_of_ne (show y ≤ x from sp) (Ne.symm ne))
      (by rw [height x hx]; exact ENat.natCast_lt_top n)
    rw [height x hx,height y (sp.mem_closed closed hx)] at strict
    exact (lt_irrefl _ strict)
  have := closed.isClosedEmbedding_subtypeVal.quasiSober
  constructor
  · have gen := genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (α := Z))
    apply (gen.image (Subtype.val : Z → X)).subset
    intro x hx
    let z : Z := ⟨x,hx⟩
    let C : irreducibleComponents Z := ⟨irreducibleComponent z,irreducibleComponent_mem_irreducibleComponents z⟩
    let g := genericPoints.ofComponent C
    have sp : g.val ⤳ z := (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
    exact ⟨g.val,g.property,unique g.val.property (sp.map continuous_subtype_val)⟩
  · intro x hx
    apply closure_subset_iff_isClosed.mp
    intro y hy
    exact (unique hx (specializes_iff_mem_closure.mpr hy)).symm

/-- Over a perfect field, the singular points of a finite-type scheme are
finite and closed if they all have the same finite local dimension. -/
theorem finite_closed_singular_locus (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] (n : ℕ)
    (dim : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → ringKrullDim (X.presheaf.stalk x) = n) :
    {x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x)}.Finite ∧
      ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → IsClosed {x} := by
  let := LocallyOfFiniteType.isLocallyNoetherian s
  let := QuasiCompact.compactSpace_of_compactSpace s
  let : IsNoetherian X := {}
  have closed : IsClosed {x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x)} := by
    have eq : {x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x)} = (s.smoothLocus : Set X)ᶜ := by
      ext x
      exact not_congr (Scheme.mem_smoothLocus_iff_isRegularAt s x).symm
    rw [eq]
    exact s.smoothLocus.isOpen.isClosed_compl
  exact finite_closed_of_constant_stalk_dimension _ closed n dim

end Resolution
