import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Topology.KrullDimension

open AlgebraicGeometry Order TopologicalSpace

namespace Resolution

attribute [local instance] specializationOrder

/-- A locally quasi-finite morphism sends chains of strict specializations to
chains of the same length, since its fibers are discrete. -/
theorem dim_le_of_locallyQuasiFinite {X Y : Scheme} (f : X ⟶ Y) [LocallyQuasiFinite f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  change krullDim (IrreducibleCloseds X) ≤ krullDim (IrreducibleCloseds Y)
  rw [krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  apply krullDim_le_of_strictMono (fun x : X => f x)
  intro x y h
  have hspec : y ⤳ x := h.le
  refine lt_of_le_of_ne (hspec.map f.continuous) ?_
  intro heq
  exact h.ne ((f.isDiscrete_preimage_singleton (f y)).eq_of_specializes hspec rfl heq).symm

end Resolution
