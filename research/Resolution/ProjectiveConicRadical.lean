import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic

/-! The singular rational points of a projective plane conic are the lines in
the radical of its quadratic form. A ternary form with two such lines is a
scalar multiple of a square, including in characteristic two. -/

noncomputable section
namespace Resolution.Lipman
open Module
universe u v
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- A quadratic form which descends to a quotient of dimension at most one is a scaled square. -/
theorem square_of_radical_codimension_le_one (Q : QuadraticForm k V)
    (low : finrank k (V ⧸ Q.radical) ≤ 1) :
    ∃ (j : k) (l : V →ₗ[k] k), ∀ v, Q v = j * (l v)^2 := by
  let W := V ⧸ Q.radical
  let q := Q.radical.mkQ
  let H := Q.lift Q.radical le_rfl
  by_cases zero : finrank k W = 0
  · have : Subsingleton W := Module.finrank_zero_iff.mp zero
    refine ⟨0, 0, fun v => ?_⟩
    change H (q v) = _
    rw [Subsingleton.elim (q v) (0 : W)]
    simp
  · have one : finrank k W = 1 := by change finrank k W ≤ 1 at low; omega
    obtain ⟨e⟩ : Nonempty (W ≃ₗ[k] k) :=
      FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simpa using one)
    refine ⟨H (e.symm 1), e.toLinearMap.comp q, fun v => ?_⟩
    have split : q v = e (q v) • e.symm 1 := e.injective (by simp)
    change H (q v) = H (e.symm 1) * (e (q v))^2
    conv_lhs => rw [split, QuadraticMap.map_smul]
    simp only [smul_eq_mul]
    ring

/-- A ternary quadratic form which is not a scaled square has radical of dimension at most one. -/
theorem ternary_radical_finrank_le_one (Q : QuadraticForm k V) (dim : finrank k V = 3)
    (nd : ¬ ∃ (j : k) (l : V →ₗ[k] k), ∀ v, Q v = j * (l v)^2) :
    finrank k Q.radical ≤ 1 := by
  by_contra! high
  apply nd (square_of_radical_codimension_le_one Q ?_)
  have := Q.radical.finrank_quotient_add_finrank
  omega

/-- Any two nonzero singular vectors of a nondouble conic define the same projective point. -/
theorem projective_conic_singular_points_eq (Q : QuadraticForm k V) (dim : finrank k V = 3)
    (nd : ¬ ∃ (j : k) (l : V →ₗ[k] k), ∀ v, Q v = j * (l v)^2)
    {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (rv : v ∈ Q.radical) (rw' : w ∈ Q.radical) :
    Projectivization.mk k v hv = Projectivization.mk k w hw := by
  have limit := ternary_radical_finrank_le_one Q dim nd
  have nw : (⟨w, rw'⟩ : Q.radical) ≠ 0 := fun h => hw (congrArg Subtype.val h)
  have pos : 0 < finrank k Q.radical := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, nw⟩
  obtain ⟨c, h⟩ := exists_smul_eq_of_finrank_eq_one (by omega : finrank k Q.radical = 1) nw ⟨v, rv⟩
  exact (Projectivization.mk_eq_mk_iff' k v w hv hw).mpr ⟨c, congrArg Subtype.val h⟩

end Resolution.Lipman
