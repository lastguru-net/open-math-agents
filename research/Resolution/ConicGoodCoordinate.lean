import research.Resolution.ConicFieldDescent
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The good coordinate used in Case I of Stacks 54.12. Its hyperplane section
is a binary form which is not a scaled square; it therefore misses the singular
projective point. The coordinate remains good if the next tangent equation has
the same restriction to that hyperplane. -/

noncomputable section
namespace Resolution.Lipman
open Module
universe u v
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

/-- A nonzero coordinate is good when the conic cuts its hyperplane in a nondouble binary form. -/
def GoodConicCoordinate (Q : QuadraticForm k V) (x : V →ₗ[k] k) : Prop :=
  x ≠ 0 ∧ ¬ ∃ (j : k) (l : x.ker →ₗ[k] k), ∀ v : x.ker, Q v = j*(l v)^2

/-- Restricting a double line to a hyperplane gives a scaled square there as well. -/
theorem good_coordinate_excludes_double_line {Q : QuadraticForm k V} {x : V →ₗ[k] k}
    (good : GoodConicCoordinate Q x) : ¬ ∃ (j : k) (l : V →ₗ[k] k), ∀ v, Q v = j*(l v)^2 := by
  rintro ⟨j,l,hl⟩
  exact good.2 ⟨j,l.comp x.ker.subtype, fun v => hl v⟩

/-- If a nonzero coordinate vanishes at a singular vector of a ternary form, its restriction
to the coordinate hyperplane is a scaled square. -/
theorem good_coordinate_nonzero_at_singular_vector [FiniteDimensional k V]
    {Q : QuadraticForm k V} {x : V →ₗ[k] k} (dim : finrank k V = 3) (good : GoodConicCoordinate Q x)
    {w : V} (nw : w ≠ 0) (hw : w ∈ Q.radical) : x w ≠ 0 := by
  intro zero
  let B := Q.comp x.ker.subtype
  let z : x.ker := ⟨w, zero⟩
  have rad : z ∈ B.radical := by
    obtain ⟨h, trans⟩ := QuadraticMap.mem_radical_iff'.mp hw
    exact QuadraticMap.mem_radical_iff'.mpr ⟨h, fun v => trans v⟩
  have pos : 0 < finrank k B.radical := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨z,rad⟩, fun h => nw (congrArg (fun t : B.radical => ((t.val : x.ker) : V)) h)⟩
  have kerDim := Module.Dual.finrank_ker_add_one_of_ne_zero good.1
  have := B.radical.finrank_quotient_add_finrank
  exact good.2 (square_of_radical_codimension_le_one B (by omega))

/-- If a coordinate does not vanish at a singular projective point, then it is good:
the form is constant along the singular direction, so a square on the hyperplane would
already make the entire conic a double line. -/
theorem good_coordinate_of_nonzero_at_singular_vector
    (Q : QuadraticForm k V) (nd : ¬ ∃ (j : k) (l : V →ₗ[k] k), ∀ v, Q v = j*(l v)^2)
    {x : V →ₗ[k] k} {w : V} (hw : w ∈ Q.radical) (ok : x w ≠ 0) : GoodConicCoordinate Q x := by
  refine ⟨fun h => ok (h ▸ rfl), ?_⟩
  let u := (x w)⁻¹ • w
  have hu : x u = 1 := by simp [u, ok]
  have ru : u ∈ Q.radical := Q.radical.smul_mem _ hw
  let cut : V →ₗ[k] V := LinearMap.id - x.smulRight u
  let project : V →ₗ[k] x.ker := cut.codRestrict x.ker (by
    intro v
    change x (v - x v • u) = 0
    simp [hu])
  rintro ⟨j,l,hl⟩
  refine nd ⟨j, l.comp project, fun v => ?_⟩
  have along := (QuadraticMap.mem_radical_iff'.mp (Q.radical.smul_mem (x v) ru)).2 (project v : V)
  change Q (x v • u + (v - x v • u)) = Q (project v : V) at along
  rw [add_sub_cancel] at along
  exact along.trans (hl (project v))

theorem exists_good_conic_coordinate (Q : QuadraticForm k V)
    (nd : ¬ ∃ (j : k) (l : V →ₗ[k] k), ∀ v, Q v = j*(l v)^2)
    {w : V} (nw : w ≠ 0) (hw : w ∈ Q.radical) :
    ∃ x : V →ₗ[k] k, x w = 1 ∧ GoodConicCoordinate Q x := by
  obtain ⟨x, hx⟩ := Module.Projective.exists_dual_eq_one k nw
  exact ⟨x, hx, good_coordinate_of_nonzero_at_singular_vector Q nd hw (hx ▸ one_ne_zero)⟩

namespace TernaryConicCoefficients
variable (q r : TernaryConicCoefficients k)

/-- The three transverse coefficients left by a point blowup suffice to propagate
the same good coordinate to the next tangent conic. -/
theorem good_coordinate_of_same_binary_part
    (sameYY : q.yy = r.yy) (sameYZ : q.yz = r.yz) (sameZZ : q.zz = r.zz)
    (good : GoodConicCoordinate q.form (LinearMap.proj 0)) :
    GoodConicCoordinate r.form (LinearMap.proj 0) := by
  refine ⟨good.1, ?_⟩
  rintro ⟨j, l, hl⟩
  apply good.2
  refine ⟨j, l, fun v => ?_⟩
  have hv : (v : Fin 3 → k) 0 = 0 := v.property
  have same : q.form v = r.form v := by
    simp only [form, ternaryConic_apply, hv, zero_mul, mul_zero, zero_add, sameYY, sameYZ, sameZZ]
  exact same.trans (hl v)

end TernaryConicCoefficients
end Resolution.Lipman
