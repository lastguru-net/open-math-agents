import research.Resolution.HomogeneousConicChart

/-! Singular projective coordinates over an extension field descend to the ground
field when the latter is perfect and the conic is not a double line. -/

noncomputable section
namespace Resolution.Lipman
open MvPolynomial
universe u v
variable {k : Type u} [Field k] {L : Type v} [Field L]

/-- The coefficients of a ternary quadratic in homogeneous coordinates. -/
structure TernaryConicCoefficients (k : Type*) where
  xx : k
  xy : k
  xz : k
  yy : k
  yz : k
  zz : k

namespace TernaryConicCoefficients

variable (q : TernaryConicCoefficients k)

def form : QuadraticForm k (Fin 3 → k) := ternaryConic q.xx q.xy q.xz q.yy q.yz q.zz

def map (ρ : k →+* L) : TernaryConicCoefficients L :=
  ⟨ρ q.xx, ρ q.xy, ρ q.xz, ρ q.yy, ρ q.yz, ρ q.zz⟩

def rotate : TernaryConicCoefficients k := ⟨q.yy, q.yz, q.xy, q.zz, q.xz, q.xx⟩

def IsDoubleLine : Prop := ∃ (j : k) (l : (Fin 3 → k) →ₗ[k] k), ∀ v, q.form v = j*(l v)^2

private def cycle (k : Type*) [Field k] : (Fin 3 → k) ≃ₗ[k] (Fin 3 → k) where
  toFun x := ![x 1, x 2, x 0]
  invFun x := ![x 2, x 0, x 1]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' t x := by ext i; fin_cases i <;> rfl

private theorem rotate_apply (x : Fin 3 → k) : q.rotate.form (cycle k x) = q.form x := by
  simp [form, ternaryConic_apply, rotate, cycle]
  ring

private theorem rotate_nondouble (nd : ¬q.IsDoubleLine) : ¬q.rotate.IsDoubleLine := by
  rintro ⟨j, l, eq⟩
  exact nd ⟨j, l.comp (cycle k).toLinearMap, fun x => (q.rotate_apply x).symm.trans (eq _)⟩

private theorem radical_rotate_iff (v : Fin 3 → k) :
    cycle k v ∈ q.rotate.form.radical ↔ v ∈ q.form.radical := by
  simp only [QuadraticMap.mem_radical_iff', rotate_apply]
  apply and_congr_right
  intro _
  constructor
  · intro h n
    simpa only [← map_add, rotate_apply] using h (cycle k n)
  · intro h n
    obtain ⟨m, rfl⟩ := (cycle k).surjective n
    simpa only [← map_add, rotate_apply] using h m

/-- Every solution of the affine Jacobian equations over an extension field is rational
over the ground field. -/
theorem affine_singular_direction_descends [PerfectField k] (nd : ¬q.IsDoubleLine) (ρ : k →+* L) (x y : L)
    (rad : ![1, x, y] ∈ (q.map ρ).form.radical) :
    ∃ pt : Fin 2 → k, ![1, pt 0, pt 1] ∈ q.form.radical ∧ ρ (pt 0) = x ∧ ρ (pt 1) = y := by
  let evalL := eval₂Hom ρ ![x, y]
  let J := conicSingularIdeal q.xx q.xy q.xz q.yy q.yz q.zz
  let Q := planeConic q.xx q.xy q.xz q.yy q.yz q.zz
  obtain ⟨zero, tr⟩ := QuadraticMap.mem_radical_iff'.mp rad
  have tr₁ := tr ![0, 1, 0]
  have tr₂ := tr ![0, 0, 1]
  simp [form, map, ternaryConic_apply] at zero tr₁ tr₂
  have hQ : evalL Q = 0 := by
    simp [Q, evalL, planeConic]
    linear_combination zero
  have dx : evalL (pderiv 0 Q) = 0 := by
    simp [Q, evalL, planeConic_pderiv_zero, map_ofNat]
    linear_combination tr₁ - zero
  have dy : evalL (pderiv 1 Q) = 0 := by
    simp [Q, evalL, planeConic_pderiv_one, map_ofNat]
    linear_combination tr₂ - zero
  have van : J ≤ RingHom.ker evalL := by
    apply Ideal.span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hQ, dx, dy⟩
  have nd' : ¬ ∃ j g h i : k, Q = C j*(C g+C h*X 0+C i*X 1)^2 := by
    rintro ⟨j,g,h,i,sq⟩
    obtain ⟨l,hl⟩ := ternary_square_of_affine_conic_square sq
    exact nd ⟨j,l,hl⟩
  rcases conic_singular_ideal_eq_top_or_point nd' with top | ⟨pt, hpt⟩
  · exact ((RingHom.ker_isPrime evalL).ne_top (top_le_iff.mp (top ▸ van))).elim
  · have coords (i : Fin 2) : ρ (pt i) = ![x, y] i := by
      have mem : X i - C (pt i) ∈ J := by
        rw [show J = _ from hpt, RingHom.mem_ker]
        simp
      have H : evalL (X i - C (pt i)) = 0 := van mem
      exact (sub_eq_zero.mp (by simpa [evalL] using H)).symm
    exact ⟨pt, affine_conic_point_mem_radical pt hpt.le, coords 0, coords 1⟩

/-- The affine representative on the chart where the first coordinate is nonzero. -/
private theorem descend_first [PerfectField k] (nd : ¬q.IsDoubleLine) (ρ : k →+* L)
    (v : Fin 3 → L) (rad : v ∈ (q.map ρ).form.radical) (first : v 0 ≠ 0) :
    ∃ (w : Fin 3 → k) (t : L), w ∈ q.form.radical ∧ t ≠ 0 ∧ ∀ i, v i = t * ρ (w i) := by
  have normalized : (v 0)⁻¹ • v = ![1, (v 0)⁻¹*v 1, (v 0)⁻¹*v 2] := by
    ext i
    fin_cases i
    · exact inv_mul_cancel₀ first
    · rfl
    · rfl
  obtain ⟨pt, hw, hx, hy⟩ := q.affine_singular_direction_descends nd ρ _ _
    (normalized ▸ (q.map ρ).form.radical.smul_mem (v 0)⁻¹ rad)
  refine ⟨![1, pt 0, pt 1], v 0, hw, first, fun i => ?_⟩
  fin_cases i
  · simp
  · change v 1 = v 0 * ρ (pt 0)
    rw [hx, ← mul_assoc, mul_inv_cancel₀ first, one_mul]
  · change v 2 = v 0 * ρ (pt 1)
    rw [hy, ← mul_assoc, mul_inv_cancel₀ first, one_mul]

private theorem unrotate_descent (ρ : k →+* L) (v : Fin 3 → L)
    (solution : ∃ (w : Fin 3 → k) (t : L), w ∈ q.rotate.form.radical ∧ t ≠ 0 ∧
      ∀ i, cycle L v i = t * ρ (w i)) :
    ∃ (w : Fin 3 → k) (t : L), w ∈ q.form.radical ∧ t ≠ 0 ∧ ∀ i, v i = t * ρ (w i) := by
  obtain ⟨w, t, hw, ht, coords⟩ := solution
  obtain ⟨u, rfl⟩ := (cycle k).surjective w
  refine ⟨u, t, (q.radical_rotate_iff u).mp hw, ht, ?_⟩
  have eq : cycle L v = cycle L (fun i => t * ρ (u i)) := by
    funext i
    fin_cases i
    · exact coords 0
    · exact coords 1
    · exact coords 2
  exact congrFun ((cycle L).injective eq)

/-- Every projective singular point over an arbitrary field extension is a scalar
multiple of a singular vector over the perfect ground field. -/
theorem projective_singular_vector_descends [PerfectField k] (nd : ¬q.IsDoubleLine) (ρ : k →+* L)
    (v : Fin 3 → L) (nv : v ≠ 0) (rad : v ∈ (q.map ρ).form.radical) :
    ∃ (w : Fin 3 → k) (t : L), w ∈ q.form.radical ∧ t ≠ 0 ∧ ∀ i, v i = t * ρ (w i) := by
  by_cases first : v 0 ≠ 0
  · exact q.descend_first nd ρ v rad first
  apply q.unrotate_descent ρ v
  have rr := ((q.map ρ).radical_rotate_iff v).mpr rad
  by_cases second : v 1 ≠ 0
  · exact q.rotate.descend_first (q.rotate_nondouble nd) ρ _ rr second
  apply q.rotate.unrotate_descent ρ (cycle L v)
  have last : v 2 ≠ 0 := by
    intro h
    apply nv
    ext i
    fin_cases i <;> simp_all
  exact q.rotate.rotate.descend_first (q.rotate.rotate_nondouble (q.rotate_nondouble nd)) ρ _
    (((q.rotate.map ρ).radical_rotate_iff (cycle L v)).mpr rr) last

end TernaryConicCoefficients
end Resolution.Lipman
