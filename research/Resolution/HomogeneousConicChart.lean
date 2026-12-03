import research.Resolution.ProjectiveConicRadical
import research.Resolution.QuadraticSingularLocus

/-! Homogenization of a plane conic and compatibility of its Jacobian ideal with the
radical of the ternary form. The equations also apply over the field of two elements. -/

noncomputable section
namespace Resolution.Lipman
open MvPolynomial
universe u
variable {k : Type u} [Field k]

/-- The ternary quadratic form with affine equation `planeConic a b c d e f` on the first chart. -/
def ternaryConic (a b c d e f : k) : QuadraticForm k (Fin 3 → k) :=
  a • QuadraticMap.proj 0 0 + b • QuadraticMap.proj 0 1 + c • QuadraticMap.proj 0 2 +
    d • QuadraticMap.proj 1 1 + e • QuadraticMap.proj 1 2 + f • QuadraticMap.proj 2 2

theorem ternaryConic_apply (a b c d e f : k) (v : Fin 3 → k) :
    ternaryConic a b c d e f v = a*(v 0*v 0) + b*(v 0*v 1) + c*(v 0*v 2) +
      d*(v 1*v 1) + e*(v 1*v 2) + f*(v 2*v 2) := rfl

private theorem eval_planeConic (pt : Fin 2 → k) (a b c d e f : k) :
    eval pt (planeConic a b c d e f) =
      a + b*pt 0 + c*pt 1 + d*(pt 0)^2 + e*pt 0*pt 1 + f*(pt 1)^2 := by
  simp [planeConic]

/-- Equality as polynomials determines all six coefficients, including over the field of two elements. -/
theorem planeConic_coefficients {a b c d e f A B C' D E F : k}
    (h : planeConic a b c d e f = planeConic A B C' D E F) :
    a = A ∧ b = B ∧ c = C' ∧ d = D ∧ e = E ∧ f = F := by
  have values (x y : k) := congrArg (eval ![x, y]) h
  have ha : a = A := by simpa [eval_planeConic] using values 0 0
  have hb : b = B := by
    simpa [planeConic_pderiv_zero] using congrArg (fun Q => eval (0 : Fin 2 → k) (pderiv 0 Q)) h
  have hc : c = C' := by
    simpa [planeConic_pderiv_one] using congrArg (fun Q => eval (0 : Fin 2 → k) (pderiv 1 Q)) h
  subst A B C'
  have hd : d = D := by simpa [eval_planeConic] using values 1 0
  have hf : f = F := by simpa [eval_planeConic] using values 0 1
  subst D F
  have he := values 1 1
  simp [eval_planeConic] at he
  exact ⟨rfl, rfl, rfl, rfl, by linear_combination he, rfl⟩

/-- A scaled square on the affine chart homogenizes to a scaled square of a linear form. -/
theorem ternary_square_of_affine_conic_square {a b c d e f j g h i : k}
    (sq : planeConic a b c d e f = C j * (C g + C h*X 0 + C i*X 1)^2) :
    ∃ (l : (Fin 3 → k) →ₗ[k] k), ∀ v, ternaryConic a b c d e f v = j*(l v)^2 := by
  have expand : planeConic a b c d e f =
      planeConic (j*g^2) (2*j*g*h) (2*j*g*i) (j*h^2) (2*j*h*i) (j*i^2) := by
    rw [sq]
    simp only [planeConic, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := planeConic_coefficients expand
  refine ⟨g • LinearMap.proj 0 + h • LinearMap.proj 1 + i • LinearMap.proj 2, fun v => ?_⟩
  simp only [ternaryConic_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  ring

/-- A rational point of the affine Jacobian subscheme gives a projective singular vector. -/
theorem affine_conic_point_mem_radical {a b c d e f : k} (pt : Fin 2 → k)
    (sing : conicSingularIdeal a b c d e f ≤ RingHom.ker (eval pt)) :
    ![1, pt 0, pt 1] ∈ (ternaryConic a b c d e f).radical := by
  let Q := planeConic a b c d e f
  have zero : eval pt Q = 0 := sing (Ideal.subset_span (by simp [Q]))
  have dx : eval pt (pderiv 0 Q) = 0 := sing (Ideal.subset_span (by simp [Q]))
  have dy : eval pt (pderiv 1 Q) = 0 := sing (Ideal.subset_span (by simp [Q]))
  simp only [Q, eval_planeConic] at zero
  simp [Q, planeConic_pderiv_zero] at dx
  simp [Q, planeConic_pderiv_one] at dy
  have dt : 2*a + b*pt 0 + c*pt 1 = 0 := by linear_combination 2*zero - pt 0*dx - pt 1*dy
  apply QuadraticMap.mem_radical_iff'.mpr
  constructor
  · simp [ternaryConic_apply]
    linear_combination zero
  · intro n
    simp [ternaryConic_apply, Matrix.vecHead, Matrix.vecTail]
    linear_combination zero + n 0*dt + n 1*dx + n 2*dy

end Resolution.Lipman
