import research.Resolution.DoubleLineBlowupChart

/-! Persistence of the distinguished affine chart in the double-line case.
After centering at a double root of a quadratic restricted cubic, a further blowup
has the same nonzero quadratic coefficient. This permits arbitrary translations of
the normal coordinate by a multiple of the exceptional parameter. -/

noncomputable section
namespace Resolution.Lipman
open Polynomial
variable {k : Type*} [Field k]

/-- Substitution x = T, y = r + TY, z = sT, in the polynomial ring k[Y][T]. -/
def doubleLinePlane (r s : k) : MvPolynomial (Fin 3) k →ₐ[k] (k[X])[X] :=
  MvPolynomial.aeval ![X, C (C r) + C X * X, C (C s) * X]

private theorem plane_linear (r s : k) (p : MvPolynomial (Fin 3) k) :
    ∃ d e f : k, (doubleLinePlane r s p).coeff 0 = C d ∧
      (doubleLinePlane r s p).coeff 1 = C e + C f * X := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a,0,0, ?_⟩
    simp [doubleLinePlane, Polynomial.algebraMap_apply]
  | add p q hp hq =>
    obtain ⟨a,b,c,hp0,hp1⟩ := hp
    obtain ⟨d,e,f,hq0,hq1⟩ := hq
    refine ⟨a+d,b+e,c+f, ?_⟩
    simp [map_add, coeff_add, hp0,hp1,hq0,hq1]
    ring
  | mul_X p i hp =>
    obtain ⟨a,b,c,hp0,hp1⟩ := hp
    rw [map_mul]
    fin_cases i
    · refine ⟨0,a,0, ?_⟩
      simp [doubleLinePlane, coeff_mul_X] at hp0 ⊢
      exact hp0
    · refine ⟨a*r,b*r,c*r+a, ?_⟩
      simp [doubleLinePlane, mul_coeff_one, hp0, hp1, mul_coeff_zero, add_mul, coeff_add] at hp0 hp1 ⊢
      ring
    · refine ⟨0,a*s,0, ?_⟩
      simp [doubleLinePlane, mul_coeff_one, mul_coeff_zero] at hp0 ⊢
      exact Or.inl hp0

/-- The restriction of the strict transform to the plane z/x = s. Its coefficient
of T is the new cubic on the reduced exceptional line in this chart. -/
def doubleLinePlaneTransform (r s a : k) (b c : MvPolynomial (Fin 3) k) : (k[X])[X] :=
  C (C (s^2)) + X * C (C a * X^2) + C (C s) * doubleLinePlane r s b + doubleLinePlane r s c

theorem doubleLinePlane_transform_eq (r s a : k) (b c : MvPolynomial (Fin 3) k) :
    doubleLinePlane r s (doubleLineChart (C a * (X-C r)^2) b c) =
      X^2 * doubleLinePlaneTransform r s a b c := by
  simp [doubleLineChart, doubleLinePlaneTransform, doubleLinePlane, Polynomial.algebraMap_apply]
  ring

/-- Neither the higher-order terms nor translation of z/x changes the quadratic
coefficient of the next restricted cubic. -/
theorem doubleLinePlane_transform_quadratic (r s a : k) (b c : MvPolynomial (Fin 3) k) :
    ∃ u v : k, (doubleLinePlaneTransform r s a b c).coeff 1 = C a * X^2 + C u * X + C v := by
  obtain ⟨_,e,f,_,hb⟩ := plane_linear r s b
  obtain ⟨_,g,j,_,hc⟩ := plane_linear r s c
  refine ⟨s*f+j,s*e+g, ?_⟩
  simp only [doubleLinePlaneTransform, coeff_add, coeff_X_mul, coeff_C_mul, coeff_C_zero,
    coeff_C_succ, zero_add, hb, hc, map_mul, map_add]
  ring

/-- Starting with any quadratic restricted cubic and its repeated coordinate, the
next restricted cubic has the same degree and leading coefficient. In particular
the next double point cannot be at infinity, since the reflected cubic has a
nonzero derivative there. -/
theorem doubleLinePlane_quadratic_step (h : k[X]) (deg : h.natDegree = 2)
    (r s : k) (repeatRoot : (X - C r)^2 ∣ h) (b c : MvPolynomial (Fin 3) k) :
    ∃ G : (k[X])[X], doubleLinePlane r s (doubleLineChart h b c) = X^2 * G ∧
      (G.coeff 1).natDegree = 2 ∧ (G.coeff 1).leadingCoeff = h.leadingCoeff ∧
      (reflect 3 (G.coeff 1)).derivative.eval 0 ≠ 0 := by
  obtain ⟨w, hw⟩ := repeatRoot
  have nh : h ≠ 0 := fun e ↦ by simp [e] at deg
  have nw : w ≠ 0 := fun e ↦ nh (by simp [hw,e])
  have d := deg
  rw [hw, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero r)) nw, natDegree_pow,
    natDegree_X_sub_C] at d
  let a := w.coeff 0
  have cw : w = C a := eq_C_of_natDegree_eq_zero (by omega)
  have na : a ≠ 0 := fun e ↦ nw (by simp [cw,e])
  have shape : h = C a * (X-C r)^2 := by rw [hw,cw,mul_comm]
  have lead : h.leadingCoeff = a := by
    rw [shape, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, (monic_X_sub_C r).leadingCoeff]
    simp
  let G := doubleLinePlaneTransform r s a b c
  obtain ⟨u,v,next⟩ := doubleLinePlane_transform_quadratic r s a b c
  change G.coeff 1 = _ at next
  refine ⟨G, by rw [shape]; exact doubleLinePlane_transform_eq r s a b c,
    by rw [next]; exact natDegree_quadratic na, by rw [next, leadingCoeff_quadratic na, lead], ?_⟩
  have top : (G.coeff 1).coeff 2 = a := by
    simp [next, coeff_add, coeff_C_mul, coeff_X_pow]
  simpa [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_reflect,
    revAt_le (by decide : 1 ≤ 3), top] using na

end Resolution.Lipman
