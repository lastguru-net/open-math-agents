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

private def scaleRay : k[X] →ₐ[k] (k[X])[X] := aeval (C X * X)

private theorem scaleRay_coeff (h : k[X]) (n : ℕ) :
    (scaleRay h).coeff n = C (h.coeff n) * X^n := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simp [coeff_add,hp,hq,add_mul]
  | monomial m a =>
    rw [scaleRay,aeval_monomial,mul_pow,← mul_assoc]
    change (C (C a) * (C X)^m * X^m).coeff n = _
    rw [← C_pow,← C_mul,coeff_C_mul_X_pow,coeff_monomial]
    by_cases hm : n = m
    · simp [hm]
    · simp [hm,Ne.symm hm]

private theorem ray_taylor (r : k) (p : k[X]) :
    (aeval (C (C r) + C X * X)) p = scaleRay (taylor r p) := by
  have eq (w : k[X]) : scaleRay ((aeval (X+C r)) w) = aeval (C (C r) + C X * X) w := by
    rw [← aeval_algHom_apply]
    congr 1
    simp [scaleRay,add_comm]
  exact (by simpa [taylor_apply,comp_eq_aeval] using (eq p).symm)

/-- The quadratic coefficient on the next exceptional line is the second
Taylor coefficient at the old coordinate, in every characteristic. -/
theorem doubleLinePlane_cubic_from_taylor (r s : k) (h : k[X]) (b c : MvPolynomial (Fin 3) k) :
    ∃ u v : k, (doubleLinePlane r s (doubleLineChart h b c)).coeff 3 =
      C ((taylor r h).coeff 2)*X^2 + C u*X + C v := by
  obtain ⟨_,e,f,_,hb⟩ := plane_linear r s b
  obtain ⟨_,g,j,_,hc⟩ := plane_linear r s c
  refine ⟨s*f+j,s*e+g,?_⟩
  let ψ := doubleLinePlane r s
  have eq : ψ (doubleLineChart h b c) = C (C (s^2)) * X^2 +
      X * (scaleRay (taylor r h) + X * (C (C s)*ψ b + ψ c)) := by
    simp [ψ,doubleLineChart,doubleLinePlane,← aeval_algHom_apply,ray_taylor]
    ring
  change (ψ _).coeff 3 = _
  rw [eq]
  have vanish : ((X : (k[X])[X])^2).coeff 3 = 0 := by simp [coeff_X_pow]
  simp only [coeff_add,coeff_X_mul,coeff_C_mul,vanish,mul_zero,zero_add,scaleRay_coeff]
  change _ + (C s * (doubleLinePlane r s b).coeff 1 + (doubleLinePlane r s c).coeff 1) = _
  rw [hb,hc]
  simp only [map_add,map_mul]
  ring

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
