import research.Resolution.FormalDoubleLineSecondChart

/-! A triple root leaves a nonzero mixed term of degree four. If the persistent
direction moves to infinity at the next blowup, that term becomes a simple
zero of the next exceptional cubic. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry MvPowerSeries
universe u
variable (k : Type u) [Field k]

private theorem cone_coefficient (p : Poly k) (d : Fin 3 →₀ ℕ) (dz : d 2 = 0) :
    ((conePlane p).coeff (d 0 + d 1)).coeff (d 1) = MvPolynomial.coeff d p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.coeff_add,hp,hq]
  | monomial e a =>
    by_cases hz : e 2 = 0
    · rw [conePlane_monomial k _ _ hz,Polynomial.coeff_C_mul_X_pow,MvPolynomial.coeff_monomial]
      by_cases eq : e = d
      · subst e
        simp
      · rw [if_neg eq]
        split_ifs with total
        · rw [Polynomial.coeff_C_mul_X_pow,if_neg]
          intro same
          apply eq
          have h0 : e 0 = d 0 := by omega
          have h1 : e 1 = d 1 := same.symm
          have h2 : e 2 = d 2 := hz.trans dz.symm
          ext i
          fin_cases i <;> assumption
        · simp
    · have ne : e ≠ d := fun eq => hz (eq ▸ dz)
      simp [conePlane,MvPolynomial.aeval_monomial,Finsupp.prod_fintype,Fin.prod_univ_succ,
        hz,zero_pow,MvPolynomial.coeff_monomial,ne]

/-- At a triple root, the coefficient of x y³ survives every allowed
normal-coordinate shift of the divided equation. -/
theorem triple_root_chart_shape {F H : Series k} (a : k) (b c : Poly k) (r s : k)
    (presentation : firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 *
      doubleLineChart (Polynomial.C a * (Polynomial.X-Polynomial.C r)^3) b c)
    (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0 ^ 2 * H) :
    ∃ B D : Series k, shear k 0 s H = X 2^2 + C a * X 0 * X 1^3 + X 0 * X 2 * B + X 0^2 * D := by
  let ψ := (polyShear k 0 s).comp (translateLine k r)
  let p := doubleLineChart (Polynomial.C a * (Polynomial.X-Polynomial.C r)^3) b c
  obtain ⟨A,hA⟩ := centered_chart_expansion k p r presentation chart
  have eq : shear k 0 s H = ((ψ p : Poly k) : Series k) + X 0^2 * shear k 0 s A := by
    simp [hA,ψ,shear_polynomial]
  have poly : ψ p = (MvPolynomial.X 2 + MvPolynomial.C s * MvPolynomial.X 0)^2 +
      MvPolynomial.X 0*(MvPolynomial.C a * MvPolynomial.X 1^3 +
        (MvPolynomial.X 2 + MvPolynomial.C s * MvPolynomial.X 0)*ψ b + MvPolynomial.X 0 * ψ c) := by
    simp [ψ,p,polyShear,translateLine,doubleLineChart,MvPolynomial.algebraMap_eq]
  let b' : Series k := (ψ b : Poly k)
  let c' : Series k := (ψ c : Poly k)
  refine ⟨b'+2*C s,c' + shear k 0 s A + C s^2 + C s*b',?_⟩
  rw [eq,poly]
  simp only [MvPolynomial.coe_mul,MvPolynomial.coe_pow,MvPolynomial.coe_add,MvPolynomial.coe_C,MvPolynomial.coe_X]
  dsimp only [b',c']
  ring

/-- Blowing up the opposite point transforms the mixed term x y³ to x² y.
All the other terms besides z² are multiples of y z or y². -/
theorem opposite_triple_transform {F H : Series k} (a : k) (B D : Series k)
    (shape : F = X 2^2 + C a * X 0 * X 1^3 + X 0 * X 2 * B + X 0^2 * D)
    (chart : formalBlowupSubstitution k (shear k 0 0 (oppositeEquation k F)) = X 0^2*H) :
    ∃ B' D' : Series k, H = X 2^2 + C a * X 0^2 * X 1 + X 1*X 2*B' + X 1^2*D' := by
  let T := (formalBlowupSubstitution k).comp ((shear k 0 0).toAlgHom.comp (oppositeEquation k).toAlgHom)
  have vars (i : Fin 3) : T (X i) = ![X 0*X 1,X 0,X 0*X 2] i := by
    fin_cases i <;> simp [T,opposite_X,formalBlowupSubstitution_X]
  have scalar : T (C a) = C a := T.commutes a
  change T F = X 0^2*H at chart
  rw [shape] at chart
  simp only [map_add,map_mul,map_pow,vars,scalar] at chart
  have nz : (X 0 : Series k) ≠ 0 := by
    intro ht
    have e := congrArg (coeff (Finsupp.single (0 : Fin 3) 1) : Series k → k) ht
    simp at e
  refine ⟨T B,T D,mul_left_cancel₀ (pow_ne_zero 2 nz) ?_⟩
  change (X 0 * X 2)^2 + C a * (X 0*X 1)*X 0^3 + (X 0*X 1)*(X 0*X 2)*T B +
    (X 0*X 1)^2 * T D = X 0^2*H at chart
  linear_combination -chart

private theorem opposite_mixed_coeff {H : Series k} (a : k) (B D : Series k)
    (shape : H = X 2^2 + C a * X 0^2 * X 1 + X 1*X 2*B + X 1^2*D)
    (d : Fin 3 →₀ ℕ) (z : d 2 = 0) (y : d 1 < 2) :
    coeff d H = if d = Finsupp.single 0 2 + Finsupp.single 1 1 then a else 0 := by
  have vz (W : Series k) : coeff d (X 2*W) = 0 := X_dvd_iff.mp (dvd_mul_right _ _) d z
  have vy (W : Series k) : coeff d (X 1^2*W) = 0 := X_pow_dvd_iff.mp (dvd_mul_right _ _) d y
  rw [shape,show (X 2 : Series k)^2 = X 2 * X 2 by ring,
    show (X 1 : Series k)*X 2*B = X 2*(X 1*B) by ring,mul_assoc (C a)]
  simp only [map_add,vz,vy,zero_add,add_zero,coeff_C_mul]
  rw [X_pow_eq,X_def,monomial_mul_monomial,coeff_monomial]
  split <;> simp

/-- After a triple root and a further blowup at the opposite point, the
exceptional cubic vanishes simply at zero. Its derivative there is precisely
the nonzero coefficient of the original cube. -/
theorem triple_then_opposite_simple {F H J : Series k} (a : k) (b c : Poly k) (r s : k)
    (presentation : firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 *
      doubleLineChart (Polynomial.C a * (Polynomial.X-Polynomial.C r)^3) b c)
    (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0 ^ 2 * H)
    (second : formalBlowupSubstitution k (shear k 0 0 (oppositeEquation k (shear k 0 s H))) = X 0^2*J) :
    let g := (conePlane (truncTotal 4 J)).coeff 3
    g.eval 0 = 0 ∧ g.derivative.eval 0 = a := by
  obtain ⟨B,D,shape⟩ := triple_root_chart_shape k a b c r s presentation chart
  obtain ⟨B',D',next⟩ := opposite_triple_transform k a B D shape second
  let d : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  let t : Fin 3 →₀ ℕ := Finsupp.single 0 3
  have co (m : Fin 3 →₀ ℕ) (z : m 2 = 0) (y : m 1 < 2) (low : m.degree < 4) :=
    (cone_coefficient k (truncTotal 4 J) m z).trans
      ((coeff_truncTotal J low).trans (opposite_mixed_coeff k a B' D' next m z y))
  have top := co d (by simp [d]) (by simp [d]) (by simp [d])
  have zero := co t (by simp [t]) (by simp [t]) (by simp [t])
  have ne : t ≠ d := by
    intro eq
    have e := DFunLike.congr_fun eq (1 : Fin 3)
    simp [t,d] at e
  intro g
  rw [← Polynomial.coeff_zero_eq_eval_zero,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative]
  simp only [zero_add]
  constructor
  · simpa [g,t,d,show Finsupp.single (0 : Fin 3) 3 ≠ Finsupp.single 0 2 + Finsupp.single 1 1 from ne] using zero
  · simpa [g,d] using top

private theorem opposite_normal_shift {J : Series k} (a : k) (B D : Series k)
    (shape : J = X 2^2 + C a * X 0^2 * X 1 + X 1*X 2*B + X 1^2*D) (t : k)
    (normalized : truncTotal 3 (shear k 0 t J) = (MvPolynomial.X 2)^2) : t = 0 := by
  let T := shear k 0 t
  have split : T J = C (t^2)*X 0^2 + X 1*(C a*X 0^2 + (X 2 + C t*X 0)*T B + X 1*T D) +
      X 2*(X 2 + 2*C t*X 0) := by
    rw [shape]
    simp only [map_add,map_mul,map_pow,T,shear_X]
    have scalar : shear k 0 t (C a) = C a := (shear k 0 t).commutes a
    simp [scalar]
    ring
  let m := Finsupp.single (0 : Fin 3) 2
  have van (i : Fin 3) (nz : i ≠ 0) (W : Series k) : coeff m (X i*W) = 0 :=
    X_dvd_iff.mp (dvd_mul_right _ _) m (by simp [m,Finsupp.single_eq_of_ne nz])
  have left : coeff m (T J) = t^2 := by
    rw [split,map_add,map_add,van 1 (by decide),van 2 (by decide),add_zero,add_zero,coeff_C_mul,coeff_X_pow]
    simp [m]
  have eq := congrArg (MvPolynomial.coeff m) normalized
  rw [coeff_truncTotal _ (by simp [m]),left] at eq
  have right : MvPolynomial.coeff m ((MvPolynomial.X 2 : Poly k)^2) = 0 := by
    rw [← MvPolynomial.coeff_coe,MvPolynomial.coe_pow,MvPolynomial.coe_X,pow_two,van 2 (by decide)]
  rw [right] at eq
  simpa using eq

/-- After normalization at the opposite point the same simple root survives.
In particular, a third triple root cannot be the only projective zero of the
new nonzero cubic. -/
theorem normalized_triple_then_opposite {F H J : Series k} (a : k) (b c : Poly k) (r s t : k)
    (presentation : firstBlowupSubstitution k (truncTotal 4 F) = MvPolynomial.X 0 ^ 2 *
      doubleLineChart (Polynomial.C a * (Polynomial.X-Polynomial.C r)^3) b c)
    (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0 ^ 2 * H)
    (second : formalBlowupSubstitution k (shear k 0 0 (oppositeEquation k (shear k 0 s H))) = X 0^2*J)
    (normalized : truncTotal 3 (shear k 0 t J) = (MvPolynomial.X 2)^2) :
    let g := (conePlane (truncTotal 4 (shear k 0 t J))).coeff 3
    t = 0 ∧ g.eval 0 = 0 ∧ g.derivative.eval 0 = a := by
  obtain ⟨B,D,shape⟩ := triple_root_chart_shape k a b c r s presentation chart
  obtain ⟨B',D',next⟩ := opposite_triple_transform k a B D shape second
  obtain rfl := opposite_normal_shift k a B' D' next t normalized
  simpa only [shear_zero,true_and] using
    (show (0:k) = 0 ∧ _ from ⟨rfl,triple_then_opposite_simple k a b c r s presentation chart second⟩)

end Resolution.Lipman.FormalPointChart
