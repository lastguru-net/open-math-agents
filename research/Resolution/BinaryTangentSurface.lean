import research.Resolution.SplitASurface

/-! Resolution by point blowups of quadratic surface equations with a
nondegenerate binary part, including conjugate tangent planes. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable {k : Type u} [Field k]

/-- The coefficients of a binary quadratic form in the second and third
parameters. -/
structure BinaryQuadratic (k : Type u) where
  a : k
  b : k
  c : k

namespace BinaryQuadratic
variable (q : BinaryQuadratic k)

/-- The discriminant of the binary quadratic form. -/
def disc : k := q.b^2-4*q.a*q.c

/-- The associated form over a coefficient algebra. -/
def eval {S : Type*} [CommRing S] [Algebra k S] (y z : S) : S :=
  algebraMap k S q.a*y^2+algebraMap k S q.b*y*z+algebraMap k S q.c*z^2

private def conic (t : k) : TernaryConicCoefficients k := ⟨t,0,0,q.a,q.b,q.c⟩

private theorem transverse (d : q.disc ≠ 0) (t : k) {w : Fin 3 → k} (h : w ∈ (q.conic t).form.radical) :
    w 1 = 0 ∧ w 2 = 0 := by
  obtain ⟨val,polar⟩ := QuadraticMap.mem_radical_iff'.mp h
  have y := polar ![0,1,0]
  have z := polar ![0,0,1]
  simp [conic,TernaryConicCoefficients.form,ternaryConic_apply] at val y z
  change t*(w 0*w 0)+q.a*(w 1*w 1)+q.b*(w 1*w 2)+q.c*(w 2*w 2) = 0 at val
  change t*(w 0*w 0)+q.a*((w 1+1)*(w 1+1))+q.b*((w 1+1)*w 2)+q.c*(w 2*w 2) = q.a at y
  change t*(w 0*w 0)+q.a*(w 1*w 1)+q.b*(w 1*(w 2+1))+q.c*((w 2+1)*(w 2+1)) = q.c at z
  have sy : 2*q.a*w 1+q.b*w 2 = 0 := by linear_combination y-val
  have sz : q.b*w 1+2*q.c*w 2 = 0 := by linear_combination z-val
  constructor
  · apply (mul_eq_zero.mp (show q.disc * w 1 = 0 by unfold disc; linear_combination q.b*sz-2*q.c*sy)).resolve_left d
  · apply (mul_eq_zero.mp (show q.disc * w 2 = 0 by unfold disc; linear_combination q.b*sy-2*q.a*sz)).resolve_left d

private theorem ordinary (disc : q.disc ≠ 0) {t : k} (nt : t ≠ 0) : (q.conic t).form.radical = ⊥ := by
  apply le_bot_iff.mp
  intro w h
  obtain ⟨y,z⟩ := q.transverse disc _ h
  have zero := (QuadraticMap.mem_radical_iff'.mp h).1
  simp [conic,TernaryConicCoefficients.form,ternaryConic_apply,y,z,nt] at zero
  change w = 0
  funext i
  fin_cases i <;> simp_all

private theorem nondouble (nd : q.disc ≠ 0) : ¬ (q.conic 0).IsDoubleLine := by
  rintro ⟨j,l,e⟩
  let y : Fin 3 → k := ![0,1,0]
  let z : Fin 3 → k := ![0,0,1]
  have a : q.a = j*(l y)^2 := by simpa [conic,TernaryConicCoefficients.form,ternaryConic_apply,y] using e y
  have c : q.c = j*(l z)^2 := by simpa [conic,TernaryConicCoefficients.form,ternaryConic_apply,z] using e z
  have both : q.a+q.b+q.c = j*(l y+l z)^2 := by
    have sum := e (y+z)
    rw [l.map_add] at sum
    simpa [conic,TernaryConicCoefficients.form,ternaryConic_apply,y,z] using sum
  have b : q.b = 2*j*l y*l z := by linear_combination both-a-c
  apply nd
  rw [disc,a,b,c]
  ring

/-- Equation with a nondegenerate quadratic part in y,z and an arbitrary
unit multiplying the power of x. -/
def equation (n : ℕ) (W : Series k) : Series k := q.eval (X 1) (X 2) + X 0^n*W

private theorem transform (n : ℕ) (W : Series k) :
    formalBlowupSubstitution k (q.equation (n+2) W) =
      X 0^2 * q.equation n (formalBlowupSubstitution k W) := by
  simp [equation,eval,formalBlowupSubstitution_X,pow_add]
  ring

private theorem conic_trunc (t : k) :
    truncTotal 3 ((q.conic t).equation : Series k) = (q.conic t).equation := by
  apply (truncTotal_coe_eq_self_iff _ (by decide : 3 ≠ 0)).mpr
  apply lt_of_le_of_lt _ (by decide : 2 < 3)
  let h (i : Fin 3) := MvPolynomial.isHomogeneous_X (R := k) i
  apply MvPolynomial.IsHomogeneous.totalDegree_le
  simpa [conic,TernaryConicCoefficients.equation,mul_assoc] using
    (((((h 0).pow 2).C_mul t).add (((h 1).pow 2).C_mul q.a)).add
      (((h 1).mul (h 2)).C_mul q.b)).add (((h 2).pow 2).C_mul q.c)

private theorem conic_coe (t : k) : ((q.conic t).equation : Series k) =
    C t*X 0^2+q.eval (X 1) (X 2) := by
  simp [conic,eval,TernaryConicCoefficients.equation, MvPolynomial.coe_add,
    MvPolynomial.coe_mul,MvPolynomial.coe_pow,MvPolynomial.coe_C,MvPolynomial.coe_X,← MvPowerSeries.c_eq_algebraMap]
  ring

private theorem truncate_congr {F G : Series k} (h : F-G ∈ maximalIdeal (Series k)^3) :
    truncTotal 3 F = truncTotal 3 G := by
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at h
  ext d
  rw [coeff_truncTotal_eq_ite,coeff_truncTotal_eq_ite]
  split_ifs with hd
  · have eq := coeff_of_lt_order (f := F-G) (d := d) (lt_of_lt_of_le (by exact_mod_cast hd) h)
    simpa only [map_sub,sub_eq_zero] using eq
  · rfl

private theorem tangent_two (W : Series k) :
    truncTotal 3 (q.equation 2 W) = (q.conic (constantCoeff W)).equation := by
  rw [← q.conic_trunc (constantCoeff W)]
  apply truncate_congr
  rw [q.conic_coe,equation]
  have tail : W-C (constantCoeff W) ∈ maximalIdeal (Series k) := by
    change ¬ IsUnit _
    rw [isUnit_iff_constantCoeff,map_sub,constantCoeff_C,sub_self]
    exact not_isUnit_zero
  have sq := Ideal.pow_mem_pow (variable_mem k 0) 2
  rw [show maximalIdeal (Series k)^3 = maximalIdeal (Series k)^2 * maximalIdeal (Series k) from pow_succ _ 2]
  convert Ideal.mul_mem_mul sq tail using 1
  ring

private theorem tangent_high (n : ℕ) (W : Series k) :
    truncTotal 3 (q.equation (n+3) W) = (q.conic 0).equation := by
  rw [← q.conic_trunc 0]
  apply truncate_congr
  rw [q.conic_coe,equation]
  simp only [map_zero,zero_mul,zero_add,add_sub_cancel_left]
  apply Ideal.mul_mem_right
  exact Ideal.pow_le_pow_right (by omega : 3 ≤ n+3) (Ideal.pow_mem_pow (variable_mem k 0) _)

private theorem linear (W : Series k) (unit : IsUnit W) :
    q.equation 1 W ∉ maximalIdeal (Series k)^2 := by
  have mem (i j : Fin 3) : (X i*X j : Series k) ∈ maximalIdeal (Series k)^2 :=
    pow_two (maximalIdeal (Series k)) ▸ Ideal.mul_mem_mul (variable_mem k i) (variable_mem k j)
  let I := maximalIdeal (Series k)^2
  have quad : q.eval (X 1) (X 2) ∈ I := by
    unfold eval
    simp only [pow_two,mul_assoc]
    exact I.add_mem (I.add_mem (I.mul_mem_left _ (mem 1 1)) (I.mul_mem_left _ (mem 1 2))) (I.mul_mem_left _ (mem 2 2))
  intro h
  change q.eval (X 1) (X 2) + X 0^1*W ∈ I at h
  have xw : X 0*W ∈ I := by simpa [pow_one] using I.sub_mem h quad
  obtain ⟨w,rfl⟩ := unit
  have x : X 0 ∈ I := by simpa [mul_assoc] using I.mul_mem_right (↑w⁻¹ : Series k) xw
  change X 0 ∈ (maximalIdeal (MvPowerSeries (Fin 3) k))^2 at x
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at x
  have zero := coeff_of_lt_order (d := Finsupp.single (0 : Fin 3) 1) (lt_of_lt_of_le (by norm_num [Finsupp.degree_single]) x)
  simp at zero

/-- Blowing up the singular point reduces the exponent by two, over the
original field even when the binary tangent form does not split there. -/
theorem regular_fibers_equation [PerfectField k] (nd : q.disc ≠ 0) (n : ℕ)
    (W : Series k) (unit : IsUnit W) : RegularFormalFibers (n/2) k (q.equation (n+2) W) := by
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    match n with
    | 0 =>
      exact regular_formal_fiber_of_ordinary_double_point k _ _ (q.tangent_two W)
        (q.ordinary nd (isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp unit)))
    | 1 =>
      intro p hp
      have child := singular_child_on_axis k _ _ _ (q.tangent_high 0 W) (q.nondouble nd) rfl
        (fun _ rad => q.transverse nd 0 rad) (q.transform 1 W) p hp
      exact q.linear _ (unit.map (formalBlowupSubstitution k)) child.2
    | n+2 =>
      rw [show (n+2)/2 = n/2+1 by omega]
      intro p hp
      have child := singular_child_on_axis k _ _ _ (q.tangent_high (n+1) W) (q.nondouble nd) rfl
        (fun _ rad => q.transverse nd 0 rad) (q.transform (n+2) W) p hp
      exact ⟨k,inferInstance,_,child.1,ih n (by omega) _ (unit.map (formalBlowupSubstitution k))⟩


end BinaryQuadratic
end Resolution.Lipman.FormalPointChart
