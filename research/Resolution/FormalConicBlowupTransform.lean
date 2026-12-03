import research.Resolution.ConicBlowupTransform
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! Quadratic transforms of complete equicharacteristic hypersurface equations
in three variables. To recover the quadratic part after division by the square
of the exceptional coordinate, it suffices to truncate the input in degree four. -/

noncomputable section
namespace Resolution.Lipman
open MvPowerSeries
universe u
variable {k : Type u} [Field k]
private abbrev Series (k : Type u) [Field k] := MvPowerSeries (Fin 3) k
private abbrev Poly (k : Type u) [Field k] := MvPolynomial (Fin 3) k

private def blowupVariables (k : Type u) [Field k] : Fin 3 → Series k :=
  ![X 0, X 0*X 1, X 0*X 2]

private theorem chart_variables_constant_zero (i : Fin 3) :
    constantCoeff (blowupVariables k i) = 0 := by
  fin_cases i <;> simp [blowupVariables]

private theorem can_substitute : HasSubst (blowupVariables k) :=
  hasSubst_of_constantCoeff_zero chart_variables_constant_zero

/-- Substitution on the completed first point-blowup chart. -/
def formalBlowupSubstitution (k : Type u) [Field k] : MvPowerSeries (Fin 3) k →ₐ[k] MvPowerSeries (Fin 3) k :=
  substAlgHom (R := k) can_substitute

theorem formalBlowupSubstitution_X (i : Fin 3) :
    formalBlowupSubstitution k (X i) = ![X 0, X 0*X 1, X 0*X 2] i := by
  exact substAlgHom_X (R := k) (can_substitute (k := k)) i

theorem formalBlowupSubstitution_polynomial (P : Poly k) :
    formalBlowupSubstitution k (P : Series k) = (firstBlowupSubstitution k P : Poly k) := by
  rw [formalBlowupSubstitution, substAlgHom_coe]
  induction P using MvPolynomial.induction_on with
  | C a => simp [firstBlowupSubstitution, ← c_eq_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.coe_mul, hp, MvPolynomial.aeval_X]
    fin_cases i <;> simp [blowupVariables, firstBlowupSubstitution]

private theorem coefficient_from_truncation (F : Series k) (n : ℕ) {d : Fin 3 →₀ ℕ} (low : d.degree < n) :
    coeff d (formalBlowupSubstitution k F) =
      coeff d ((firstBlowupSubstitution k (truncTotal n F) : Poly k) : Series k) := by
  have eq := truncTotal_subst_eq_truncTotal_truncTotal_subst (f := F) (k := n)
    (chart_variables_constant_zero (k := k))
  simp only [← substAlgHom_apply (can_substitute (k := k))] at eq
  change truncTotal n (formalBlowupSubstitution k F) =
    truncTotal n (formalBlowupSubstitution k (truncTotal n F)) at eq
  rw [formalBlowupSubstitution_polynomial] at eq
  have h := congrArg (MvPolynomial.coeff d) eq
  simpa only [coeff_truncTotal _ low] using h

private theorem polynomial_axis_coeff (p : Poly k) (n : ℕ) :
    MvPolynomial.coeff (Finsupp.single 0 n) (firstBlowupSubstitution k p) =
      MvPolynomial.coeff (Finsupp.single 0 n) p := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C a => simp [firstBlowupSubstitution]
  | add p r hp hr => simp [hp,hr]
  | mul_X p i hp =>
    rw [map_mul]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
    · have h : firstBlowupSubstitution k (MvPolynomial.X 0) = MvPolynomial.X 0 := by
        simp [firstBlowupSubstitution]
      rw [h]
      cases n with
      | zero => simp [MvPolynomial.coeff_mul_X']
      | succ n => simp only [Finsupp.single_add,MvPolynomial.coeff_mul_X,hp]
    · have h : firstBlowupSubstitution k (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
        simp [firstBlowupSubstitution]
      rw [h,← mul_assoc]
      simp [MvPolynomial.coeff_mul_X',Finsupp.mem_support_iff]
    · have h : firstBlowupSubstitution k (MvPolynomial.X 2) = MvPolynomial.X 0 * MvPolynomial.X 2 := by
        simp [firstBlowupSubstitution]
      rw [h,← mul_assoc]
      simp [MvPolynomial.coeff_mul_X',Finsupp.mem_support_iff]

/-- On the centered axis the quadratic transform shifts every input coefficient
down by two powers. In particular its linear coefficient is the original cubic coefficient. -/
theorem formal_transform_axis_coeff {F G : Series k}
    (chart : formalBlowupSubstitution k F = (X 0)^2*G) (n : ℕ) :
    coeff (Finsupp.single 0 n) G = coeff (Finsupp.single 0 (2+n)) F := by
  let d : Fin 3 →₀ ℕ := Finsupp.single 0 (2+n)
  have low : d.degree < 2+n+1 := by simp [d]
  have h := coefficient_from_truncation F (2+n+1) low
  rw [MvPolynomial.coeff_coe,polynomial_axis_coeff,coeff_truncTotal _ low] at h
  rw [chart,X_pow_eq] at h
  simpa only [d,Finsupp.single_add,coeff_add_monomial_mul,one_mul] using h

private theorem truncation_has_tangent (F : Series k) {q : TernaryConicCoefficients k}
    (tangent : truncTotal 3 F = q.equation) {n : ℕ} (hn : 3 ≤ n) :
    truncTotal n F - q.equation ∈ MvPolynomial.idealOfVars (Fin 3) k ^ 3 := by
  apply (MvPolynomial.mem_pow_idealOfVars_iff' _ _).mpr
  intro d hd
  rw [← tangent, MvPolynomial.coeff_sub, coeff_truncTotal _ (lt_of_lt_of_le hd hn), coeff_truncTotal _ hd, sub_self]

namespace TernaryConicCoefficients
variable (q r : TernaryConicCoefficients k)

/-- The pullback of a formal double-point equation has a unique quotient by the square
of the exceptional parameter, for arbitrary higher-order terms. -/
theorem exists_unique_formal_chart_transform {F : Series k} (tangent : truncTotal 3 F = q.equation) :
    ∃! G : Series k, formalBlowupSubstitution k F = (X 0)^2*G := by
  have divides : (X 0 : Series k)^2 ∣ formalBlowupSubstitution k F := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    let n := max 3 (d.degree + 1)
    have low : d.degree < n := by dsimp [n]; omega
    obtain ⟨G, exactDiv, _⟩ := q.exists_chart_transform (truncation_has_tangent F tangent (le_max_left 3 (d.degree+1)))
    rw [coefficient_from_truncation F n low]
    have div : (X 0 : Series k)^2 ∣ ((firstBlowupSubstitution k (truncTotal n F) : Poly k) : Series k) :=
      ⟨G, by simpa only [MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X] using
        congrArg MvPolynomial.toMvPowerSeries exactDiv⟩
    exact X_pow_dvd_iff.mp div d hd
  obtain ⟨G, eq⟩ := divides
  refine ⟨G, eq, fun H h => ?_⟩
  have nz : (X 0 : Series k) ≠ 0 := by
    intro zero
    have := congrArg (coeff (Finsupp.single (0 : Fin 3) 1) : Series k → k) zero
    simp at this
  exact mul_left_cancel₀ (pow_ne_zero _ nz) (h.symm.trans eq)

/-- The binary part of the tangent equation survives the blowup of a formal surface double
point at a centered singular direction. -/
theorem formal_chart_transform_binary_part {F G : Series k} (initial : truncTotal 3 F = q.equation)
    (center : ![1, 0, 0] ∈ q.form.radical) (chart : formalBlowupSubstitution k F = (X 0)^2*G)
    (next : truncTotal 3 G = r.equation) :
    q.yy = r.yy ∧ q.yz = r.yz ∧ q.zz = r.zz := by
  have high := truncation_has_tangent F initial (by decide : 3 ≤ 5)
  obtain ⟨G', div, _⟩ := q.exists_chart_transform high
  refine q.chart_transform_binary_part r high center div ?_
  apply (MvPolynomial.mem_pow_idealOfVars_iff' _ _).mpr
  intro d hd
  let m := Finsupp.single (0 : Fin 3) 2 + d
  have low : m.degree < 5 := by simp [m]; omega
  have eq := coefficient_from_truncation F 5 low
  rw [chart, div, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X, X_pow_eq] at eq
  simp only [m, coeff_add_monomial_mul, one_mul, MvPolynomial.coeff_coe] at eq
  rw [MvPolynomial.coeff_sub, ← next, coeff_truncTotal _ hd, eq, sub_self]

/-- At each centered formal quadratic transform with a quadratic tangent equation the same
coordinate remains good, including in positive characteristic. -/
theorem good_coordinate_on_formal_chart_transform {F G : Series k} (initial : truncTotal 3 F = q.equation)
    (center : ![1, 0, 0] ∈ q.form.radical) (chart : formalBlowupSubstitution k F = (X 0)^2*G)
    (next : truncTotal 3 G = r.equation) (good : GoodConicCoordinate q.form (LinearMap.proj 0)) :
    GoodConicCoordinate r.form (LinearMap.proj 0) := by
  obtain ⟨yy,yz,zz⟩ := q.formal_chart_transform_binary_part r initial center chart next
  exact q.good_coordinate_of_same_binary_part r yy yz zz good

end TernaryConicCoefficients
end Resolution.Lipman
