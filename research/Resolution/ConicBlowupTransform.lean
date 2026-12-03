import research.Resolution.ConicGoodCoordinate
import research.Resolution.ProjectiveConicScheme
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The affine point-blowup substitution for a polynomial surface double point.
The cubic and higher part contributes a multiple of the exceptional parameter
to the transformed equation. At a singular point of the original tangent conic,
the same binary quadratic part survives in the next tangent equation. -/

noncomputable section
namespace Resolution.Lipman
open MvPolynomial
universe u
variable {k : Type u} [Field k]
private abbrev R (k : Type u) [Field k] := MvPolynomial (Fin 3) k

/-- Substitution on the first chart of the blowup of affine three-space at the origin. -/
def firstBlowupSubstitution (k : Type u) [Field k] : MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 3) k :=
  eval₂Hom C ![X 0, X 0*X 1, X 0*X 2]

/-- Restriction of a chart equation to the exceptional plane. -/
def exceptionalPlaneRestriction (k : Type u) [Field k] : MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 2) k :=
  eval₂Hom C ![0, X 0, X 1]

namespace TernaryConicCoefficients
variable (q r : TernaryConicCoefficients k)

theorem chart_cubic_divisible {H : R k} (high : H ∈ idealOfVars (Fin 3) k ^ 3) :
    (X 0 : R k)^3 ∣ firstBlowupSubstitution k H := by
  let φ := firstBlowupSubstitution k
  let I : Ideal (R k) := Ideal.span {X 0}
  have bound : (idealOfVars (Fin 3) k).map φ ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change φ (X i) ∈ Ideal.span {X 0}
    rw [Ideal.mem_span_singleton]
    fin_cases i <;> simp [φ, firstBlowupSubstitution]
  have mem := Ideal.mem_map_of_mem φ high
  rw [Ideal.map_pow] at mem
  have H := (Ideal.pow_right_mono bound 3) mem
  rwa [show I ^ 3 = Ideal.span {(X 0 : R k)^3} from Ideal.span_singleton_pow _ _,
    Ideal.mem_span_singleton] at H

/-- The tangent equation in the coordinates of the first affine chart. -/
def chartTangent : R k :=
  C q.xx + C q.xy*X 1 + C q.xz*X 2 + C q.yy*X 1^2 + C q.yz*X 1*X 2 + C q.zz*X 2^2

theorem substitute_equation :
    firstBlowupSubstitution k q.equation = (X 0)^2*q.chartTangent := by
  simp [firstBlowupSubstitution, equation, chartTangent]
  ring

/-- Dividing the pullback of a double-point equation by the square of the exceptional
coordinate gives an equation restricting to the original tangent conic on the exceptional plane. -/
theorem exists_chart_transform {F : R k} (high : F - q.equation ∈ idealOfVars (Fin 3) k ^ 3) :
    ∃ G : R k, firstBlowupSubstitution k F = (X 0)^2*G ∧
      exceptionalPlaneRestriction k G = planeConic q.xx q.xy q.xz q.yy q.yz q.zz := by
  obtain ⟨H, diff⟩ := chart_cubic_divisible high
  rw [map_sub, substitute_equation] at diff
  refine ⟨q.chartTangent + X 0*H, ?_, ?_⟩
  · linear_combination diff
  · simp [exceptionalPlaneRestriction, chartTangent, planeConic]

private theorem binary_homogeneous (d e f : k) :
    (planeConic 0 0 0 d e f).IsHomogeneous 2 := by
  have h0 := isHomogeneous_X (R := k) (0 : Fin 2)
  have h1 := isHomogeneous_X (R := k) (1 : Fin 2)
  simpa [planeConic, mul_assoc] using
    ((((h0.pow 2).C_mul d).add ((h0.mul h1).C_mul e)).add ((h1.pow 2).C_mul f))

private theorem centered_coefficients (center : ![1, 0, 0] ∈ q.form.radical) :
    q.xx = 0 ∧ q.xy = 0 ∧ q.xz = 0 := by
  obtain ⟨zero, tr⟩ := QuadraticMap.mem_radical_iff'.mp center
  have h1 := tr ![0, 1, 0]
  have h2 := tr ![0, 0, 1]
  simp [form, ternaryConic_apply] at zero h1 h2
  exact ⟨zero, by linear_combination h1 - zero, by linear_combination h2 - zero⟩

private theorem restrict_cubic {H : R k} (high : H ∈ idealOfVars (Fin 3) k ^ 3) :
    exceptionalPlaneRestriction k H ∈ idealOfVars (Fin 2) k ^ 3 := by
  let φ := exceptionalPlaneRestriction k
  have bound : (idealOfVars (Fin 3) k).map φ ≤ idealOfVars (Fin 2) k := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change φ (X i) ∈ idealOfVars (Fin 2) k
    fin_cases i
    · simp [φ, exceptionalPlaneRestriction]
    · exact Ideal.subset_span ⟨0, by simp [φ, exceptionalPlaneRestriction]⟩
    · exact Ideal.subset_span ⟨1, by simp [φ, exceptionalPlaneRestriction]⟩
  have mem := Ideal.mem_map_of_mem φ high
  rw [Ideal.map_pow] at mem
  exact (Ideal.pow_right_mono bound 3) mem

/-- At a center with tangent direction `[1:0:0]`, a quadratic tangent equation of the
transformed hypersurface has the same binary part as the original conic. -/
theorem chart_transform_binary_part {F G : R k} (high : F - q.equation ∈ idealOfVars (Fin 3) k ^ 3)
    (center : ![1, 0, 0] ∈ q.form.radical) (chart : firstBlowupSubstitution k F = (X 0)^2*G)
    (tangent : G - r.equation ∈ idealOfVars (Fin 3) k ^ 3) :
    q.yy = r.yy ∧ q.yz = r.yz ∧ q.zz = r.zz := by
  obtain ⟨G', div, restriction⟩ := q.exists_chart_transform high
  have eq : G' = G := mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := k) (0 : Fin 3))) (div.symm.trans chart)
  subst G'
  obtain ⟨a,b,c⟩ := q.centered_coefficients center
  rw [a,b,c] at restriction
  have H := restrict_cubic tangent
  rw [map_sub, restriction] at H
  have atZero : exceptionalPlaneRestriction k r.equation = planeConic 0 0 0 r.yy r.yz r.zz := by
    simp [exceptionalPlaneRestriction, equation, planeConic]
  rw [atZero] at H
  have equal : planeConic 0 0 0 q.yy q.yz q.zz = planeConic 0 0 0 r.yy r.yz r.zz := by
    apply sub_eq_zero.mp
    apply MvPolynomial.ext
    intro m
    by_cases h : m.degree = 2
    · simpa only [coeff_zero] using (mem_pow_idealOfVars_iff' _ _).mp H m (by omega)
    · simpa only [coeff_zero] using ((binary_homogeneous q.yy q.yz q.zz).sub (binary_homogeneous r.yy r.yz r.zz)).coeff_eq_zero h
  exact (planeConic_coefficients equal).2.2.2

/-- A good coordinate at a centered polynomial double point stays good in every quadratic
transform on its chart, so every subsequent singular direction still lies on the same chart. -/
theorem good_coordinate_on_chart_transform {F G : R k} (high : F - q.equation ∈ idealOfVars (Fin 3) k ^ 3)
    (center : ![1, 0, 0] ∈ q.form.radical) (chart : firstBlowupSubstitution k F = (X 0)^2*G)
    (tangent : G - r.equation ∈ idealOfVars (Fin 3) k ^ 3)
    (good : GoodConicCoordinate q.form (LinearMap.proj 0)) :
    GoodConicCoordinate r.form (LinearMap.proj 0) := by
  obtain ⟨yy,yz,zz⟩ := q.chart_transform_binary_part r high center chart tangent
  exact q.good_coordinate_of_same_binary_part r yy yz zz good

end TernaryConicCoefficients
end Resolution.Lipman
