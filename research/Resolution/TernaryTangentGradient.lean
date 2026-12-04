import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.CrossProduct

/-! In characteristic dividing the degree, a ternary homogeneous form with
nonzero differential has at least two independent gradient coefficient rows.
Their common nullspace bounds all persistent directions over every extension. -/

noncomputable section
namespace Resolution.PointTransform
open MvPolynomial Matrix
open scoped Matrix
universe u v
variable {k : Type u} [Field k]

/-- Coefficients of one monomial in the three ordinary partial derivatives. -/
def gradientRow (H : MvPolynomial (Fin 3) k) (d : Fin 3 →₀ ℕ) (i : Fin 3) : k :=
  coeff d (pderiv i H)

private theorem proportional_of_cross_zero {u v : Fin 3 → k} (hu : u ≠ 0) (h : u ⨯₃ v = 0) :
    ∃ t : k, v = t • u := by
  have fail : ¬ LinearIndependent k ![u,v] := fun yes => (crossProduct_ne_zero_iff_linearIndependent.mpr yes) h
  rw [LinearIndependent.pair_iff' hu] at fail
  push Not at fail
  obtain ⟨a,eq⟩ := fail
  exact ⟨a,eq.symm⟩

/-- Euler's relation rules out a nonzero rank-one gradient when the
characteristic divides the degree, even over a finite field. -/
theorem two_gradient_rows (H : MvPolynomial (Fin 3) k) (m : ℕ) (hom : H.IsHomogeneous m)
    (van : (m : k) = 0) (active : ∃ i, pderiv i H ≠ 0) :
    ∃ d e, gradientRow H d ⨯₃ gradientRow H e ≠ 0 := by
  classical
  obtain ⟨i,ni⟩ := active
  obtain ⟨d,hd⟩ := MvPolynomial.support_nonempty.mpr ni
  let a := gradientRow H d
  have ai : a i ≠ 0 := mem_support_iff.mp hd
  have non : a ≠ 0 := fun h => ai (congrFun h i)
  by_contra! no
  have rel (j : Fin 3) : C (a i)*pderiv j H = C (a j)*pderiv i H := by
    ext e
    obtain ⟨t,ht⟩ := proportional_of_cross_zero non (no d e)
    have eq (l : Fin 3) : coeff e (pderiv l H) = t*a l := congrFun ht l
    rw [coeff_C_mul,coeff_C_mul,eq,eq]
    ring
  have eu := hom.sum_X_mul_pderiv
  have ev : (m : MvPolynomial (Fin 3) k) = 0 := by rw [← map_natCast (C : k →+* _) m,van,map_zero]
  rw [nsmul_eq_mul,ev,zero_mul] at eu
  have prod : (∑ j : Fin 3, X j*C (a j)) * pderiv i H = 0 := by
    calc
      _ = ∑ j : Fin 3, X j*(C (a j)*pderiv i H) := by rw [Finset.sum_mul]; simp only [mul_assoc]
      _ = C (a i) * (∑ j : Fin 3, X j*pderiv j H) := by
        simp_rw [← rel,Finset.mul_sum,mul_left_comm (C (a i))]
      _ = 0 := by rw [eu,mul_zero]
  have lin := (mul_eq_zero.mp prod).resolve_right ni
  have eval := congrArg (MvPolynomial.eval (Pi.single i (1 : k))) lin
  simp [Pi.single_apply] at eval
  exact ai eval

/-- One fixed line over the original field contains every vector killing the
differential of the form over any field extension. -/
theorem ternary_gradient_line (H : MvPolynomial (Fin 3) k) (m : ℕ) (hom : H.IsHomogeneous m)
    (van : (m : k) = 0) (active : ∃ i, pderiv i H ≠ 0) :
    ∃ w : Fin 3 → k, w ≠ 0 ∧ ∀ (K : Type v) [Field K] (φ : k →+* K) (v : Fin 3 → K),
      (∑ i : Fin 3, C (v i)*pderiv i (map φ H) = 0) → ∃ t : K, v = t • (φ ∘ w) := by
  classical
  obtain ⟨d,e,nz⟩ := two_gradient_rows H m hom van active
  let a := gradientRow H d
  let b := gradientRow H e
  refine ⟨a ⨯₃ b,nz,?_⟩
  intro K _ φ v kills
  have dot (s : Fin 3 →₀ ℕ) : (φ ∘ gradientRow H s) ⬝ᵥ v = 0 := by
    have eq := congrArg (coeff s) kills
    simpa only [dotProduct,Function.comp_apply,gradientRow,coeff_sum,coeff_C_mul,pderiv_map,coeff_map,
      coeff_zero,mul_comm] using eq
  have cross : (φ ∘ a) ⨯₃ (φ ∘ b) = φ ∘ (a ⨯₃ b) := by
    ext l
    fin_cases l <;> simp [cross_apply,Function.comp_def]
  have non : φ ∘ (a ⨯₃ b) ≠ 0 := by
    intro z
    apply nz
    funext l
    exact φ.injective ((congrFun z l).trans φ.map_zero.symm)
  apply proportional_of_cross_zero non
  rw [← cross,cross_cross_eq_smul_sub_smul,dot d,dot e,zero_smul,zero_smul,sub_self]

end Resolution.PointTransform
