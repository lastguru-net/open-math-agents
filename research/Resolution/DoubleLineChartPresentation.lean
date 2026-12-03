import research.Resolution.DoubleLineBlowupChart
import research.Resolution.HypersurfaceBlowupStalk

/-! The double-line chart equation obtained from an arbitrary affine hypersurface
equation whose quadratic initial form is a square. -/

noncomputable section
namespace Resolution.Lipman
open Polynomial
variable {k : Type*} [Field k]
private abbrev P (k : Type*) [Field k] := MvPolynomial (Fin 3) k

private def lineRestriction : P k →ₐ[k] k[X] := MvPolynomial.aeval ![0,X,0]
private def chartPlane : P k →ₐ[k] (k[X])[X] := MvPolynomial.aeval ![X,C X,0]
/-- Restrict to the family of rays (T,YT,0) in the original coordinates. -/
def conePlane : P k →ₐ[k] (k[X])[X] := MvPolynomial.aeval ![X,C X * X,0]

private theorem cone_is_chart (p : P k) :
    conePlane p = chartPlane (firstBlowupSubstitution k p) := by
  suffices eq : (conePlane (k := k)).toRingHom = chartPlane.toRingHom.comp (firstBlowupSubstitution k) from
    RingHom.congr_fun eq p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [conePlane,chartPlane,firstBlowupSubstitution]
  · intro i
    fin_cases i <;> simp [conePlane,chartPlane,firstBlowupSubstitution]

theorem degree_cone (p : P k) : ∀ n, ((conePlane p).coeff n).natDegree ≤ n := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro n
    cases n <;> simp [conePlane, Polynomial.algebraMap_apply]
  | add p q hp hq =>
    intro n
    rw [map_add, coeff_add]
    exact (natDegree_add_le _ _).trans (max_le (hp n) (hq n))
  | mul_X p i hp =>
    intro n
    rw [map_mul]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
    · rw [show conePlane (MvPolynomial.X (0 : Fin 3) : P k) = X by simp [conePlane]]
      cases n with
      | zero => simp
      | succ n => rw [coeff_mul_X]; exact (hp n).trans (Nat.le_succ n)
    · rw [show conePlane (MvPolynomial.X (1 : Fin 3) : P k) = C X * X by simp [conePlane]]
      rw [← mul_assoc]
      cases n with
      | zero => simp
      | succ n =>
        rw [coeff_mul_X, coeff_mul_C]
        exact (natDegree_mul_le.trans (Nat.add_le_add (hp n) (le_of_eq natDegree_X)))
    · simp [conePlane]

/-- The restricted cubic on a double-line chart is fixed by the input polynomial. -/
theorem conePlane_chart_cubic (p : P k) (h : k[X]) (b c : P k)
    (eq : firstBlowupSubstitution k p = (MvPolynomial.X 0)^2 * doubleLineChart h b c) :
    (conePlane p).coeff 3 = h := by
  rw [cone_is_chart,eq,map_mul,map_pow]
  have xval : chartPlane (MvPolynomial.X (R := k) 0) = X := by simp [chartPlane]
  rw [xval,coeff_X_pow_mul _ 2 1]
  have scalar (t : k[X]) : (aeval (C (X : k[X]))) t = C t := by
    induction t using Polynomial.induction_on' with
    | add f g hf hg => simp [hf,hg]
    | monomial n a =>
      rw [aeval_monomial,← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      rfl
  simp [doubleLineChart,chartPlane,← aeval_algHom_apply,coeff_X_mul,scalar]

private theorem chart_constant (p : P k) : (chartPlane p).coeff 0 = lineRestriction p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [chartPlane,lineRestriction,Polynomial.algebraMap_apply]
  | add p q hp hq => simp [coeff_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, mul_coeff_zero, hp]
    congr 1
    fin_cases i <;> simp [chartPlane,lineRestriction]

private theorem split_line (p : P k) :
    ∃ b c : P k, p = aeval (MvPolynomial.X 1) (lineRestriction p) + MvPolynomial.X 2*b + MvPolynomial.X 0*c := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,0,by simp [lineRestriction, MvPolynomial.algebraMap_eq]⟩
  | add p q hp hq =>
    obtain ⟨b,c,hp⟩ := hp
    obtain ⟨d,e,hq⟩ := hq
    refine ⟨b+d,c+e, ?_⟩
    simp only [map_add]
    linear_combination hp + hq
  | mul_X p i hp =>
    obtain ⟨b,c,hp⟩ := hp
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
    · refine ⟨0,p, ?_⟩
      simp [lineRestriction,mul_comm]
    · refine ⟨b*MvPolynomial.X 1,c*MvPolynomial.X 1, ?_⟩
      simp only [map_mul]
      have ly : lineRestriction (MvPolynomial.X (1 : Fin 3) : P k) = X := by simp [lineRestriction]
      rw [ly,aeval_X]
      linear_combination hp * MvPolynomial.X 1
    · refine ⟨p,0, ?_⟩
      simp [lineRestriction,mul_comm]

/-- Every equation with quadratic part z² gives the explicit double-line chart.
The degree bound on the polynomial on the exceptional line follows from the
original equation and allows unrestricted higher-order terms. -/
theorem exists_doubleLineChart (F : P k)
    (initial : F - (MvPolynomial.X 2)^2 ∈ (MvPolynomial.idealOfVars (Fin 3) k)^3) :
    ∃ (h : k[X]) (b c : P k), h.natDegree ≤ 3 ∧ firstBlowupSubstitution k F =
      (MvPolynomial.X 0)^2 * doubleLineChart h b c := by
  obtain ⟨H,div⟩ := TernaryConicCoefficients.chart_cubic_divisible initial
  have eq : firstBlowupSubstitution k F - (MvPolynomial.X 0 * MvPolynomial.X 2)^2 =
      (MvPolynomial.X 0)^3 * H := by simpa [firstBlowupSubstitution] using div
  have plane : conePlane F = X^3 * chartPlane H := by
    have e := congrArg chartPlane eq
    rw [cone_is_chart]
    simpa [chartPlane] using e
  have coeff : (conePlane F).coeff 3 = lineRestriction H := by
    rw [plane]
    exact (coeff_X_pow_mul (chartPlane H) 3 0).trans (chart_constant H)
  obtain ⟨b,c,split⟩ := split_line H
  refine ⟨lineRestriction H,b,c,coeff ▸ degree_cone F 3, ?_⟩
  unfold doubleLineChart
  linear_combination eq + (MvPolynomial.X 0)^3 * split

private theorem on_exceptional_plane (h : k[X]) (b c : P k) :
    exceptionalPlaneRestriction k (doubleLineChart h b c) = (MvPolynomial.X 1)^2 := by
  simp [exceptionalPlaneRestriction, doubleLineChart]

private theorem coordinate_survives (h : k[X]) (b c : P k) :
    let π := Ideal.Quotient.mk (Ideal.span {doubleLineChart h b c})
    ¬ π (MvPolynomial.X 0) ∣ π (MvPolynomial.X 2) := by
  let T := k[X] ⧸ Ideal.span {(X : k[X])^2}
  let ρ := Ideal.Quotient.mk (Ideal.span {(X : k[X])^2})
  let ε := ρ X
  have sq : ε^2 = 0 := by
    rw [show ε = ρ X from rfl, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have nz : ε ≠ 0 := by
    intro zero
    have d := natDegree_le_of_dvd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp zero))
      (X_ne_zero (R := k))
    simp [natDegree_pow] at d
  let ev : P k →+* T := MvPolynomial.eval₂Hom (ρ.comp C) ![0,0,ε]
  have van : ev (doubleLineChart h b c) = 0 := by simp [ev,doubleLineChart,sq]
  let g := Ideal.Quotient.lift (Ideal.span {doubleLineChart h b c}) ev
    (fun _ hz => ((Ideal.span_singleton_le_iff_mem (RingHom.ker ev)).mpr van) hz)
  intro π div
  obtain ⟨v,hv⟩ := div
  have eq := congrArg g hv
  rw [map_mul] at eq
  change ev (MvPolynomial.X 2) = ev (MvPolynomial.X 0) * g v at eq
  exact nz (by simpa [ev] using eq)

/-- Normality of the affine chart forces its restricted cubic to be nonzero.
The nilpotent normal coordinate on the doubled line is witnessed by reduction
to k[t]/(t²). -/
theorem normal_doubleLineChart_nonzero (h : k[X]) (b c : P k)
    [IsDomain (P k ⧸ Ideal.span {doubleLineChart h b c})]
    [IsIntegrallyClosed (P k ⧸ Ideal.span {doubleLineChart h b c})] : h ≠ 0 := by
  let G := doubleLineChart h b c
  let π := Ideal.Quotient.mk (Ideal.span {G})
  let x := MvPolynomial.X (R := k) (0 : Fin 3)
  let y := MvPolynomial.X (R := k) (1 : Fin 3)
  let z := MvPolynomial.X (R := k) (2 : Fin 3)
  have prime : (Ideal.span {x}).IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero _)).mpr MvPolynomial.X_prime
  have survives : Ideal.Quotient.mk (Ideal.span {x}) G ≠ 0 := by
    intro zero
    obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp zero)
    have e := congrArg (exceptionalPlaneRestriction k) hv
    rw [on_exceptional_plane] at e
    simp [exceptionalPlaneRestriction,x] at e
  have xreg := parameter_regular_mod_strict_transform x G
    (mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero _)) (mem_nonZeroDivisors_iff_ne_zero.mpr survives)
  intro zero
  apply normal_doubleLine_restriction (π x) (π z) (π (aeval y h)) (π b) (π c)
    (mem_nonZeroDivisors_iff_ne_zero.mp xreg) (coordinate_survives h b c) (by
      change π z ^ 2 + π x * (π (aeval y h) + π z * π b + π x * π c) = 0
      calc
        _ = π (z^2 + x*(aeval y h + z*b + x*c)) := by simp only [map_add,map_mul,map_pow]
        _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self G))
  simp [zero]

end Resolution.Lipman
