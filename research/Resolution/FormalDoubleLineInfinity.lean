import research.Resolution.FormalDoubleLinePersistence
import Mathlib.RingTheory.MvPowerSeries.Rename

/-! The two affine charts on the exceptional line see the same binary cubic.
Exchanging the roles of the first two parameters reflects it in degree three. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry MvPowerSeries
universe u
variable (k : Type u) [Field k]

private def swapXY : Fin 3 ≃ Fin 3 := Equiv.swap 0 1

/-- Write a surface equation using y as the first blowup parameter. -/
def oppositeEquation : Series k ≃ₐ[k] Series k := renameEquiv k swapXY

theorem opposite_X (i : Fin 3) : oppositeEquation k (X i) = ![X 1,X 0,X 2] i := by
  fin_cases i <;> simp [oppositeEquation,swapXY,Equiv.swap_apply_def]

private theorem trunc_rename (e : Fin 3 ≃ Fin 3) (F : Series k) (n : ℕ) :
    truncTotal n (renameEquiv k e F) = MvPolynomial.rename e (truncTotal n F) := by
  ext d
  obtain ⟨m,rfl⟩ := Finsupp.mapDomain_surjective e.surjective d
  rw [MvPolynomial.coeff_rename_mapDomain _ e.injective]
  by_cases low : m.degree < n
  · rw [coeff_truncTotal _ (by simpa using low),coeff_truncTotal _ low]
    simpa [Finsupp.embDomain_eq_mapDomain] using coeff_embDomain_rename e.toEmbedding F m
  · rw [coeff_truncTotal_eq_zero _ (by simpa using (by omega : n ≤ m.degree)),
      coeff_truncTotal_eq_zero _ (by omega)]

private def oppositePlane : Poly k →ₐ[k] Polynomial (Polynomial k) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X * Polynomial.X,Polynomial.X,0]

private theorem cone_rename (p : Poly k) :
    conePlane (MvPolynomial.rename swapXY p) = oppositePlane k p := by
  suffices eq : (conePlane (k := k)).comp (MvPolynomial.rename swapXY) = oppositePlane k from
    DFunLike.congr_fun eq p
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [conePlane,oppositePlane,swapXY,Equiv.swap_apply_def]

theorem conePlane_monomial (d : Fin 3 →₀ ℕ) (a : k) (hz : d 2 = 0) :
    conePlane (MvPolynomial.monomial d a) =
      Polynomial.C (Polynomial.C a * Polynomial.X^(d 1)) * Polynomial.X^(d 0 + d 1) := by
  simp [conePlane,MvPolynomial.aeval_monomial,Finsupp.prod_fintype,Fin.prod_univ_succ,
    hz,Polynomial.algebraMap_apply,pow_add,mul_pow]
  ring

private theorem cone_reflect (p : Poly k) (n : ℕ) :
    (oppositePlane k p).coeff n = Polynomial.reflect n ((conePlane p).coeff n) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.coeff_add,Polynomial.reflect_add,hp,hq]
  | monomial d a =>
    let x := (Polynomial.X : Polynomial k)
    let T := (Polynomial.X : Polynomial (Polynomial k))
    by_cases hz : d 2 = 0
    · have f : conePlane (MvPolynomial.monomial d a) =
          Polynomial.C (Polynomial.C a * x^(d 1)) * T^(d 0+d 1) := conePlane_monomial k d a hz
      have g : oppositePlane k (MvPolynomial.monomial d a) =
          Polynomial.C (Polynomial.C a * x^(d 0)) * T^(d 0+d 1) := by
        simp [oppositePlane,MvPolynomial.aeval_monomial,Finsupp.prod_fintype,Fin.prod_univ_succ,
          hz,Polynomial.algebraMap_apply,x,T,pow_add,mul_pow]
        ring
      rw [f,g]
      simp only [T,Polynomial.coeff_C_mul_X_pow]
      split_ifs with hn
      · subst n
        simp [x,Polynomial.revAt_le (Nat.le_add_left _ _)]
      · simp
    · simp [oppositePlane,conePlane,MvPolynomial.aeval_monomial,Finsupp.prod_fintype,
        Fin.prod_univ_succ,hz,zero_pow]

/-- Reflection is an identity of polynomials, including over a finite field. -/
theorem opposite_exceptional_cubic (F : Series k) :
    (conePlane (truncTotal 4 (oppositeEquation k F))).coeff 3 =
      Polynomial.reflect 3 ((conePlane (truncTotal 4 F)).coeff 3) := by
  rw [oppositeEquation,trunc_rename,cone_rename,cone_reflect]

theorem opposite_double_line_tangent (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2) :
    truncTotal 3 (oppositeEquation k F) = (MvPolynomial.X 2)^2 := by
  rw [oppositeEquation,trunc_rename,initial,map_pow,MvPolynomial.rename_X]
  rfl

/-- A double tangent line at infinity forces both the top coefficients of
the original exceptional cubic to vanish. -/
theorem double_at_infinity {F H : Series k} (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (chart : formalBlowupSubstitution k (shear k 0 0 (oppositeEquation k F)) = X 0 ^ 2 * H)
    (q : TernaryConicCoefficients k) (tangent : truncTotal 3 H = q.equation) (double : q.IsDoubleLine) :
    let h := (conePlane (truncTotal 4 F)).coeff 3
    h.coeff 3 = 0 ∧ h.coeff 2 = 0 := by
  obtain ⟨b,c,eq⟩ := canonical_cubic_chart k _ (opposite_double_line_tangent k F initial)
  obtain ⟨root,multiple⟩ := formal_double_line_multiple_root k _ b c 0 eq chart q tangent double
  rw [opposite_exceptional_cubic] at root multiple
  exact ⟨by simpa [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_reflect,
    Polynomial.revAt_le (by decide : 0 ≤ 3)] using root,
    by simpa [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,Polynomial.coeff_reflect,
    Polynomial.revAt_le (by decide : 1 ≤ 3)] using multiple⟩

/-- If the exceptional cubic is quadratic, any singular stalk at the missing
point of the first chart passes to the case with a non-double tangent conic. -/
theorem quadratic_cubic_stalk_at_infinity (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (deg : ((conePlane (truncTotal 4 F)).coeff 3).natDegree = 2)
    (z : PrimeSpectrum (surfaceChart k (oppositeEquation k F)))
    (above : z.asIdeal.comap (surfaceChartMap k (oppositeEquation k F)) = centerAt k 0 0)
    (singular : ¬ IsRegularLocalRing (chartStalk k (oppositeEquation k F) z)) :
    let L := chartStalk k (oppositeEquation k F) z
    ∃ (H : Series k) (q : TernaryConicCoefficients k),
      Nonempty (AdicCompletion (R := L) (IsLocalRing.maximalIdeal L) L ≃+* (Series k ⧸ Ideal.span {H})) ∧
      truncTotal 3 H = q.equation ∧ ¬ q.IsDoubleLine := by
  obtain ⟨H,q,E,chart,tangent,_,_,_⟩ := next_equation_on_double_line k _ (opposite_double_line_tangent k F initial)
    0 z above singular
  refine ⟨H,q,E,tangent,fun double => ?_⟩
  let h := (conePlane (truncTotal 4 F)).coeff 3
  have zero : h.coeff 2 = 0 := (double_at_infinity k initial chart q tangent double).2
  have nh : h ≠ 0 := fun eq => by change h.natDegree = 2 at deg; simp [eq] at deg
  exact Polynomial.leadingCoeff_ne_zero.mpr nh (by simpa [Polynomial.leadingCoeff,deg,h] using zero)

end Resolution.Lipman.FormalPointChart
