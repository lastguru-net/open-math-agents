import research.Resolution.PolynomialExceptionalCurve
import research.Resolution.RecenterExceptionalCurve

/-! Divided polynomial equations on a transverse chart of a coordinate
curve blowup, with an algebraic center at every persistent curve prime. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries IsLocalRing
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => TernarySeries k
local notation:max "B" i:arg => MvPolynomial {l : Fin 3 // l≠i} k

/-- Transverse chart substitution around a polynomial section. -/
def polynomialSectionPull (i j : Fin 3) (a : B i) : A →ₐ[k] A :=
  MvPolynomial.aeval (fun l => if l=i then MvPolynomial.X j*(MvPolynomial.X i+MvPolynomial.rename Subtype.val a)
    else MvPolynomial.X l)

theorem polynomialSectionPull_completion (i j : Fin 3) (a : B i) (f : A) :
    sectionPull i j (a : MvPowerSeries _ k) (f:S)=(polynomialSectionPull i j a f:S) := by
  let φ := IsScalarTower.toAlgHom k A S
  let u := Function.Embedding.subtype (fun l : Fin 3 => l≠i)
  have base : transverseBase i (a : MvPowerSeries _ k)=(MvPolynomial.rename u a:S) := by
    rw [← rename_coe,transverseBase_apply,rename_eq_subst]; rfl
  have maps : (sectionPull i j (a : MvPowerSeries _ k)).comp φ=φ.comp (polynomialSectionPull i j a) := by
    apply MvPolynomial.algHom_ext
    intro l
    change sectionPull i j _ ((MvPolynomial.X l : A):S)=((polynomialSectionPull i j a (MvPolynomial.X l)):S)
    rw [MvPolynomial.coe_X,sectionPull,substAlgHom_X,polynomialSectionPull,MvPolynomial.aeval_X]
    by_cases h : l=i
    · subst l
      change (if i=i then X j*(X i+transverseBase i _) else X i:S)=_
      simp [base,u]
    · change (if l=i then X j*(X i+transverseBase i _) else X l:S)=_
      simp [h]
  exact AlgHom.congr_fun maps f

private theorem polynomialSectionPull_divides (i j : Fin 3) (ij : i≠j) (a : B i) (n : ℕ) (f : A)
    (along : f ∈ (Ideal.span {MvPolynomial.X j,MvPolynomial.X i})^n) :
    MvPolynomial.X j^n ∣ polynomialSectionPull i j a f := by
  let φ := polynomialSectionPull i j a
  have image : (Ideal.span {MvPolynomial.X j,MvPolynomial.X i}).map φ.toRingHom ≤ Ideal.span {MvPolynomial.X j} := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ (rfl|h)
    · change φ (MvPolynomial.X j)∈Ideal.span {MvPolynomial.X j}
      simp only [φ,polynomialSectionPull,MvPolynomial.aeval_X,if_neg ij.symm]
      exact Ideal.mem_span_singleton_self _
    · obtain rfl := Set.mem_singleton_iff.mp h
      change φ (MvPolynomial.X i)∈Ideal.span {MvPolynomial.X j}
      simp only [φ,polynomialSectionPull,MvPolynomial.aeval_X,Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
  have mem := Ideal.mem_map_of_mem φ.toRingHom along
  rw [Ideal.map_pow] at mem
  have div := Ideal.pow_right_mono image n mem
  rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at div

/-- Persistence forces the transverse coefficient of the divided polynomial
to be nonzero and keeps the linear coefficient at order p-1. -/
theorem polynomial_section_transverse_term (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : Fin 3) (ij : i≠j) (a : B i) (M g f : A) (ord : (M:S).order=(p-1:ℕ))
    (div : polynomialSectionPull i j a M=MvPolynomial.X j^(p-1)*g)
    (Q : Ideal (Polynomial S)) [Q.IsPrime] (high : algebraMap _ (Localization.AtPrime Q)
      (coverPolynomial p (g:S) (f:S))∈(maximalIdeal (Localization.AtPrime Q))^p) :
    (g:S).order=(p-1:ℕ) ∧ coeff (Finsupp.single i (p-1)) (g:S)≠0 := by
  have path : sectionPull i j (a : MvPowerSeries _ k) (M:S)=X j^(p-1)*(g:S) := by
    rw [polynomialSectionPull_completion,div,MvPolynomial.coe_mul,MvPolynomial.coe_pow,MvPolynomial.coe_X]
  have upper := (section_division_bounds i j ij _ (p-1) _ _ path).2 ord
  have same := upper.antisymm (linear_order_of_mixed_cover_prime p _ _ Q high)
  have pure := section_transform_transverse_coefficient i j ij _ (p-1) _ _ ord path same
  exact ⟨same,pure⟩

/-- On either chart of a permissible coordinate curve, the divided
coefficients are polynomial. An exceptional full-order curve of this
chart has an actual algebraic blowup with two monic charts. -/
theorem polynomial_section_chart_successor [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : Fin 3) (ij : i≠j) (a : B i) (M F : A) (ord : (M:S).order=(p-1:ℕ))
    (linear : M∈(Ideal.span {MvPolynomial.X j,MvPolynomial.X i})^(p-1))
    (constant : F∈(Ideal.span {MvPolynomial.X j,MvPolynomial.X i})^p) :
    ∃ g f : A, polynomialSectionPull i j a M=MvPolynomial.X j^(p-1)*g ∧
      polynomialSectionPull i j a F=MvPolynomial.X j^p*f ∧
      ∀ (Q : Ideal (Polynomial S)) [Q.IsPrime], (Q.comap Polynomial.C).height≤2 → Polynomial.C (X j)∈Q →
        algebraMap _ (Localization.AtPrime Q) (coverPolynomial p (g:S) (f:S))∈(maximalIdeal (Localization.AtPrime Q))^p →
        HasPolynomialExceptionalCurve p j g f Q := by
  obtain ⟨g,div⟩ := polynomialSectionPull_divides i j ij a (p-1) M linear
  obtain ⟨f,con⟩ := polynomialSectionPull_divides i j ij a p F constant
  refine ⟨g,f,div,con,?_⟩
  intro Q prime height exc high
  obtain ⟨same,pure⟩ := polynomial_section_transverse_term p i j ij a M g f ord div Q high
  exact polynomial_exceptional_curve p i j ij g f same pure Q height exc high

end Resolution.ArtinSchreier
