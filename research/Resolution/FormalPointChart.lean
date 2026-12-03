import research.Resolution.FormalConicBlowupTransform
import research.Resolution.PowerSeriesParameterIdeal
import research.Resolution.ChartPresentation

/-! The affine point-blowup chart of k[[x,y,z]], its substitution into the power
series at the centered exceptional point, and polynomial approximation in the chart. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]
abbrev Series := MvPowerSeries (Fin 3) k
abbrev Poly := MvPolynomial (Fin 3) k
abbrev Ring := affineBlowUpAlgebra (maximalIdeal (Series k)) (X 0)
abbrev coeffMap := algebraMap (Series k) (Ring k)
def parameter : Ring k := coeffMap k (X 0)

theorem variable_mem (i : Fin 3) : (X i : Series k) ∈ maximalIdeal (Series k) := by
  rw [maximalIdeal_eq_span_range_X]
  exact Ideal.subset_span (Set.mem_range_self i)

def ratio (i : Fin 3) : Ring k := affineBlowUpAlgebra.frac (a := X 0) (variable_mem k i)

theorem parameter_mul_ratio (i : Fin 3) : parameter k * ratio k i = coeffMap k (X i) := by
  apply Subtype.ext
  change algebraMap (Series k) (Localization.Away (X 0 : Series k)) (X 0) *
    (algebraMap (Series k) _ (X i) * IsLocalization.Away.invSelf (X 0)) = _
  rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]
  rfl

theorem parameter_regular : parameter k ∈ nonZeroDivisors (Ring k) :=
  affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors

private theorem x_ne_zero : (X 0 : Series k) ≠ 0 := by
  intro zero
  have h := congrArg (coeff (Finsupp.single (0 : Fin 3) 1) : Series k → k) zero
  simp at h

private theorem substitution_center :
    (maximalIdeal (Series k)).map (formalBlowupSubstitution k).toRingHom =
      Ideal.span {formalBlowupSubstitution k (X 0)} := by
  rw [maximalIdeal_eq_span_range_X,Ideal.map_span,← Set.range_comp]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    change formalBlowupSubstitution k (X 0) ∣ formalBlowupSubstitution k (X i)
    fin_cases i <;> simp [formalBlowupSubstitution_X]
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact Ideal.subset_span (Set.mem_range_self (0 : Fin 3))

private theorem substituted_regular :
    formalBlowupSubstitution k (X 0) ∈ nonZeroDivisors (Series k) := by
  rw [formalBlowupSubstitution_X]
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (x_ne_zero k)

/-- The chart maps to the formal ring in the coordinates x, y/x, z/x. -/
def toSeries : Ring k →+* Series k :=
  affineBlowUpAlgebra.lift (formalBlowupSubstitution k).toRingHom (variable_mem k 0)
    (substituted_regular k) (substitution_center k)

theorem toSeries_coeff (f : Series k) : toSeries k (coeffMap k f) = formalBlowupSubstitution k f :=
  RingHom.congr_fun (affineBlowUpAlgebra.lift_comp_algebraMap (formalBlowupSubstitution k).toRingHom
    (variable_mem k 0) (substituted_regular k) (substitution_center k)) f

@[simp] theorem toSeries_parameter : toSeries k (parameter k) = X 0 :=
  (toSeries_coeff k (X 0)).trans (formalBlowupSubstitution_X 0)

private theorem toSeries_ratio {i : Fin 3} (ne : i ≠ 0) : toSeries k (ratio k i) = X i := by
  apply mul_left_cancel₀ (x_ne_zero k)
  have h := congrArg (toSeries k) (parameter_mul_ratio k i)
  rw [map_mul,toSeries_parameter,toSeries_coeff,formalBlowupSubstitution_X] at h
  fin_cases i <;> first | contradiction | exact h

/-- Polynomials in the three new coordinates already belong to the affine chart. -/
def fromPoly : Poly k →+* Ring k :=
  MvPolynomial.eval₂Hom ((coeffMap k).comp MvPowerSeries.C) ![parameter k,ratio k 1,ratio k 2]

theorem toSeries_fromPoly (p : Poly k) : toSeries k (fromPoly k p) = (p : Series k) := by
  suffices eq : (toSeries k).comp (fromPoly k) = MvPolynomial.coeToMvPowerSeries.ringHom by
    exact RingHom.congr_fun eq p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [fromPoly,toSeries_coeff]
    exact (formalBlowupSubstitution k).commutes a
  · intro i
    fin_cases i <;> simp [fromPoly,toSeries_ratio]

theorem fromPoly_substitute (p : Poly k) :
    fromPoly k (firstBlowupSubstitution k p) = coeffMap k (p : Series k) := by
  suffices eq : (fromPoly k).comp (firstBlowupSubstitution k) =
      (coeffMap k).comp MvPolynomial.coeToMvPowerSeries.ringHom by
    exact RingHom.congr_fun eq p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [firstBlowupSubstitution,fromPoly]
  · intro i
    fin_cases i <;> simp [firstBlowupSubstitution,fromPoly,parameter_mul_ratio]
    rfl

/-- Every affine-chart element has a polynomial representative modulo each power
of the exceptional parameter, even when its coefficients are arbitrary series. -/
theorem polynomial_representative (n : ℕ) (z : Ring k) :
    ∃ p : Poly k, z - fromPoly k p ∈ (Ideal.span {parameter k})^n := by
  let I := maximalIdeal (Series k)
  let t := parameter k
  let J := (Ideal.span {t})^n
  let π := Ideal.Quotient.mk J
  let ψ := π.comp (fromPoly k)
  have coeff (f : Series k) : π (coeffMap k f) ∈ ψ.range := by
    refine ⟨firstBlowupSubstitution k (truncTotal n f), ?_⟩
    change π (fromPoly k _) = π (coeffMap k f)
    rw [fromPoly_substitute]
    symm
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    have m := Ideal.mem_map_of_mem (coeffMap k) (sub_truncTotal_mem_maximalIdeal_pow f n)
    rwa [Ideal.map_pow,affineBlowUpAlgebra.map_algebraMap_eq_span_singleton (variable_mem k 0)] at m
  have ratios (i : Fin 3) : π (ratio k i) ∈ ψ.range := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
    · have h : ratio k 0 = 1 := (mul_cancel_right_mem_nonZeroDivisors (parameter_regular k)).mp
        (by rw [mul_comm (ratio k 0),parameter_mul_ratio,one_mul]; rfl)
      exact h ▸ (show π (1 : Ring k) ∈ ψ.range by simp)
    · exact ⟨MvPolynomial.X 1,by simp [ψ,fromPoly]⟩
    · exact ⟨MvPolynomial.X 2,by simp [ψ,fromPoly]⟩
  have gen : I = Ideal.span (insert (X (0 : Fin 3)) (Set.range (X : Fin 3 → Series k))) := by
    rw [Set.insert_eq_of_mem (Set.mem_range_self (0 : Fin 3))]
    exact maximalIdeal_eq_span_range_X _ _
  obtain ⟨q,hq⟩ := affineBlowUpAlgebra.presentationHom_surjective (X 0) X (variable_mem k) gen z
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [affineBlowUpAlgebra.presentationHom_mk] at hq
  have mem : π z ∈ ψ.range := by
    rw [← hq]
    clear hq
    induction P using MvPolynomial.induction_on with
    | C a => simpa only [MvPolynomial.aeval_C] using coeff a
    | add f g hf hg => simpa only [map_add] using ψ.range.add_mem hf hg
    | mul_X f i hf => simpa only [map_mul,MvPolynomial.aeval_X,ratio] using ψ.range.mul_mem hf (ratios i)
  obtain ⟨p,hp⟩ := mem
  exact ⟨p,Ideal.Quotient.eq.mp hp.symm⟩

end Resolution.Lipman.FormalPointChart
