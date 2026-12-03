import research.Resolution.FormalDoublePointLinearPart

/-! Local algebra of a formal surface whose quadratic term is a double line. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

/-- Every hypersurface quotient of the complete power series ring is precomplete
at its closed point. -/
theorem surface_precomplete (F : Series k) [IsLocalRing (Series k ⧸ Ideal.span {F})] :
    IsPrecomplete (maximalIdeal (Series k ⧸ Ideal.span {F})) (Series k ⧸ Ideal.span {F}) := by
  let m := maximalIdeal (Series k)
  let J := Ideal.span {F}
  have : IsAdicComplete m (Series k) := by
    change IsAdicComplete (maximalIdeal (Series k)) (Series k)
    rw [maximalIdeal_eq_span_range_X]
    infer_instance
  rw [← map_maximalIdeal_of_surjective (surfaceProjection k F) Ideal.Quotient.mk_surjective]
  apply AdicCompletion.of_surjective_iff.mp
  intro b
  obtain ⟨y,rfl⟩ := (adicCompletionQuotientRingEquiv m J).surjective b
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨z,rfl⟩ := AdicCompletion.of_surjective m (Series k) a
  exact ⟨surfaceProjection k F z,(adicCompletionQuotientRingEquiv_algebraMap m J z).symm⟩

/-- A nonzero equation without constant or linear terms cuts out a singular
surface of dimension two, with nonzero first coordinate. -/
theorem singular_hypersurface {F : Series k} [IsLocalRing (Series k ⧸ Ideal.span {F})]
    (fn : F ≠ 0) (f2 : F ∈ maximalIdeal (Series k)^2) :
    ringKrullDim (Series k ⧸ Ideal.span {F}) = 2 ∧
    (¬ IsRegularLocalRing (Series k ⧸ Ideal.span {F})) ∧ surfaceProjection k F (X 0) ≠ 0 := by
  let m := maximalIdeal (Series k)
  have fm : F ∈ m := Ideal.pow_le_self (by decide : 2 ≠ 0) f2
  let := isRegularLocalRing_mvPowerSeries k 3
  have h := Singularity.Algebra.isRegularLocalRing_quotient_iff (Series k) fm fn
  have amb : ringKrullDim (Series k) = 3 := le_antisymm
    ((ringKrullDim_le_spanFinrank_maximalIdeal _).trans
      (Nat.cast_le.mpr (spanFinrank_maximalIdeal_mvPowerSeries_le k 3)))
    (natCast_le_ringKrullDim_mvPowerSeries k 3)
  obtain ⟨n,hn⟩ := Singularity.Algebra.exists_ringKrullDim_eq_natCast (Series k ⧸ Ideal.span {F})
  have sum := h.1.trans amb
  rw [hn] at sum
  have nat : n+1 = 3 := by exact_mod_cast sum
  refine ⟨hn.trans (by rw [show n = 2 by omega]; rfl),fun reg => h.2.mp reg f2,?_⟩
  intro eq
  have x2 : X 0 ∈ m^2 := (Ideal.span_singleton_le_iff_mem (m^2)).mpr f2 (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  change X 0 ∈ maximalIdeal (Series k)^2 at x2
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at x2
  have c := coeff_of_lt_order (f := (X 0 : Series k)) (d := Finsupp.single (0 : Fin 3) 1)
    (lt_of_lt_of_le (by norm_num [Finsupp.degree_single]) x2)
  simp at c

/-- A nonzero quadratic initial term gives a singular surface of dimension two.
The first coordinate is nonzero in its local ring. -/
theorem double_line_surface {F : Series k} [IsLocalRing (Series k ⧸ Ideal.span {F})]
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2) :
    ringKrullDim (Series k ⧸ Ideal.span {F}) = 2 ∧
    (¬ IsRegularLocalRing (Series k ⧸ Ideal.span {F})) ∧ surfaceProjection k F (X 0) ≠ 0 := by
  let m := maximalIdeal (Series k)
  have f2 : F ∈ m^2 := by
    have err := sub_truncTotal_mem_maximalIdeal_pow F 3
    rw [initial] at err
    refine ((m^2).sub_mem_iff_left ?_).mp (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) err)
    simpa using Ideal.pow_mem_pow (variable_mem k 2) 2
  have fn : F ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 (MvPolynomial.X_ne_zero (R := k) (2 : Fin 3)) (by simpa using initial.symm)
  exact singular_hypersurface k fn f2

/-- A nonzero ternary tangent conic certifies the order conditions on the full
power series defining the hypersurface. -/
theorem conic_equation_order {F : Series k} (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation)
    (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) :
    F ≠ 0 ∧ F ∈ maximalIdeal (Series k)^2 := by
  let m := maximalIdeal (Series k)
  have terms (c : k) (i j : Fin 3) : C c * (X i * X j) ∈ m^2 :=
    (m^2).mul_mem_left _ (pow_two m ▸ Ideal.mul_mem_mul (variable_mem k i) (variable_mem k j))
  refine ⟨?_,?_⟩
  · rintro rfl
    have eq : q.equation = 0 := by simpa using initial.symm
    let e := MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* MvPolynomial (Fin 2) k)
      (![1,MvPolynomial.X 0,MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 2) k)
    apply nz
    simpa [e,TernaryConicCoefficients.equation,planeConic] using congrArg e eq
  · have err := sub_truncTotal_mem_maximalIdeal_pow F 3
    rw [initial] at err
    refine ((m^2).sub_mem_iff_left ?_).mp (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) err)
    have add {a b : Series k} (ha : a ∈ m^2) (hb : b ∈ m^2) := (m^2).add_mem ha hb
    simpa only [TernaryConicCoefficients.equation,MvPolynomial.coe_add,MvPolynomial.coe_mul,
      MvPolynomial.coe_X,MvPolynomial.coe_C,pow_two,mul_assoc] using
      add (add (add (add (add (terms q.xx 0 0) (terms q.xy 0 1)) (terms q.xz 0 2))
        (terms q.yy 1 1)) (terms q.yz 1 2)) (terms q.zz 2 2)

end Resolution.Lipman.FormalPointChart
