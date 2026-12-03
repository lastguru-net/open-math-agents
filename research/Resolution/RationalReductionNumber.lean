import research.Resolution.RationalPointBlowup

/-! Every reduction of the maximal ideal of a rational algebraic surface
singularity has reduction number at most one. The argument works over
finite residue fields as well. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing Scheme.IdealSheafData
open scoped nonZeroDivisors
universe u

private theorem extended_reduction_eq {A : Type u} [CommRing A] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of A)) (I Q : Ideal A) (inv : (extendedBaseIdeal p I).IsInvertible)
    (n : ℕ) (red : I^(n+1) = Q * I^n) : extendedBaseIdeal p Q = extendedBaseIdeal p I := by
  apply ext_stalkIdeal
  intro x
  let f := scalarStalk p x
  obtain ⟨r,reg,span⟩ := inv.exists_mem_nonZeroDivisors_stalkIdeal_eq_span x
  rw [stalkIdeal_extendedBaseIdeal] at span
  have eq := congrArg (Ideal.map f) red
  simp only [Ideal.map_mul,Ideal.map_pow] at eq
  rw [stalkIdeal_extendedBaseIdeal,stalkIdeal_extendedBaseIdeal]
  change Q.map f = I.map f
  apply (Ideal.span_singleton_mul_left_inj (pow_ne_zero n (nonZeroDivisors.ne_zero reg))).mp
  rw [← Ideal.span_singleton_pow,← span]
  rw [← eq,pow_succ']

/-- If Q is a reduction of the maximal ideal m of a rational surface
singularity, then m^(n+1) = Q^n m for all n. In particular m² = Q m. -/
theorem maximal_powers_of_rational_reduction {A : Type u} [CommRing A] [IsLocalRing A]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] (k : Type u) [Field k]
    [Algebra k A] [Algebra.EssFiniteType k A] (dim : ringKrullDim A = 2)
    (rat : NormalModelH1Vanishes A) (Q : Ideal A) (inside : Q ≤ maximalIdeal A)
    (reduction : ∃ n : ℕ, maximalIdeal A^(n+1) = Q * maximalIdeal A^n) (n : ℕ) :
    maximalIdeal A^(n+1) = Q^n * maximalIdeal A := by
  let m := maximalIdeal A
  let π := affineBlowupMap m
  have ne : m ≠ ⊥ := fun h => (by decide : (0 : WithBot ℕ∞) ≠ 2)
    ((ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr h)).symm.trans dim)
  obtain ⟨t,mt,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have := Resolution.affineBlowup_integral m ⟨t,mt⟩ nt
  have : IsProper π := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have bir := Resolution.affineBlowup_birational m ⟨t,mt⟩ nt
  have inv : (extendedBaseIdeal π m).IsInvertible := by
    rw [extendedBaseIdeal_eq_comap]
    exact (affineBlowupMap_isBlowUp _).admissible
  obtain ⟨j,hj⟩ := reduction
  exact maximal_powers_of_equal_extension π bir inv
    (rat π bir (normal_rational_surface_blowup k dim rat))
    (two_affines_finite_over_surface_blowup dim m (𝟙 _) (by simpa using bir))
    Q inside (extended_reduction_eq π m Q inv j hj) n

end Resolution.Lipman
