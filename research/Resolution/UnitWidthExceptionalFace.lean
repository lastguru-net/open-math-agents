import research.Resolution.CompletedExceptionalOrder

/-! The width-one coefficient in the rational-point step of
Cossart–Piltant Lemma 6.15. Its new ordinate is at most one. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k : Type*} [Field k]

/-- A coefficient with unit derivative at the closed point cannot be made
zero modulo its square by any completed ordinate translation. -/
theorem completed_slice_derivative (p : ℕ) [Fact p.Prime] [CharP k p]
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (d : Fin 2 →₀ ℕ) (P : Polynomial k) (irr : Irreducible P) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
    ∀ z : MvPowerSeries (Fin 2) S, coeff d (h-z^p) ∈ maximalIdeal S^2 → P ∣ (coeff d g).derivative := by
  intro I R S h z high
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  obtain ⟨w,jet⟩ := approximate_completed_translation p 2 (map (algebraMap (Polynomial k) R) g) z
  have atP := jet d high
  rw [map_sub,coeff_map,← MvPowerSeries.map_frobenius_expand p (Fact.out : p.Prime).ne_zero,coeff_map,frobenius_def] at atP
  exact derivative_dvd_of_local_square p P (coeff d g) irr _ atP

private theorem derivative_unit_on_linear_slice (p : ℕ) [CharP k p] (G P : Polynomial k) (a : ℕ)
    (linear : G.natDegree=1) (div : p ∣ a) (irr : Irreducible P) (deg : 0 < P.natDegree) (off : ¬ P ∣ Polynomial.X) :
    ¬ P ∣ (Polynomial.X^a*G).derivative := by
  have top : G.coeff 1 ≠ 0 := by
    rw [← linear,show G.coeff G.natDegree=G.leadingCoeff from Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun h => by simp [h] at linear)
  have gn : G.derivative ≠ 0 := by
    intro eq
    have zero := congrArg (fun H : Polynomial k => H.coeff 0) eq
    simp [Polynomial.coeff_derivative,top] at zero
  have small : G.derivative.natDegree < P.natDegree := by
    have lt := Polynomial.natDegree_derivative_lt (show G.natDegree ≠ 0 by omega)
    omega
  obtain ⟨t,rfl⟩ := div
  have zero : (Polynomial.X^(p*t) : Polynomial k).derivative=0 := by
    rw [Nat.mul_comm,pow_mul]
    simp [Polynomial.derivative_pow]
  rw [Polynomial.derivative_mul,zero,zero_mul,zero_add]
  intro divides
  have cop : IsCoprime P (Polynomial.X^(p*t)) := (irr.coprime_iff_not_dvd.mpr off).pow_right
  exact small.not_ge (Polynomial.natDegree_le_of_dvd (cop.dvd_of_dvd_mul_left divides) gn)

/-- Suppose a prepared exceptional slice has residual degree at most one,
and in degree one its trailing exponent a satisfies 2a=m.
No closed point off T=0 permits order two, even over its complete local ring. -/
theorem completed_unit_linear_face (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (i m a : ℕ) (G : Polynomial k)
    (fac : coeff (planeIndex i m) g=Polynomial.X^a*G) (nz : G ≠ 0)
    (width : G.natDegree ≤ 1) (row : G.natDegree=1 → m=2*a)
    (clean : p ∣ i → p ∣ m → ¬ ∃ U : Polynomial k, U^p=coeff (planeIndex i m) g)
    (P : Polynomial k) (irr : Irreducible P) (deg : 0 < P.natDegree) (off : ¬ P ∣ Polynomial.X) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
    ∀ z : MvPowerSeries (Fin 2) S, coeff (planeIndex i m) (h-z^p) ∉ maximalIdeal S^2 := by
  intro I R S h z high
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  obtain ⟨weak,sharp,_⟩ := completed_slice_order_bound p g i m a G fac nz clean P irr deg (Or.inr off) z 2 high
  have atMost : G.natDegree/P.natDegree ≤ G.natDegree := Nat.div_le_self _ _
  have linear : G.natDegree=1 := by omega
  have obstruction : ¬ (¬ p ∣ i ∨ ¬ p ∣ m ∨ p ∣ 2) := by intro test; have le := sharp test; omega
  have dm : p ∣ m := by by_contra bad; exact obstruction (Or.inr (Or.inl bad))
  have no : ¬ p ∣ 2 := fun hit => obstruction (Or.inr (Or.inr hit))
  have even := row linear
  rw [even] at dm
  have da := ((Fact.out : p.Prime).dvd_mul.mp dm).resolve_left no
  have der := completed_slice_derivative p g (planeIndex i m) P irr z high
  rw [fac] at der
  exact derivative_unit_on_linear_slice p G P a linear da irr deg off der

/-- The top coefficient from the original third exponent two satisfies the
linear-slice relation after the next blowup. -/
theorem completed_unit_width_face (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (i m a : ℕ) (G : Polynomial k)
    (fac : coeff (planeIndex i m) g=Polynomial.X^a*G) (nz : G ≠ 0)
    (width : G.natDegree ≤ 1) (row : m+2=2*(a+G.natDegree))
    (clean : p ∣ i → p ∣ m → ¬ ∃ U : Polynomial k, U^p=coeff (planeIndex i m) g)
    (P : Polynomial k) (irr : Irreducible P) (deg : 0 < P.natDegree) (off : ¬ P ∣ Polynomial.X) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
    ∀ z : MvPowerSeries (Fin 2) S, coeff (planeIndex i m) (h-z^p) ∉ maximalIdeal S^2 := by
  exact completed_unit_linear_face p g i m a G fac nz width (fun h => by omega) clean P irr deg off

end Resolution.ArtinSchreier
