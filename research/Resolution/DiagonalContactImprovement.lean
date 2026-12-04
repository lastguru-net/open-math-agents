import research.Resolution.FullContactPointImprovement

/-! A concrete full-rank family. Diagonal leading forms of degree p-1
with all three coefficients nonzero force order to drop on the entire
exceptional fiber of the rational point blowup, even in the presence
of arbitrary higher terms. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable MvPolynomial IsLocalRing AlgebraicGeometry
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k

private theorem partial_axis (i : Fin 3) (a : k) (s : ℕ) :
    pderiv i (C a*(X i : A)^(s+1))=C (a*((s+1:ℕ):k))*X i^s := by
  rw [pderiv_C_mul,pderiv_pow,pderiv_X_self,mul_one,Nat.add_sub_cancel,map_mul,map_natCast,mul_assoc]

private theorem repeated_axis (p : ℕ) [CharP k p] (i : Fin 3) (r : ℕ) (small : r+1<p) (a : k) (nz : a≠0) :
    ∃ b : k, b≠0 ∧ (pderiv i)^[r] (C a*(X i : A)^(r+1))=C b*X i := by
  induction r generalizing a with
  | zero => exact ⟨a,nz,by simp⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply,partial_axis]
    exact ih (by omega) _ (mul_ne_zero nz ((CharP.cast_eq_zero_iff k p _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) small)))

private theorem iter_der_mem (i : Fin 3) (r : ℕ) (f : A) (I : Ideal A) (mem : f∈I) :
    (pderiv i)^[r] f∈Ideal.derivativeIter k r I := by
  induction r with
  | zero => exact mem
  | succ r ih =>
    rw [Function.iterate_succ_apply',Ideal.derivativeIter_succ]
    exact Ideal.derivation_apply_mem_derivative (pderiv i) ih

private theorem iter_sub (i : Fin 3) (r : ℕ) (f g : A) :
    (pderiv i)^[r] (f-g)=(pderiv i)^[r] f-(pderiv i)^[r] g := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply',ih,map_sub]

/-- Each nonzero diagonal coefficient contributes its own cotangent direction,
independently of the other coefficients and of higher terms. -/
theorem diagonal_contact_direction (p : ℕ) [CharP k p] (m : ℕ) (two : 2 ≤ m) (small : m<p)
    (g : A) (c : Fin 3 → k) (i : Fin 3) (non : c i≠0)
    (tail : g-(∑ i, C (c i)*X i^m)∈(idealOfVars (Fin 3) k)^(m+1)) :
    X i ∈ Ideal.derivativeIter k (m-1) (Ideal.span {g}) ⊔ (idealOfVars (Fin 3) k)^2 := by
  let L : A := ∑ i, C (c i)*X i^m
  let M := idealOfVars (Fin 3) k
  let J := Ideal.derivativeIter k (m-1) (Ideal.span {g})
  let U := J ⊔ M^2
  have residual : Ideal.span {g-L}≤M^(2+(m-1)) := by
    rw [show 2+(m-1)=m+1 by omega]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr tail)
  have d : pderiv i L=C (c i*(m:k))*X i^(m-1) := by
    dsimp only [L]; rw [map_sum,Finset.sum_eq_single i]
    · rw [pderiv_C_mul,pderiv_pow,pderiv_X_self,mul_one,map_mul,map_natCast,mul_assoc]
    · intro l _ ne; rw [pderiv_C_mul,pderiv_pow,pderiv_X_of_ne ne,mul_zero,mul_zero]
    · simp
  have cm : (m:k)≠0 := (CharP.cast_eq_zero_iff k p _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) small)
  obtain ⟨u,nu,power⟩ := repeated_axis p i (m-2) (by omega) _ (mul_ne_zero non cm)
  have length : m-2+1=m-1 := by omega
  have main : (pderiv i)^[m-1] L=C u*X i := by
    conv_lhs => rw [← length,Function.iterate_succ_apply,d]
    rw [length] at power
    exact power
  have low := Ideal.derivativeIter_le_pow (k := k) (a := 2) (r := m-1) residual
    (iter_der_mem i _ _ _ (Ideal.mem_span_singleton_self (g-L)))
  rw [iter_sub,main] at low
  have jet : (pderiv i)^[m-1] g∈J := iter_der_mem i _ g _ (Ideal.mem_span_singleton_self g)
  have h : C u*X i∈U := by
    simpa using U.sub_mem (le_sup_left (a := J) (b := M^2) jet) (le_sup_right (a := J) (b := M^2) low)
  exact (U.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr nu).map C)).mp h

/-- The order-(m-1) partials of a diagonal leading form of degree
2 ≤ m < p span the three cotangent directions modulo quadratic terms. -/
theorem diagonal_contact_rank (p : ℕ) [CharP k p] (m : ℕ) (two : 2 ≤ m) (small : m<p)
    (g : A) (c : Fin 3 → k) (non : ∀ i, c i≠0)
    (tail : g-(∑ i, C (c i)*X i^m)∈(idealOfVars (Fin 3) k)^(m+1)) :
    idealOfVars (Fin 3) k ≤ Ideal.derivativeIter k (m-1) (Ideal.span {g}) ⊔ (idealOfVars (Fin 3) k)^2 := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact diagonal_contact_direction p m two small g c i (non i) tail

/-- At a full-order rational point of such a mixed cover, one point
blowup lowers the order on all three base charts above that point. -/
theorem diagonal_point_improves (p : ℕ) [Fact p.Prime] [CharP k p] (odd : 3≤p)
    (g F : A) (r : k) (c : Fin 3 → k) (non : ∀ i, c i≠0)
    (tail : g-(∑ i, C (c i)*X i^(p-1))∈(idealOfVars (Fin 3) k)^p)
    (power : coverPolynomial p (g:TernarySeries k) (F:TernarySeries k)∈
      (LocalPolynomialOrder.center (maximalIdeal (TernarySeries k)) (MvPowerSeries.C r))^p) :
    HasPolynomialPointBlowup p g F r ∧
      let J := ordinateCurveIdeal (idealOfVars (Fin 3) k) 1 (-C r)
      let G := coverPolynomial p g F
      ∀ j : Fin 3, let a := Polynomial.C (X j : A)
        let B := affineBlowUpAlgebra J a
        let φ := algebraMap _ B
        ∃ G' : B, φ G=φ a^p*G' ∧ ∀ (Q : Ideal B) [Q.IsPrime], φ a∈Q →
          algebraMap B (Localization.AtPrime Q) G'∉(maximalIdeal (Localization.AtPrime Q))^p := by
  apply full_contact_point_improves p g F r power
  apply diagonal_contact_rank p (p-1) (by omega) (by omega) g c non
  rwa [Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero]

end Resolution.ArtinSchreier
