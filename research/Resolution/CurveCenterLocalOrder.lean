import research.Resolution.CurveCenterCriterion
import research.Resolution.ArtinSchreierRegularFiber

/-! The exact maximal-ideal order of the cover equation at points of the
coordinate curve. Localization is at an arbitrary prime on the center. -/
noncomputable section
namespace Resolution.ArtinSchreier
open IsLocalRing
variable {R : Type*} [CommRing R]

/-- At each prime of the center the monic equation has order exactly p in
the ambient local ring. The upper bound survives arbitrary denominators at
that prime, even when the point is the generic point of the curve. -/
theorem cover_local_order_of_center_powers (p : ℕ) (hp : 1<p) (P : Ideal R) [P.IsPrime] (M F : R)
    (lin : M ∈ P^(p-1)) (con : F ∈ P^p) :
    let J := P.comap (Polynomial.evalRingHom 0)
    let S := Localization.AtPrime J
    let h := algebraMap (Polynomial R) S (coverPolynomial p M F)
    h ∈ (maximalIdeal S)^p ∧ h ∉ (maximalIdeal S)^(p+1) := by
  intro J S h
  let ρ := Polynomial.mapRingHom (Ideal.Quotient.mk P)
  have scalar : P.map Polynomial.C ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change Polynomial.eval 0 (Polynomial.C b) ∈ P
    simpa using hb
  have lift (n : ℕ) (b : R) (hb : b ∈ P^n) : Polynomial.C b ∈ J^n := by
    have mem := Ideal.mem_map_of_mem Polynomial.C hb
    rw [Ideal.map_pow] at mem
    exact Ideal.pow_right_mono scalar n mem
  have var : Polynomial.X ∈ J := by change Polynomial.eval 0 Polynomial.X ∈ P; simp
  have low : coverPolynomial p M F ∈ J ^ p := by
    have linear := Ideal.mul_mem_mul (lift _ _ lin) var
    rw [← pow_succ,Nat.sub_one_add_one (by omega : p≠0)] at linear
    exact Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.pow_mem_pow var p) linear) (lift _ _ con)
  have vanish (b : Polynomial R) : ρ b ∈ Ideal.span {Polynomial.X} ↔ b ∈ J := by
    change _ ↔ Polynomial.eval 0 b ∈ P
    rw [Ideal.mem_span_singleton,Polynomial.X_dvd_iff]
    change (b.map (Ideal.Quotient.mk P)).coeff 0=0 ↔ _
    rw [Polynomial.coeff_map,Ideal.Quotient.eq_zero_iff_mem,Polynomial.coeff_zero_eq_eval_zero]
  have sub : J.map ρ ≤ Ideal.span {Polynomial.X} :=
    Ideal.map_le_iff_le_comap.mpr (fun b hb => (vanish b).mpr hb)
  have m0 : Ideal.Quotient.mk P M=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_le_self (by omega : p-1≠0) lin)
  have f0 : Ideal.Quotient.mk P F=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_le_self (by omega : p≠0) con)
  have monic : ρ (coverPolynomial p M F)=Polynomial.X^p := by
    simp [ρ,coverPolynomial,m0,f0]
  have order (n : ℕ) : h ∈ (maximalIdeal S)^n ↔ ∃ r ∉ J, r*coverPolynomial p M F ∈ J^n := by
    change algebraMap (Polynomial R) S _ ∈ _ ↔ _
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal J S,← Ideal.map_pow,
      IsLocalization.algebraMap_mem_map_algebraMap_iff J.primeCompl S]
    rfl
  refine ⟨(order p).mpr ⟨1,Ideal.one_notMem _,by simpa using low⟩,?_⟩
  intro high
  obtain ⟨r,out,hr⟩ := (order (p+1)).mp high
  have mapped := Ideal.mem_map_of_mem ρ hr
  rw [Ideal.map_pow,map_mul,monic] at mapped
  have div := Ideal.pow_right_mono sub (p+1) mapped
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at div
  have zero := Polynomial.X_pow_dvd_iff.mp div p (by omega)
  apply out
  apply (vanish r).mp
  rw [Ideal.mem_span_singleton,Polynomial.X_dvd_iff]
  simpa [Polynomial.coeff_mul_X_pow'] using zero

/-- The order-p statement holds at all ambient primes over the coordinate
center, including its generic point whenever its defining prime is used. -/
theorem HasCurveCenterOrder.local_order {k : Type*} [Field k] {p : ℕ} (hp : 1<p) {j : Fin 3}
    {M F : MvPowerSeries (Fin 3) k} (along : HasCurveCenterOrder p j M F)
    (P : Ideal (MvPowerSeries (Fin 3) k)) [P.IsPrime]
    (x0 : MvPowerSeries.X 0 ∈ P) (xj : MvPowerSeries.X j ∈ P) :
    let J := P.comap (Polynomial.evalRingHom 0)
    let S := Localization.AtPrime J
    let h := algebraMap _ S (coverPolynomial p M F)
    h ∈ (maximalIdeal S)^p ∧ h ∉ (maximalIdeal S)^(p+1) := by
  have le : Ideal.span (MvPowerSeries.X '' (insert j (({0} : Finset (Fin 3)) : Set (Fin 3)))) ≤ P := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    simp only [Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl
    · exact xj
    · exact x0
  exact cover_local_order_of_center_powers p hp P M F (Ideal.pow_right_mono le _ along.1) (Ideal.pow_right_mono le _ along.2)

end Resolution.ArtinSchreier
