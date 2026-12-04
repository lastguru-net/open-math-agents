import research.Resolution.PolynomialHasseCenter
import research.Resolution.MixedOrdinateAlgebraization

/-! If the linear term in a polynomial mixed p-cover has order p-1,
one quotient of polynomial Hasse derivatives determines the ordinate
modulo every equimultiple formal center at the origin. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable
variable {σ k : Type*} [Field k] [Fintype σ]
local notation "Series" => MvPowerSeries σ k
local notation "Poly" => MvPolynomial σ k

private theorem taylor_product_mod_center (T : Series →+* MvPowerSeries σ Series)
    (base : ∀ f, constantCoeff (T f)=f) (I : Ideal Series) (M t : Series)
    (n : ℕ) (lin : M∈I^n) (d : σ →₀ ℕ) (deg : d.degree=n) :
    coeff d (T (M*t)) - coeff d (T M)*t ∈ I := by
  classical
  let B := T t-C t
  have zero : coeff 0 B=0 := by
    simp only [B,map_sub,coeff_zero_eq_constantCoeff_apply,base,constantCoeff_C,sub_self]
  have small : coeff d (T M*B) ∈ I := by
    rw [coeff_mul]
    apply I.sum_mem
    rintro ⟨u,v⟩ h
    change coeff u (T M)*coeff v B∈I
    by_cases hz : v=0
    · simp [hz,zero]
    have eq := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp h)
    change (u+v).degree=d.degree at eq
    rw [map_add,deg] at eq
    have non := (Finsupp.degree_eq_zero_iff v).not.mpr hz
    exact I.mul_mem_right _ (taylor_coeff_mem T base I lin u (by omega))
  simpa only [B,mul_sub,map_sub,coeff_mul_C,map_mul] using small

/-- The indicated Hasse coefficient of the translated equation recovers the
ordinate modulo the center, with no reducedness assumption on the center. -/
theorem hasse_mixed_ordinate (p : ℕ) [Fact p.Prime] [CharP k p]
    (T : Series →+* MvPowerSeries σ Series) (base : ∀ f, constantCoeff (T f)=f)
    (I : Ideal Series) (M F t : Series) (linear : M∈I^(p-1)) (constant : F-t^p+M*t∈I^p)
    (d : σ →₀ ℕ) (deg : d.degree=p-1) : coeff d (T M)*t+coeff d (T F) ∈ I := by
  have norm : (F+M*t)-t^p ∈ I^p := by rwa [add_sub_right_comm]
  have hp := (Fact.out : p.Prime).one_lt
  have high := taylor_coeff_mem_after_translation p T base I _ t norm d (by omega)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [map_add,map_add] at high
  have rem := taylor_product_mod_center T base I M t _ linear d deg
  convert I.sub_mem high rem using 1
  abel

/-- A single pair of polynomials d,z with d invertible at the origin works
simultaneously for all equimultiple formal ideals. The cover has the claimed
order along such an ideal exactly when its explicit scaled coefficient does. -/
theorem polynomial_hasse_ordinate (p : ℕ) [Fact p.Prime] [CharP k p] (M F : Poly)
    (ord : (M : Series).order=(p-1:ℕ)) :
    ∃ (d z : Poly), MvPolynomial.constantCoeff d≠0 ∧
      ∀ (I : Ideal Series), (M : Series)∈I^(p-1) →
        (∀ t : Series, (F:Series)-t^p+(M:Series)*t∈I^p → (d:Series)*t-(z:Series)∈I) ∧
        ((∃ t : Series, (F:Series)-t^p+(M:Series)*t∈I^p) ↔
          ((d^p*F-z^p+d^(p-1)*M*z : Poly) : Series)∈I^p) := by
  have cneg (P : Poly) : ((-P:Poly):Series)=-(P:Series) := map_neg MvPolynomial.coeToMvPowerSeries.ringHom P
  have csub (P Q : Poly) : ((P-Q:Poly):Series)=(P:Series)-(Q:Series) := map_sub MvPolynomial.coeToMvPowerSeries.ringHom P Q
  obtain ⟨⟨a,nz,deg⟩,_⟩ := order_eq_nat.mp ord
  let D (P : Poly) := MvPolynomial.coeff a (polynomialTaylor P)
  let d := D M
  let z := -D F
  have un : MvPolynomial.constantCoeff d≠0 := by
    rw [MvPolynomial.coeff_coe] at nz
    simpa only [d,D,polynomialTaylor_specialize] using nz
  have ds : IsUnit (d:Series) := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe]; exact un))
  let : CharP Series p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  obtain ⟨T,base,tc,tx⟩ := exists_formal_taylor σ k
  refine ⟨d,z,un,fun I linear => ?_⟩
  have eq (t : Series) (h : (F:Series)-t^p+(M:Series)*t∈I^p) : (d:Series)*t-(z:Series)∈I := by
    have ord := hasse_mixed_ordinate p T base I _ _ t linear h a deg
    rw [polynomialTaylor_formal T tc tx,polynomialTaylor_formal T tc tx] at ord
    simpa only [d,z,D,cneg,sub_neg_eq_add] using ord
  refine ⟨eq,?_,?_⟩
  · rintro ⟨t,h⟩
    simpa only [MvPolynomial.coe_mul,csub,MvPolynomial.coe_add,MvPolynomial.coe_pow] using
      scaled_mixed_translation_mem p I _ _ t _ _ linear h (eq t h)
  · intro h
    obtain ⟨u,hu⟩ := ds
    let t : Series := (↑(u⁻¹):Series)*(z:Series)
    have dz : (d:Series)*t=(z:Series) := by simp [← hu,t]
    simp only [MvPolynomial.coe_mul,csub,MvPolynomial.coe_add,MvPolynomial.coe_pow] at h
    rw [scaled_mixed_translation_identity p _ _ t,dz,sub_self,zero_pow (Fact.out : p.Prime).ne_zero,add_zero,mul_zero,sub_zero] at h
    exact ⟨t,((I^p).unit_mul_mem_iff_mem ((hu ▸ u.isUnit).pow p)).mp h⟩

end Resolution.ArtinSchreier
