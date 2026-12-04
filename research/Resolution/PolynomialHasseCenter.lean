import research.Resolution.HasseEquimultiplicity

/-! Polynomial Hasse derivatives identify equimultiple curve ideals in all
positive orders divisible by the residue characteristic. -/

noncomputable section
namespace Resolution.Inseparable
universe u v

section Algebra
open MvPolynomial
variable {σ k : Type*} [CommRing k]

/-- Polynomial translation in a second set of variables. -/
def polynomialTaylor : MvPolynomial σ k →+* MvPolynomial σ (MvPolynomial σ k) :=
  eval₂Hom (C.comp C) (fun i => C (X i) + X i)

private theorem polynomialTaylor_specialize (F : MvPolynomial σ k) (d : σ →₀ ℕ) :
    constantCoeff (coeff d (polynomialTaylor F)) = coeff d F := by
  have h : (map (σ := σ) constantCoeff).comp polynomialTaylor = RingHom.id (MvPolynomial σ k) := by
    apply ringHom_ext <;> intro i <;> simp [polynomialTaylor]
  simpa only [RingHom.comp_apply,coeff_map,RingHom.id_apply] using congrArg (coeff d) (RingHom.congr_fun h F)

/-- The linear coefficient of a Hasse derivative can be read directly
from the ordinary gradient of the input polynomial. -/
theorem polynomialTaylor_linear (F : MvPolynomial σ k) (i : σ) (d : σ →₀ ℕ) :
    coeff (Finsupp.single i 1) (coeff d (polynomialTaylor F)) = coeff d (pderiv i F) := by
  classical
  induction F using MvPolynomial.induction_on generalizing d with
  | C c =>
    by_cases z : d = 0 <;> simp [polynomialTaylor,coeff_C,z,Ne.symm]
  | add a b ha hb => simp only [map_add,coeff_add,ha,hb]
  | mul_X a j ha =>
    have tx : polynomialTaylor (X j : MvPolynomial σ k) = C (X j) + X j := by simp [polynomialTaylor]
    rw [map_mul,tx,mul_add,coeff_add,mul_comm _ (C (X j)),coeff_C_mul,coeff_mul_X',coeff_add,mul_comm (X j) _,coeff_mul_X',
      Derivation.leibniz,smul_eq_mul,smul_eq_mul,pderiv_X]
    by_cases ij : i = j
    · subst j
      by_cases h : d i = 0 <;> simp [h,ha,polynomialTaylor_specialize,← constantCoeff_eq,coeff_X_mul']
    · by_cases h : d j = 0 <;> simp [h,Ne.symm ij,ha,coeff_X_mul']

/-- The polynomial Taylor coefficients agree with formal translation on
the image of the polynomial ring. -/
theorem polynomialTaylor_formal (T : MvPowerSeries σ k →+* MvPowerSeries σ (MvPowerSeries σ k))
    (tc : ∀ c : k, T (MvPowerSeries.C c) = MvPowerSeries.C (MvPowerSeries.C c))
    (tx : ∀ i : σ, T (MvPowerSeries.X i) = MvPowerSeries.C (MvPowerSeries.X i) + MvPowerSeries.X i)
    (F : MvPolynomial σ k) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (T (F : MvPowerSeries σ k)) = ((coeff d (polynomialTaylor F) : MvPolynomial σ k) : MvPowerSeries σ k) := by
  let j : MvPolynomial σ k →+* MvPowerSeries σ k := coeToMvPowerSeries.ringHom
  let b : MvPolynomial σ (MvPolynomial σ k) →+* MvPowerSeries σ (MvPowerSeries σ k) :=
    (MvPowerSeries.map j).comp coeToMvPowerSeries.ringHom
  have eq : T.comp j = b.comp polynomialTaylor := by
    apply ringHom_ext <;> intro i <;>
      simp [b,j,polynomialTaylor,tc,tx,coeToMvPowerSeries.ringHom_apply]
  exact congrArg (MvPowerSeries.coeff d) (RingHom.congr_fun eq F)

end Algebra
open MvPowerSeries Matrix PointTransform
open scoped Matrix
variable {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Two polynomial Hasse derivatives generate every two-generated
equimultiple base curve ideal at a positive p-divisible prepared order. -/
theorem divisible_polynomial_equimultiple_ideal {m : ℕ} (pos : 0 < m) (hm : p ∣ m)
    (F : MvPolynomial (Fin 3) k) (ord : (prepared p (F : TernarySeries k)).order = m) :
    ∃ P Q : MvPolynomial (Fin 3) k, linearRow (P : TernarySeries k) ⨯₃ linearRow (Q : TernarySeries k) ≠ 0 ∧
      ∀ a b t : TernarySeries k, constantCoeff a = 0 → constantCoeff b = 0 →
        (F : TernarySeries k)-t^p ∈ Ideal.span {a,b}^m →
          Ideal.span {(P : TernarySeries k),(Q : TernarySeries k)} = Ideal.span {a,b} := by
  let f : TernarySeries k := F
  let h := prepared p f
  let H := initialPolynomial h
  have hom : H.IsHomogeneous m := initialPolynomial_homogeneous h ord
  have van := (CharP.cast_eq_zero_iff k p m).mpr hm
  obtain ⟨d,e,nz⟩ := two_gradient_rows H m hom van (prepared_tangent_active p f ord)
  let P (a : Fin 3 →₀ ℕ) := MvPolynomial.coeff a (polynomialTaylor F)
  obtain ⟨T,base,tc,tx⟩ := exists_formal_taylor (Fin 3) k
  have off : ¬ p ∣ m-1 := by
    intro div
    have sub := Nat.dvd_sub hm div
    rw [show m-(m-1) = 1 by omega] at sub
    exact (Fact.out : p.Prime).not_dvd_one sub
  have data (a : Fin 3 →₀ ℕ) (non : gradientRow H a ≠ 0) :
      a.degree = m-1 ∧ linearRow ((P a : MvPolynomial (Fin 3) k) : TernarySeries k) = gradientRow H a := by
    obtain ⟨i,ni⟩ := Function.ne_iff.mp non
    have deg : a.degree = m-1 := (hom.pderiv.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr ni)).symm
    refine ⟨deg,?_⟩
    funext j
    have row := polynomialTaylor_linear F j a
    have same : pderiv k j h = pderiv k j f := by
      have : CharP (TernarySeries k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
      simp only [h,prepared,map_sub,Derivation.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero (TernarySeries k) p,zero_mul,sub_zero]
    have agree := congrArg (coeff a) same
    rw [coeff_pderiv,show f = (F : TernarySeries k) from rfl,pderiv_coe,MvPolynomial.coeff_coe] at agree
    rw [linearRow,← coeff_zero_eq_constantCoeff_apply,coeff_pderiv]
    simp only [Finsupp.zero_apply,Nat.cast_zero,zero_add,mul_one,MvPolynomial.coeff_coe]
    rw [show MvPolynomial.coeff (Finsupp.single j 1) (P a) = _ from row,← agree]
    simp only [gradientRow,H,MvPolynomial.coeff_pderiv,coeff_initialPolynomial,
      show h.order = _ from ord,ENat.toNat_natCast,map_add,Finsupp.degree_single,if_pos (show a.degree+1=m by omega)]
  obtain ⟨dd,rd⟩ := data d (fun z => nz (by rw [z,map_zero,LinearMap.zero_apply]))
  obtain ⟨ed,re⟩ := data e (fun z => nz (by rw [z,map_zero]))
  have independent := rd.symm ▸ re.symm ▸ nz
  refine ⟨P d,P e,independent,fun a b t ca cb high => ?_⟩
  have mem (x : Fin 3 →₀ ℕ) (deg : x.degree = m-1) : ((P x : MvPolynomial (Fin 3) k) : TernarySeries k) ∈ Ideal.span {a,b} := by
    rw [← polynomialTaylor_formal T tc tx]
    exact taylor_coeff_mem_after_translation p T base _ _ t high x (by omega) (deg ▸ off)
  exact span_pair_of_independent_linear_parts a b _ _ ca cb (mem d dd) (mem e ed) independent

end Resolution.Inseparable
