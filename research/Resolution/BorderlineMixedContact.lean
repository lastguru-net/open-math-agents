import research.Resolution.MixedHasseOrdinate
import research.Resolution.NormalMixedCurveTermination
import research.Resolution.SmoothDivisorDerivativeCriterion
import research.Resolution.FormalMonomialParameters

/-! Polynomial equations containing the full-order centers of a normal
mixed cover. One equation is a smooth parameter. Normality forces an
additional equation which is nonzero on that formal surface. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable
variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "Series" => TernarySeries k
local notation "Poly" => MvPolynomial (Fin 3) k

omit [Fact p.Prime] in
/-- A polynomial of ordinary order strictly between zero and p has
a polynomial Taylor coefficient which is a smooth parameter in every
formal ideal along which that order is attained. -/
theorem polynomial_contact_parameter (M : Poly) (m : ℕ) (pos : 0 < m) (small : m < p)
    (ord : (M : Series).order=m) :
    ∃ (H : Poly) (i : Fin 3), constantCoeff (H:Series)=0 ∧ coeff (Finsupp.single i 1) (H:Series)≠0 ∧
      ∀ I : Ideal Series, (M:Series)∈I^m → (H:Series)∈I := by
  obtain ⟨⟨a,nz,deg⟩,low⟩ := order_eq_nat.mp ord
  have ne : a≠0 := by intro z; simp [z] at deg; omega
  obtain ⟨i,active⟩ := DFunLike.ne_iff.mp ne
  have ai : 0 < a i := Nat.pos_of_ne_zero active
  let d := a-Finsupp.single i 1
  have add : d+Finsupp.single i 1=a := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr ai)
  have size : d.degree+1=m := by simpa only [map_add,Finsupp.degree_single,deg] using congrArg Finsupp.degree add
  let H := MvPolynomial.coeff d (polynomialTaylor M)
  have c0 : constantCoeff (H:Series)=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe]
    change MvPolynomial.constantCoeff (MvPolynomial.coeff d (polynomialTaylor M))=0
    rw [polynomialTaylor_specialize,← MvPolynomial.coeff_coe]
    exact low d (by omega)
  have c1 : coeff (Finsupp.single i 1) (H:Series)≠0 := by
    rw [MvPolynomial.coeff_coe,polynomialTaylor_linear,MvPolynomial.coeff_pderiv,add]
    rw [MvPolynomial.coeff_coe] at nz
    apply mul_ne_zero nz
    have eq : d i+1=a i := by simpa using DFunLike.congr_fun add i
    have upper := (Finsupp.le_degree i a).trans_eq deg
    rw [← Nat.cast_one (R := k),← Nat.cast_add,eq]
    exact (CharP.cast_eq_zero_iff k p _).not.mpr (Nat.not_dvd_of_pos_of_lt ai (by omega))
  obtain ⟨T,base,tc,tx⟩ := exists_formal_taylor (Fin 3) k
  refine ⟨H,i,c0,c1,fun I hm => ?_⟩
  change ((MvPolynomial.coeff d (polynomialTaylor M) : Poly) : Series)∈I
  rw [← polynomialTaylor_formal T tc tx]
  exact taylor_coeff_mem T base I hm d (by omega)

/-- For a normal polynomial cover with linear coefficient of order p−1,
every equimultiple formal base ideal contains H and Q. The first is a
smooth parameter and the second is nonzero modulo the first. -/
theorem borderline_contact_equations (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))] :
    ∃ (H Q : Poly) (i : Fin 3), constantCoeff (H:Series)=0 ∧ coeff (Finsupp.single i 1) (H:Series)≠0 ∧
      ¬ (H:Series) ∣ (Q:Series) ∧ ∀ (I : Ideal Series) (t : Series),
        (M:Series)∈I^(p-1) → (F:Series)-t^p+(M:Series)*t∈I^p → (H:Series)∈I ∧ (Q:Series)∈I := by
  have pp := (Fact.out : p.Prime).one_lt
  obtain ⟨H,i,c0,c1,all⟩ := polynomial_contact_parameter p M (p-1) (by omega) (by omega) ord
  obtain ⟨d,z,_,jets⟩ := polynomial_hasse_ordinate p M F ord
  let G := d^p*F-z^p+d^(p-1)*M*z
  let J := Ideal.span {(H:Series)}
  have du : IsUnit (pderiv k i (H:Series)) := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by
    simpa only [← coeff_zero_eq_constantCoeff_apply,coeff_pderiv,zero_add,Finsupp.zero_apply,Nat.cast_zero,mul_one] using c1))
  have hn : (H:Series)≠0 := by intro zero; exact c1 (by rw [zero,map_zero])
  have no : ¬ ((H:Series)^(p-1)∣(M:Series) ∧ (H:Series)^p∣(G:Series)) := by
    intro ⟨mh,gh⟩
    have jm : (M:Series)∈J^(p-1) := by simpa only [J,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using mh
    obtain ⟨t,th⟩ := (jets J jm).2.mpr (by
      simpa only [J,G,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using gh)
    have fd : (H:Series)^p∣(F:Series)-t^p+(M:Series)*t := by
      simpa only [J,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using th
    let : CharP Series p := charP_of_injective_ringHom MvPowerSeries.C_injective p
    have neg : (-t)^p= -t^p := by
      simpa only [zero_sub,zero_pow (Fact.out : p.Prime).ne_zero] using sub_pow_char (p := p) (0:Series) t
    apply normal_mixed_excludes_translated_scaling p (H:Series) (-t) (M:Series) (F:Series)
      (mem_nonZeroDivisors_of_ne_zero hn) (by rw [isUnit_iff_constantCoeff,c0]; exact not_isUnit_zero)
    exact ⟨mh,by simpa only [neg,mul_neg,sub_neg_eq_add,← sub_eq_add_neg] using fd⟩
  have witness (A : Poly) (m : ℕ) (le : m≤p) (fail : ¬ (H:Series)^m∣(A:Series)) :
      ∃ (Q : Poly), ¬ (H:Series)∣(Q:Series) ∧ ∀ I : Ideal Series, (A:Series)∈I^m → (Q:Series)∈I := by
    obtain ⟨r,lt,miss⟩ : ∃ r < m, ¬ (H:Series)∣(pderiv k i)^[r] (A:Series) := by
      by_contra! h
      exact fail (smooth_divisor_power_of_partials p i _ hn du m le _ h)
    refine ⟨(MvPolynomial.pderiv i)^[r] A,by rwa [iterated_poly_partial],fun I mem => ?_⟩
    rw [iterated_poly_partial]
    exact iterated_partial_mem_center i m r lt _ I mem
  by_cases lin : (H:Series)^(p-1)∣(M:Series)
  · obtain ⟨Q,miss,cut⟩ := witness G p le_rfl (fun h => no ⟨lin,h⟩)
    exact ⟨H,Q,i,c0,c1,miss,fun I t ml h => ⟨all I ml,cut I ((jets I ml).2.mp ⟨t,h⟩)⟩⟩
  · obtain ⟨Q,miss,cut⟩ := witness M (p-1) (by omega) lin
    exact ⟨H,Q,i,c0,c1,miss,fun I _ ml _ => ⟨all I ml,cut I ml⟩⟩

end Resolution.ArtinSchreier
