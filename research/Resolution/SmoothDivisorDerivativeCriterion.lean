import research.Resolution.EquimultipleCurveDifferentials
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! Up to order p, the successive ordinary derivatives in a direction
transverse to a smooth divisor detect its ordinary ideal powers. -/
noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries
variable {σ k : Type*} [Field k]
local notation "S" => MvPowerSeries σ k

private theorem lift_divisor_power (p : ℕ) [CharP k p] (i : σ) (H F : S) (hn : H ≠ 0)
    (du : IsUnit (pderiv k i H)) (r : ℕ) (small : r+1<p)
    (old : H^(r+1) ∣ F) (der : H^(r+1) ∣ pderiv k i F) : H^(r+2) ∣ F := by
  obtain ⟨g,rfl⟩ := old
  obtain ⟨s,hs⟩ := der
  let c : S := ((r+1:ℕ):S)*pderiv k i H
  have cn : IsUnit c := by
    apply IsUnit.mul _ du
    apply isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    rw [map_natCast]
    exact (CharP.cast_eq_zero_iff k p _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) small)
  have relation : H^r*(c*g)=H^r*(H*(s-pderiv k i g)) := by
    rw [Derivation.leibniz,Derivation.leibniz_pow] at hs
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,pow_succ] at hs
    dsimp only [c]
    linear_combination hs
  have cg := mul_left_cancel₀ (pow_ne_zero r hn) relation
  have member : c*g ∈ Ideal.span {H} := Ideal.mem_span_singleton.mpr ⟨_,cg⟩
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (((Ideal.span {H}).unit_mul_mem_iff_mem cn).mp member)
  exact ⟨u,by rw [hu,pow_succ H (r+1),mul_assoc]⟩

/-- The order along a smooth principal divisor can be tested using only
one transverse derivative. The largest allowed exponent is p itself. -/
theorem smooth_divisor_power_of_partials (p : ℕ) [CharP k p] (i : σ) (H : S)
    (hn : H≠0) (du : IsUnit (pderiv k i H)) (m : ℕ) (le : m≤p) (F : S)
    (jets : ∀ r < m, H ∣ (pderiv k i)^[r] F) : H^m ∣ F := by
  induction m generalizing F with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simpa using jets 0 (by omega)
    | succ r =>
      apply lift_divisor_power p i H F hn du r (by omega)
      · exact ih (by omega) F (fun a ha => jets a (by omega))
      · apply ih (by omega)
        intro a ha
        exact jets (a+1) (by omega)

theorem iterated_poly_partial (i : σ) (r : ℕ) (F : MvPolynomial σ k) :
    (((MvPolynomial.pderiv i)^[r] F : MvPolynomial σ k) : S) = (pderiv k i)^[r] (F:S) := by
  induction r generalizing F with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih,pderiv_coe]

theorem iterated_partial_mem_center (i : σ) (m r : ℕ) (lt : r < m) (F : S) (I : Ideal S)
    (high : F∈I^m) : (pderiv k i)^[r] F∈I := by
  have eq (n : ℕ) (x : S) : iteratedPartial (List.replicate n i) x=(pderiv k i)^[n] x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,iteratedPartial,Function.iterate_succ_apply,ih]
  rw [← eq]
  have low : 1+(List.replicate r i).length ≤ m := by simp; omega
  simpa only [pow_one] using iteratedPartial_ideal_pow I (List.replicate r i) 1 (Ideal.pow_le_pow_right low high)

end Resolution.Inseparable
