import research.Resolution.CoordinateCurvePrime
import research.Resolution.LocalPolynomialOrder

/-! The numerical curve-center test at the actual generic point. For this
coordinate curve, passing to its generic point detects the ordinary ideal
powers of the monic cover equation. -/
noncomputable section
namespace Resolution.LocalPolynomialOrder
open Polynomial IsLocalRing
variable {R : Type*} [CommRing R]

/-- If every power of a base prime is saturated by elements outside the
prime, the Taylor coefficient test over it survives localization at (P,Z). -/
theorem mem_local_center_pow_of_saturated (P : Ideal R) [P.IsPrime]
    (cancel : ∀ n : ℕ, ∀ {s a : R}, s ∉ P → s*a ∈ P^n → a ∈ P^n)
    (n : ℕ) (g : R[X]) :
    let J := P.comap (evalRingHom 0)
    let S := Localization.AtPrime J
    algebraMap R[X] S g ∈ (maximalIdeal S)^n ↔ ∀ i, g.coeff i ∈ P^(n-i) := by
  intro J S
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal J S,← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff J.primeCompl S]
  constructor
  · rintro ⟨s,hs,clear⟩
    have out : s.coeff 0 ∉ P := by simpa [J,coeff_zero_eq_eval_zero] using hs
    have jet := (mem_center_zero_pow P (s*g) n).mp clear
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      let A := Finset.HasAntidiagonal.antidiagonal i
      let f (z : ℕ × ℕ) := s.coeff z.1*g.coeff z.2
      have mem : (0,i) ∈ A := Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add i)
      have total := jet i
      rw [coeff_mul] at total
      change ∑ z ∈ A, f z ∈ P^(n-i) at total
      rw [← Finset.sum_erase_add A f mem] at total
      have rest : ∑ z ∈ A.erase (0,i), f z ∈ P^(n-i) := by
        apply Ideal.sum_mem
        rintro ⟨a,b⟩ hab
        obtain ⟨ne,inside⟩ := Finset.mem_erase.mp hab
        have eq : a+b=i := Finset.HasAntidiagonal.mem_antidiagonal.mp inside
        have lt : b < i := by
          by_contra! h
          apply ne
          exact Prod.ext (by omega) (by omega)
        apply (P^(n-i)).mul_mem_left
        exact Ideal.pow_le_pow_right (by omega : n-i ≤ n-b) (ih b lt)
      exact cancel _ out (((P^(n-i)).add_mem_iff_right rest).mp total)
  · intro test
    exact ⟨1,J.primeCompl.one_mem,by rw [one_mul]; exact (mem_center_zero_pow P g n).mpr test⟩

end Resolution.LocalPolynomialOrder

namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k : Type*} [Field k]

/-- Exact order p at the generic point of the formal curve, with both
directions stated in the actual ambient local ring. -/
theorem generic_curve_order_iff (p : ℕ) (hp : 1<p) (M F : MvPowerSeries (Fin 3) k) :
    let P := coordinateCurveIdeal k
    let J := P.comap (Polynomial.evalRingHom 0)
    let S := Localization.AtPrime J
    let h := algebraMap _ S (coverPolynomial p M F)
    (h ∈ (maximalIdeal S)^p ∧ h ∉ (maximalIdeal S)^(p+1)) ↔ HasCurveCenterOrder p 1 M F := by
  intro P J S h
  have eq : Ideal.span (X '' (insert (1:Fin 3) (({0} : Finset (Fin 3)) : Set (Fin 3)))) = P := by
    simp only [Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,P,coordinateCurveIdeal,Set.pair_comm]
  constructor
  · rintro ⟨low,_⟩
    have jet := (LocalPolynomialOrder.mem_local_center_pow_of_saturated P coordinateCurveIdeal_cancel p _).mp low
    have linear : (coverPolynomial p M F).coeff 1 = -M := by
      simp [coverPolynomial,Polynomial.coeff_X_pow,(show 1≠p by omega)]
    have const : (coverPolynomial p M F).coeff 0 = F := by
      simp [coverPolynomial,Polynomial.coeff_X_pow,(show 0≠p by omega)]
    rw [HasCurveCenterOrder,eq]
    exact ⟨by simpa [linear] using jet 1,by simpa [const] using jet 0⟩
  · intro order
    rw [HasCurveCenterOrder,eq] at order
    exact cover_local_order_of_center_powers p hp P M F order.1 order.2

/-- Under the supporting-point and abscissa hypotheses of (6.40), the
ambient equation has order exactly p at the generic point of the curve
if and only if D+d ≥ 1. -/
theorem generic_curve_threshold (p : ℕ) (hp : 1<p) (M F : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (front : ∀ v ∈ projectedRegion (polyhedron p M F) D d e, 1 ≤ v.1)
    (contact : ∃ x ∈ polyhedron p M F, x 0+x 1=D+d) :
    let J := (coordinateCurveIdeal k).comap (Polynomial.evalRingHom 0)
    let S := Localization.AtPrime J
    let h := algebraMap _ S (coverPolynomial p M F)
    (h ∈ (maximalIdeal S)^p ∧ h ∉ (maximalIdeal S)^(p+1)) ↔ 1 ≤ D+d :=
  (generic_curve_order_iff p hp M F).trans (curve_center_threshold p hp M F D d e axis front contact)

end Resolution.ArtinSchreier
