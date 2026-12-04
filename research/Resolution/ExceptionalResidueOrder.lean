import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic

/-! Bounds on exceptional residue order after subtracting a local pth power.
This is the polynomial calculation behind Cossart–Piltant Lemma 6.7. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Polynomial
variable {k : Type*} [Field k] (p : ℕ) [CharP k p]

/-- Multiplying by the coordinate clears the logarithmic derivative of
a boundary monomial, leaving a polynomial of degree at most deg F. -/
private theorem log_derivative_boundary (a : ℕ) (F : k[X]) :
    X * derivative (X^a*F) = X^a * (C (a:k)*F + X*derivative F) := by
  cases a with
  | zero => simp
  | succ a =>
    rw [derivative_mul,derivative_pow_succ,derivative_X,pow_succ]
    simp only [Nat.cast_succ]
    ring

private theorem degree_log_derivative (a : ℕ) (F : k[X]) :
    (C (a:k)*F+X*derivative F).natDegree ≤ F.natDegree := by
  apply (natDegree_add_le _ _).trans (max_le _ _)
  · simpa using (show (C (a:k)*F).natDegree ≤ _ from natDegree_mul_le)
  · by_cases zero : F.natDegree = 0
    · simp [derivative_of_natDegree_zero zero]
    · calc (X*derivative F).natDegree ≤ (X : k[X]).natDegree+(derivative F).natDegree := natDegree_mul_le
           _ ≤ F.natDegree := by
             rw [natDegree_X]
             have small := natDegree_derivative_lt zero
             omega

private theorem derivative_cleared (V H U : k[X]) :
    derivative (V^p*H-U^p) = V^p*derivative H := by
  simp [derivative_sub,derivative_mul,derivative_pow]

/-- In a perfect residue field a non-pth-power polynomial is detected by
its ordinary derivative, including polynomials whose degree is divisible by p. -/
theorem derivative_ne_zero_of_not_pth_power [Fact p.Prime] [PerfectField k] (H : k[X])
    (clean : ¬ ∃ G : k[X], G^p=H) : H.derivative ≠ 0 := by
  intro zero
  apply clean
  let fr := frobeniusEquiv k p
  refine ⟨(H.contract p).map fr.symm.toRingHom,?_⟩
  rw [← map_frobenius_expand p,Polynomial.map_expand,Polynomial.map_map]
  have id : (frobenius k p).comp fr.symm.toRingHom = RingHom.id _ :=
    RingHom.ext fun z => fr.apply_symm_apply z
  rw [id,Polynomial.map_id,expand_contract p zero (Fact.out : p.Prime).ne_zero]

/-- An arbitrary rational pth-power correction U/V has order at most
1+⌊deg(F)/deg(P)⌋. When the order is divisible by p, differentiating
preserves its full power of P and the bound improves by one. -/
theorem exceptional_residue_order_bound (P F U V : k[X]) (a e : ℕ)
    (irr : Irreducible P) (degree : 0 < P.natDegree) (axis : a=0 ∨ ¬ P ∣ X) (den : ¬ P ∣ V)
    (detected : C (a:k)*F+X*derivative F ≠ 0)
    (van : P^e ∣ V^p*(X^a*F)-U^p) :
    e ≤ 1+F.natDegree/P.natDegree ∧ (p ∣ e → e ≤ F.natDegree/P.natDegree) := by
  let D := C (a:k)*F+X*derivative F
  have axisUnit : IsCoprime P (X^a) := by
    rcases axis with rfl | h
    · rw [pow_zero]
      exact ⟨0,1,by simp⟩
    · exact (irr.coprime_iff_not_dvd.mpr h).pow_right
  have bound (s : ℕ) (hd : P^s ∣ derivative (V^p*(X^a*F)-U^p)) : s ≤ F.natDegree/P.natDegree := by
    rw [derivative_cleared p] at hd
    have hv : IsCoprime (P^s) (V^p) := (irr.coprime_iff_not_dvd.mpr den).pow
    have hx : IsCoprime (P^s) (X^a) := axisUnit.pow_left
    have hd' := (hv.dvd_of_dvd_mul_left hd).mul_left X
    rw [log_derivative_boundary] at hd'
    have hD : P^s ∣ D := hx.dvd_of_dvd_mul_left hd'
    have small := (natDegree_le_of_dvd hD detected).trans (degree_log_derivative a F)
    rw [natDegree_pow] at small
    exact (Nat.le_div_iff_mul_le degree).mpr small
  have small := bound (e-1) (pow_sub_one_dvd_derivative_of_pow_dvd van)
  refine ⟨by omega,fun div => bound e ?_⟩
  obtain ⟨W,hW⟩ := van
  rw [hW,derivative_mul,derivative_pow,(CharP.cast_eq_zero_iff k p e).mpr div]
  simp

/-- Without the boundary monomial the derivative has degree strictly below
deg F. A nonrational closed point therefore forces a strictly smaller order
than deg F whenever this degree exceeds one. -/
theorem exceptional_residue_order_no_boundary (P F U V : k[X]) (e : ℕ)
    (irr : Irreducible P) (degree : 0 < P.natDegree) (den : ¬ P ∣ V)
    (detected : F.derivative ≠ 0) (van : P^e ∣ V^p*F-U^p) :
    e ≤ 1+(F.natDegree-1)/P.natDegree ∧
      (1 < P.natDegree → 1 < F.natDegree → e < F.natDegree) := by
  have hd := pow_sub_one_dvd_derivative_of_pow_dvd van
  rw [derivative_cleared p] at hd
  have hv : IsCoprime (P^(e-1)) (V^p) := (irr.coprime_iff_not_dvd.mpr den).pow
  have small := (natDegree_le_of_dvd (hv.dvd_of_dvd_mul_left hd) detected).trans (natDegree_derivative_le F)
  rw [natDegree_pow] at small
  have bound := (Nat.le_div_iff_mul_le degree).mpr small
  refine ⟨by omega,fun d f => ?_⟩
  have prod := Nat.mul_le_mul_left (e-1) d
  omega

/-- Exceptional-line estimate directly in terms of the prepared initial
polynomial. The numerator and denominator of the correcting root are
arbitrary apart from invertibility of its denominator at the chosen point. -/
theorem exceptional_residue_order_of_not_pth_power [Fact p.Prime] [PerfectField k]
    (P F U V : k[X]) (a e : ℕ) (irr : Irreducible P) (degree : 0 < P.natDegree)
    (axis : a=0 ∨ ¬ P ∣ X) (den : ¬ P ∣ V) (clean : ¬ ∃ G : k[X], G^p=X^a*F)
    (van : P^e ∣ V^p*(X^a*F)-U^p) :
    e ≤ 1+F.natDegree/P.natDegree ∧ (p ∣ e → e ≤ F.natDegree/P.natDegree) := by
  apply exceptional_residue_order_bound p P F U V a e irr degree axis den _ van
  intro hz
  have eq := log_derivative_boundary a F
  rw [hz,mul_zero,mul_eq_zero] at eq
  exact derivative_ne_zero_of_not_pth_power p _ clean (eq.resolve_left X_ne_zero)

private theorem clear_local_pth_power {A : Type*} [CommRing A] (I : Ideal A) [I.IsMaximal]
    (H : A) (g : Localization.AtPrime I) (e : ℕ)
    (van : algebraMap A _ H - g^p ∈ IsLocalRing.maximalIdeal (Localization.AtPrime I)^e) :
    ∃ U V : A, V ∉ I ∧ V^p*H-U^p ∈ I^e := by
  let R := Localization.AtPrime I
  let i := algebraMap A R
  obtain ⟨⟨U,V⟩,h⟩ := IsLocalization.surj I.primeCompl g
  have eq : g*i V = i U := h
  refine ⟨U,V,V.2,?_⟩
  rw [← IsLocalization.AtPrime.under_maximalIdeal_pow I R e]
  change i ((V:A)^p*H-U^p) ∈ IsLocalRing.maximalIdeal R^e
  have id : i ((V:A)^p*H-U^p) = (i V)^p*(i H-g^p) := by
    rw [map_sub,map_mul,map_pow,map_pow,← eq,mul_pow]
    ring
  rw [id]
  exact (IsLocalRing.maximalIdeal R^e).mul_mem_left _ van

/-- An order-two coincidence with any local pth power forces the closed
point to divide the ordinary derivative of the exceptional polynomial. -/
theorem derivative_dvd_of_local_square (P H : k[X]) (irr : Irreducible P) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    ∀ g : R, algebraMap k[X] R H-g^p ∈ IsLocalRing.maximalIdeal R^2 → P ∣ H.derivative := by
  intro I R g hit
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  obtain ⟨U,V,out,cleared⟩ := clear_local_pth_power p I H g 2 hit
  change V^p*H-U^p ∈ Ideal.span {P}^2 at cleared
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at cleared
  have diff := pow_sub_one_dvd_derivative_of_pow_dvd cleared
  simp only [Nat.reduceSub,pow_one,derivative_cleared] at diff
  change V ∉ Ideal.span {P} at out
  rw [Ideal.mem_span_singleton] at out
  exact ((irr.coprime_iff_not_dvd.mpr out).pow_right).dvd_of_dvd_mul_left diff

/-- The irreducible point divides the derivative to order at least e−1.
Its degree times e−1 is strictly below the degree of the prepared polynomial. -/
theorem local_order_degree_product_lt [Fact p.Prime] [PerfectField k]
    (P H : k[X]) (irr : Irreducible P) (degree : 0<P.natDegree) (clean : ¬ ∃ G : k[X], G^p=H) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    ∀ (g : R) (e : ℕ), algebraMap k[X] R H-g^p ∈ IsLocalRing.maximalIdeal R^e → P.natDegree*(e-1)<H.natDegree := by
  intro I R g e van
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  obtain ⟨U,V,hv,cleared⟩ := clear_local_pth_power p I H g e van
  change V^p*H-U^p ∈ Ideal.span {P}^e at cleared
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at cleared
  have deriv := derivative_ne_zero_of_not_pth_power p H clean
  have nz : H.natDegree ≠ 0 := fun zero => deriv (derivative_of_natDegree_zero zero)
  have bound := (exceptional_residue_order_no_boundary p P H U V e irr degree
    (fun h => hv (Ideal.mem_span_singleton.mpr h)) deriv cleared).1
  have le : e-1 ≤ (H.natDegree-1)/P.natDegree := Nat.sub_le_iff_le_add.mpr (by simpa only [Nat.add_comm] using bound)
  have size := (Nat.le_div_iff_mul_le degree).mp le
  rw [Nat.mul_comm] at size
  exact size.trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero nz) (by decide))

theorem local_order_le_full_degree [Fact p.Prime] [PerfectField k]
    (P H : k[X]) (irr : Irreducible P) (degree : 0<P.natDegree) (clean : ¬ ∃ G : k[X], G^p=H) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    ∀ (g : R) (e : ℕ), algebraMap k[X] R H-g^p ∈ IsLocalRing.maximalIdeal R^e → e ≤ H.natDegree := by
  intro I R g e van
  have bound := local_order_degree_product_lt p P H irr degree clean g e van
  have le : 1*(e-1) ≤ P.natDegree*(e-1) := Nat.mul_le_mul_right _ degree
  rw [Nat.one_mul] at le
  omega

/-- At an actual closed point of the exceptional affine line, every local
correction satisfies the degree bound. In the absence of a boundary factor,
a nonrational closed point gives a strict improvement for deg F>1. -/
theorem local_exceptional_residue_order [Fact p.Prime] [PerfectField k]
    (P F : k[X]) (a : ℕ) (irr : Irreducible P) (degree : 0 < P.natDegree)
    (axis : a=0 ∨ ¬ P ∣ X) (clean : ¬ ∃ G : k[X], G^p=X^a*F) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    ∀ (g : R) (e : ℕ), algebraMap k[X] R (X^a*F)-g^p ∈ IsLocalRing.maximalIdeal R^e →
      e ≤ 1+F.natDegree/P.natDegree ∧ (p ∣ e → e ≤ F.natDegree/P.natDegree) ∧
      (a=0 → 1<P.natDegree → 1<F.natDegree → e<F.natDegree) := by
  intro I R g e van
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  obtain ⟨U,V,hv,cleared⟩ := clear_local_pth_power p I (X^a*F) g e van
  have den : ¬ P ∣ V := fun h => hv (Ideal.mem_span_singleton.mpr h)
  change V^p*(X^a*F)-U^p ∈ Ideal.span {P}^e at cleared
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at cleared
  obtain ⟨bound,sharp⟩ := exceptional_residue_order_of_not_pth_power p P F U V a e irr degree axis den clean cleared
  refine ⟨bound,sharp,fun zero => ?_⟩
  subst a
  simp only [pow_zero,one_mul] at clean cleared
  exact (exceptional_residue_order_no_boundary p P F U V e irr degree den
    (derivative_ne_zero_of_not_pth_power p F clean) cleared).2

end Resolution.ArtinSchreier
