import research.Resolution.TranslatedExceptionalOrder
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! Finite jets transfer the exceptional order estimate to arbitrary
translations with coefficients in the completed local ring of the line. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing

/-- Every series over a completed local coefficient ring can be replaced
modulo a prescribed power by a series over the original ring. The same
choice works for every coefficient of a translated equation. -/
theorem approximate_completed_translation {A σ : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (p n : ℕ) (g : MvPowerSeries σ A) (z : MvPowerSeries σ (AdicCompletion (maximalIdeal A) A)) :
    ∃ w : MvPowerSeries σ A, ∀ b, coeff b (map (algebraMap A (AdicCompletion (maximalIdeal A) A)) g-z^p) ∈
      maximalIdeal (AdicCompletion (maximalIdeal A) A)^n → coeff b (g-w^p) ∈ maximalIdeal A^n := by
  let m := maximalIdeal A
  let S := AdicCompletion m A
  let i := algebraMap A S
  let q := Ideal.Quotient.mk (m^n)
  let ev := (AdicCompletion.evalₐ m n).toRingHom
  have base : ev.comp i = q := RingHom.ext (fun x => AdicCompletion.evalₐ_of m n x)
  have kill : maximalIdeal S^n ≤ RingHom.ker ev := by
    rw [AdicCompletion.maximalIdeal_eq_map,← Ideal.map_pow]
    apply Ideal.map_le_iff_le_comap.mpr
    change m^n ≤ RingHom.ker (ev.comp i)
    simp [base,q]
  choose c hc using fun t : σ →₀ ℕ => Ideal.Quotient.mk_surjective (ev (coeff t z))
  let w : MvPowerSeries σ A := c
  have matchJets : map q w = map ev z := by ext t; exact hc t
  refine ⟨w,fun b hb => ?_⟩
  have van : ev (coeff b (map i g-z^p)) = 0 := kill hb
  have h : map q (g-w^p) = map ev (map i g-z^p) := by
    rw [map_sub,map_sub,map_pow,map_pow,matchJets,MvPowerSeries.map_map,base]
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((congrArg (coeff b) h).trans van)

/-- The exceptional order estimate for a prepared face slice in the
completed chart, independently of coefficients off that face. -/
theorem completed_slice_order_bound {k : Type*} [Field k] [PerfectField k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (g : MvPowerSeries (Fin 2) (Polynomial k))
    (i m a : ℕ) (G : Polynomial k) (fac : coeff (planeIndex i m) g = Polynomial.X^a*G) (nz : G ≠ 0)
    (prepared : p ∣ i → p ∣ m → ¬ ∃ U : Polynomial k, U^p=coeff (planeIndex i m) g)
    (P : Polynomial k) (irr : Irreducible P) (degree : 0 < P.natDegree) (axis : a=0 ∨ ¬ P ∣ Polynomial.X) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    ∀ (z : MvPowerSeries (Fin 2) S) (e : ℕ),
      coeff (planeIndex i m) (map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)-z^p) ∈ maximalIdeal S^e →
      e ≤ 1+G.natDegree/P.natDegree ∧ ((¬ p ∣ i ∨ ¬ p ∣ m ∨ p ∣ e) → e ≤ G.natDegree/P.natDegree) ∧
      (a=0 → 1 < P.natDegree → 1 < G.natDegree → e < G.natDegree) := by
  intro I R S z e high
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  obtain ⟨w,h⟩ := approximate_completed_translation p e (map (algebraMap (Polynomial k) R) g) z
  exact localized_slice_order_bound p g i m a G fac nz prepared P irr degree axis w e (h _ high)

/-- The unfactored exceptional coefficient bounds all completed local
orders. At a nonrational closed point the bound is strict in degree > 1. -/
theorem completed_full_degree {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (i m : ℕ)
    (nz : coeff (planeIndex i m) g ≠ 0)
    (prepared : p ∣ i → p ∣ m → ¬ ∃ U : Polynomial k, U^p=coeff (planeIndex i m) g)
    (P : Polynomial k) (irr : Irreducible P) (degree : 0<P.natDegree) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    let H := coeff (planeIndex i m) g
    ∀ (z : MvPowerSeries (Fin 2) S) (n : ℕ),
      coeff (planeIndex i m) (map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)-z^p) ∈ maximalIdeal S^n →
        n ≤ H.natDegree ∧ (1<P.natDegree → 1<H.natDegree → n<H.natDegree) := by
  intro I R S H z n high
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  obtain ⟨w,jet⟩ := approximate_completed_translation p n (map (algebraMap (Polynomial k) R) g) z
  have fac : coeff (planeIndex i m) g=Polynomial.X^0*H := by simp [H]
  exact ⟨localized_full_degree p g i m nz prepared P irr degree w n (jet _ high),
    (completed_slice_order_bound p g i m 0 H fac nz prepared P irr degree (Or.inl rfl) z n high).2.2 rfl⟩

/-- The derivative degree bound survives arbitrary completed ordinate translations. -/
theorem completed_degree_product_lt {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (i m : ℕ)
    (nz : coeff (planeIndex i m) g ≠ 0)
    (prepared : p ∣ i → p ∣ m → ¬ ∃ U : Polynomial k, U^p=coeff (planeIndex i m) g)
    (P : Polynomial k) (irr : Irreducible P) (degree : 0<P.natDegree) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    let H := coeff (planeIndex i m) g
    ∀ (z : MvPowerSeries (Fin 2) S) (n : ℕ), 0<n →
      coeff (planeIndex i m) (map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)-z^p) ∈ maximalIdeal S^n →
        P.natDegree*(n-1)<H.natDegree := by
  intro I R S H z n pos high
  obtain ⟨w,jet⟩ := approximate_completed_translation p n (map (algebraMap (Polynomial k) R) g) z
  exact localized_degree_product_lt p g i m nz prepared P irr degree w n pos (jet _ high)

/-- The checked nonrational-point bound continues to hold against a
translation with arbitrary coefficients in the completion at P. -/
theorem completed_point_chart_order {k : Type*} [Field k] [PerfectField k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (f : MvPowerSeries (Fin 3) k) (clean : ∀ d, coeff (p • d) f = 0)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables f = X 1^p*g)
    (i m a : ℕ) (G : Polynomial k) (fac : coeff (planeIndex i m) g = Polynomial.X^a*G) (nz : G ≠ 0)
    (P : Polynomial k) (irr : Irreducible P) (degree : 0 < P.natDegree) (axis : a=0 ∨ ¬ P ∣ Polynomial.X) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    ∀ (z : MvPowerSeries (Fin 2) S) (e : ℕ),
      coeff (planeIndex i m) (map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)-z^p) ∈ maximalIdeal S^e →
      e ≤ 1+G.natDegree/P.natDegree ∧ ((¬ p ∣ i ∨ ¬ p ∣ m ∨ p ∣ e) → e ≤ G.natDegree/P.natDegree) ∧
      (a=0 → 1 < P.natDegree → 1 < G.natDegree → e < G.natDegree) := by
  have hn : coeff (planeIndex i m) g ≠ 0 := fac ▸ mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) nz
  exact completed_slice_order_bound p g i m a G fac nz
    (fun di dm => exceptional_slice_not_pth_power p f clean g pull i m di dm hn) P irr degree axis

end Resolution.ArtinSchreier
