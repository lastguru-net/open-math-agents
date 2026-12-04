import research.Resolution.MonomialCoverDescent
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision

/-! A line through the generic point of an arbitrary prime bounds the
local order of a monomial cover. At a terminal chart of the coordinate
blowup algorithm the ambient order is strictly below p everywhere. -/

noncomputable section
namespace Resolution.MonomialCover

/-- Restriction to a polynomial arc through a prime bounds ambient order
by the degree of the restriction, provided it is nonzero. -/
theorem order_le_arc_degree {A D : Type*} [CommRing A] [CommRing D] [IsDomain D]
    (P : Ideal A) [P.IsPrime] (arc : A →+* Polynomial D)
    (center : ∀ a, Polynomial.X ∣ arc a ↔ a ∈ P) (f : A) (non : arc f ≠ 0) (n : ℕ)
    (ord : algebraMap A (Localization.AtPrime P) f ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P)^n) :
    n ≤ (arc f).natDegree := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P),← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at ord
  obtain ⟨s,hs,hprod⟩ := ord
  have le : P.map arc ≤ Ideal.span {Polynomial.X} := Ideal.map_le_iff_le_comap.mpr
    fun a ha => Ideal.mem_span_singleton.mpr ((center a).mpr ha)
  have mem := Ideal.mem_map_of_mem arc hprod
  rw [Ideal.map_pow,map_mul] at mem
  have top := Ideal.pow_right_mono le n mem
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at top
  have div := Polynomial.prime_X.pow_dvd_of_dvd_mul_left n (mt (center s).mp hs) top
  simpa using Polynomial.natDegree_le_of_dvd div non

open MvPolynomial Resolution.MonicCover
variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem equation_eq {p : ℕ} (hp : 0 < p) (d : σ →₀ ℕ) (c : k) :
    equation p (coefficients p d c) = X none^p + rename some (monomial d c) := by
  unfold equation
  congr 1
  rw [Finset.sum_eq_single (⟨0,hp⟩ : Fin p)]
  · simp [coefficients]
  · intro i _ ne
    have nz : (i : ℕ) ≠ 0 := fun eq => ne (Fin.ext eq)
    simp [coefficients,nz]
  · simp

omit [DecidableEq σ] in
/-- At every ambient prime, a nonconstant base monomial of degree below
p makes the local order of the equation strictly less than p. -/
theorem local_order_improves {p : ℕ} (d : σ →₀ ℕ) {c : k} (hc : c ≠ 0)
    (pos : 0 < d.degree) (small : d.degree < p)
    (P : Ideal (MvPolynomial (Option σ) k)) [P.IsPrime] :
    algebraMap _ (Localization.AtPrime P) (equation p (coefficients p d c)) ∉
      IsLocalRing.maximalIdeal (Localization.AtPrime P)^p := by
  classical
  let D := MvPolynomial (Option σ) k ⧸ P
  let q := Ideal.Quotient.mk P
  let κ := q.comp MvPolynomial.C
  let v : Option σ → Polynomial D := fun i => match i with
    | none => Polynomial.C (q (X none))
    | some a => Polynomial.X + Polynomial.C (q (X (some a)))
  let arc := eval₂Hom (Polynomial.C.comp κ) v
  have sectionEq : (Polynomial.evalRingHom 0).comp arc = q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [arc,κ]
    · intro i
      cases i <;> simp [arc,v]
  have center (a) : Polynomial.X ∣ arc a ↔ a ∈ P := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
    change ((Polynomial.evalRingHom 0).comp arc) a = 0 ↔ _
    rw [sectionEq]
    exact Ideal.Quotient.eq_zero_iff_mem
  let h := ∏ i : σ, (Polynomial.X + Polynomial.C (q (X (some i)))) ^ d i
  have hd : h.natDegree = d.degree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_add_C _).pow _)]
    simp only [Polynomial.natDegree_pow,Polynomial.natDegree_X_add_C,mul_one]
    exact (d.sum_fintype (fun _ n => n) (by simp)).symm
  have κc : κ c ≠ 0 := (map_ne_zero κ).mpr hc
  let f := equation p (coefficients p d c)
  have arcEq : arc f = Polynomial.C ((q (X none))^p) + Polynomial.C (κ c)*h := by
    rw [show f = _ from equation_eq (pos.trans small) d c,monomial_eq,d.prod_fintype _ (by simp)]
    simp [arc,map_prod,v,h,κ]
  have deg : (arc f).natDegree = d.degree := by
    rw [arcEq,Polynomial.natDegree_C_add,Polynomial.natDegree_C_mul κc,hd]
  have non : arc f ≠ 0 := fun hx => by simp [hx] at deg; omega
  intro ord
  exact small.not_ge ((order_le_arc_degree P arc center f non p ord).trans_eq deg)

/-- A finite tree of the base charts of actual coordinate blowups. At each
leaf the original order p has disappeared at every ambient prime. The
charts in the second constructor cover by MonicCover.coordinate_charts_cover,
and chart_equiv identifies their equations with the specified children. -/
inductive Reduction (p : ℕ) (c : k) : (σ →₀ ℕ) → Prop
  | improved (d : σ →₀ ℕ) (small : d.degree < p)
      (improvement : ∀ (P : Ideal (MvPolynomial (Option σ) k)) [P.IsPrime],
        algebraMap _ (Localization.AtPrime P) (equation p (coefficients p d c)) ∉
        IsLocalRing.maximalIdeal (Localization.AtPrime P)^p) : Reduction p c d
  | blowup (d : σ →₀ ℕ) (S : Finset σ) (minimal : MinimalCenter p d S)
      (charts : ∀ j ∈ S, Reduction p c (dividedExponent p d S j)) : Reduction p c d

/-- The monomial case of local multiplicity improvement. One may follow
any base chart after each permissible blowup and the descent always ends. -/
theorem finite_improvement (p : ℕ) (d : σ →₀ ℕ) {c : k} (hc : c ≠ 0)
    (clean : ¬ ∀ i, p ∣ d i) : Reduction p c d := by
  revert clean
  apply (wellFounded_steps (σ := σ) p).induction d
  intro d ih clean
  by_cases big : p ≤ d.degree
  · obtain ⟨S,hs⟩ := exists_minimalCenter p d big
    exact .blowup d S hs (fun j hj => ih _ ⟨S,j,hs,hj,rfl⟩
      (divided_not_multiple p d S j hj hs.1 clean))
  · have pos : 0 < d.degree := by
      by_contra! zero
      have dz := (Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero zero)
      exact clean (by simp [dz])
    exact .improved d (lt_of_not_ge big) fun P _ => local_order_improves d hc pos (lt_of_not_ge big) P

end Resolution.MonomialCover
