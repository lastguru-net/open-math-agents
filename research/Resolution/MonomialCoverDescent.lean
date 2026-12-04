import research.Resolution.MonicCoverChartCover

/-! The minimal coordinate center in the monomial case of Cossart–Piltant
Theorem 2.81. Each base chart of the blowup of a degree-p monomial cover
has a strictly smaller exponent sum. -/

noncomputable section
namespace Resolution.MonomialCover
open AlgebraicGeometry MvPolynomial affineBlowUpAlgebra
open Resolution.MonicCover
variable {σ k : Type*} [DecidableEq σ]

def MinimalCenter (p : ℕ) (d : σ →₀ ℕ) (S : Finset σ) : Prop :=
  p ≤ ∑ i ∈ S, d i ∧ ∀ j ∈ S, ∑ i ∈ S.erase j, d i < p

theorem exists_minimalCenter (p : ℕ) (d : σ →₀ ℕ) (large : p ≤ d.degree) :
    ∃ S : Finset σ, MinimalCenter p d S := by
  classical
  let centers := d.support.powerset.filter fun S => p ≤ ∑ i ∈ S, d i
  have non : centers.Nonempty := ⟨d.support,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr le_rfl,large⟩⟩
  obtain ⟨S,hS,minimal⟩ := centers.exists_min_image Finset.card non
  obtain ⟨subset,le⟩ := Finset.mem_filter.mp hS
  refine ⟨S,le,fun j hj => ?_⟩
  by_contra! rm
  have mem : S.erase j ∈ centers := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp subset)),rm⟩
  exact (not_lt_of_ge (minimal _ mem)) (Finset.card_erase_lt_of_mem hj)

def dividedExponent (p : ℕ) (d : σ →₀ ℕ) (S : Finset σ) (j : σ) : σ →₀ ℕ :=
  d.erase j + Finsupp.single j ((∑ i ∈ S, d i) - p)

theorem degree_decreases (p : ℕ) (d : σ →₀ ℕ) (S : Finset σ) (j : σ)
    (hS : MinimalCenter p d S) (hj : j ∈ S) : (dividedExponent p d S j).degree < d.degree := by
  have split := Finset.sum_erase_add S (fun i => d i) hj
  have whole := congrArg Finsupp.degree (Finsupp.single_add_erase j d)
  simp only [map_add,Finsupp.degree_single] at whole
  rw [dividedExponent,map_add,Finsupp.degree_single]
  have := hS.1
  have := hS.2 j hj
  omega

/-- Every possible choice of a minimal center and every possible
chart above it give a well-founded reduction. -/
theorem wellFounded_steps (p : ℕ) : WellFounded (fun e d : σ →₀ ℕ =>
    ∃ (S : Finset σ) (j : σ), MinimalCenter p d S ∧ j ∈ S ∧ e = dividedExponent p d S j) := by
  apply Subrelation.wf (r := fun e d : σ →₀ ℕ => e.degree < d.degree) _ (measure Finsupp.degree).wf
  rintro e d ⟨S,j,hs,hj,rfl⟩
  exact degree_decreases p d S j hs hj

/-- Removing the exceptional pth power preserves the property that the
monomial is not itself a pth power in the exponents. -/
theorem divided_not_multiple (p : ℕ) (d : σ →₀ ℕ) (S : Finset σ) (j : σ) (hj : j ∈ S)
    (big : p ≤ ∑ i ∈ S, d i) (clean : ¬ ∀ i, p ∣ d i) :
    ¬ ∀ i, p ∣ dividedExponent p d S j i := by
  intro div
  apply clean
  have off (i : σ) (ne : i ≠ j) : p ∣ d i := by
    simpa [dividedExponent,Finsupp.erase_ne ne,Finsupp.single_eq_of_ne ne] using div i
  intro i
  by_cases eq : i = j
  · subst i
    have first : p ∣ ∑ i ∈ S.erase j, d i := Finset.dvd_sum fun i hi => off i (Finset.ne_of_mem_erase hi)
    have rest : p ∣ (∑ i ∈ S, d i) - p := by simpa [dividedExponent] using div j
    have total : p ∣ ∑ i ∈ S, d i := by simpa [Nat.sub_add_cancel big] using dvd_add rest (dvd_refl p)
    rw [← Finset.sum_erase_add S (fun i => d i) hj] at total
    exact (Nat.dvd_add_iff_right first).mpr total
  · exact off i eq

variable [Field k] [Fintype σ]

theorem monomial_in_center (c : k) (d : σ →₀ ℕ) (S : Finset σ) :
    monomial d c ∈ coordinateIdeal k (S : Set σ) ^ (∑ i ∈ S, d i) := by
  classical
  let I := coordinateIdeal k (S : Set σ)
  let w (i : σ) := if i ∈ S then d i else 0
  have h (i : σ) : (X i : MvPolynomial σ k)^d i ∈ I^w i := by
    by_cases hi : i ∈ S
    · simp only [w,if_pos hi]
      exact Ideal.pow_mem_pow (X_mem_coordinateIdeal k _ hi) _
    · simp [w,hi]
  have prod := Ideal.prod_mem_prod (s := Finset.univ) fun i _ => h i
  rw [Finset.prod_pow_eq_pow_sum] at prod
  rw [monomial_eq,d.prod_fintype _ (by simp)]
  apply Ideal.mul_mem_left
  simpa [w,I] using prod

theorem chart_monomial (c : k) (p : ℕ) (d : σ →₀ ℕ) (S : Finset σ) (j : σ) (hj : j ∈ S)
    (big : p ≤ ∑ i ∈ S, d i) :
    chartSubst k (S : Set σ) j (monomial d c) =
      X j^p*monomial (dividedExponent p d S j) c := by
  classical
  have var (i : σ) : chartSubst k (S : Set σ) j (X i) =
      X i*(if i ∈ S.erase j then X j else 1) := by
    by_cases hi : i ∈ S.erase j
    · rw [if_pos hi,chartSubst_X_of_mem k _ _ (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)]
    · rw [if_neg hi,mul_one,chartSubst_X_of_not]
      intro ⟨mem,ne⟩
      exact hi (Finset.mem_erase.mpr ⟨ne,mem⟩)
  have sub : chartSubst k (S : Set σ) j (monomial d c) =
      monomial d c * X j ^ (∑ i ∈ S.erase j, d i) := by
    rw [monomial_eq,d.prod_fintype _ (by simp)]
    simp only [map_mul,map_prod,map_pow,algHom_C,algebraMap_eq,var,mul_pow,
      Finset.prod_mul_distrib,ite_pow,one_pow,Finset.prod_ite_mem,Finset.univ_inter,
      Finset.prod_pow_eq_pow_sum,mul_assoc]
  have expEq : d + Finsupp.single j (∑ i ∈ S.erase j, d i) =
      Finsupp.single j p + dividedExponent p d S j := by
    ext i
    by_cases eq : i = j
    · subst i
      simp only [dividedExponent,Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.erase_same,zero_add]
      have := Finset.sum_erase_add S (fun i => d i) hj
      omega
    · simp [dividedExponent,Finsupp.erase_ne eq,Finsupp.single_eq_of_ne eq]
  rw [sub,X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul,monomial_mul,mul_one,one_mul,expEq]

def coefficients (p : ℕ) (d : σ →₀ ℕ) (c : k) (i : Fin p) : MvPolynomial σ k :=
  if (i : ℕ) = 0 then monomial d c else 0

theorem coefficient_order (p : ℕ) (d : σ →₀ ℕ) (S : Finset σ) (c : k)
    (big : p ≤ ∑ i ∈ S, d i) (i : Fin p) :
    coefficients p d c i ∈ coordinateIdeal k (S : Set σ) ^ (p-(i : ℕ)) := by
  by_cases hi : (i : ℕ) = 0
  · simp only [coefficients,hi,if_true,Nat.sub_zero]
    exact Ideal.pow_le_pow_right big (monomial_in_center c d S)
  · simp [coefficients,hi]

/-- Each base chart is the ambient hypersurface with the divided exponent.
The base chart coordinates give the explicit map from the original cover. -/
theorem chart_equiv (p : ℕ) (d : σ →₀ ℕ) (S : Finset σ) (j : σ) (hj : j ∈ S) (c : k)
    (big : p ≤ ∑ i ∈ S, d i) :
    let q := Ideal.Quotient.mk (Ideal.span {equation p (coefficients p d c)})
    let D := affineBlowUpAlgebra ((coordinateIdeal k (coverCenter (S : Set σ))).map q) (q (X (some j)))
    let r := Ideal.Quotient.mk (Ideal.span {equation p (coefficients p (dividedExponent p d S j) c)})
    ∃ e : D ≃+* _, ∀ z : MvPolynomial (Option σ) k, e (algebraMap _ D (q z)) =
      r (chartSubst k (coverCenter (S : Set σ)) (some j) z) := by
  obtain ⟨g,hg,e,he⟩ := coordinate_blowup (S : Set σ) j hj p (coefficients p d c)
    (coefficient_order p d S c big)
  have gg : g = coefficients p (dividedExponent p d S j) c := by
    funext i
    apply mul_left_cancel₀ (pow_ne_zero (p-(i : ℕ)) (X_ne_zero j (R := k)))
    rw [← hg]
    by_cases hi : (i : ℕ) = 0
    · simpa [coefficients,hi] using chart_monomial c p d S j hj big
    · simp [coefficients,hi]
  subst g
  let g := coefficients p (dividedExponent p d S j) c
  let E := (optionEquivLeft k σ).toRingEquiv
  have idl : Ideal.span {polynomial p g} = (Ideal.span {equation p g}).map E.toRingHom := by
    rw [Ideal.map_span,Set.image_singleton]
    exact congrArg (fun q => Ideal.span {q}) (equation_as_polynomial p g).symm
  let Q := Ideal.quotientEquiv _ _ E idl
  refine ⟨e.trans Q.symm,fun z => ?_⟩
  exact Q.symm_apply_eq.mpr (he z)

end Resolution.MonomialCover
