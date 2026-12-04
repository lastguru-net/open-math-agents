import research.Resolution.MohFormalChart

/-! Finite coefficient tests for the order remaining after removing
the boundary monomial from a nonzero multivariate power series. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries
variable {σ k : Type*} [Field k]

def stripBoundary (E : Finset σ) (f : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun d => coeff (boundaryExponent E f + d) f

theorem boundaryExponent_apply [DecidableEq σ] (E : Finset σ) (f : MvPowerSeries σ k) (i : σ) :
    boundaryExponent E f i =
      if i ∈ E then sInf ((fun d : σ →₀ ℕ => d i) '' f.support) else 0 := by
  rw [boundaryExponent,Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply,Finset.sum_ite_eq']

theorem boundaryExponent_le_of_mem_support (E : Finset σ) (f : MvPowerSeries σ k)
    {d : σ →₀ ℕ} (hd : d ∈ f.support) : boundaryExponent E f ≤ d := by
  classical
  intro i
  rw [boundaryExponent_apply]
  split_ifs
  · exact Nat.sInf_le ⟨d,hd,rfl⟩
  · exact Nat.zero_le _

theorem boundary_factorization (E : Finset σ) (f : MvPowerSeries σ k) :
    monomial (boundaryExponent E f) 1 * stripBoundary E f = f := by
  classical
  ext d
  rw [coeff_monomial_mul]
  split_ifs with le
  · change 1 * coeff (boundaryExponent E f + (d - boundaryExponent E f)) f = _
    rw [one_mul,add_tsub_cancel_of_le le]
  · exact (not_ne_iff.mp fun h => le (boundaryExponent_le_of_mem_support E f h)).symm

theorem order_eq_boundary_add (E : Finset σ) (f : MvPowerSeries σ k) :
    f.order = (boundaryExponent E f).degree + (stripBoundary E f).order := by
  calc
    f.order = (monomial (boundaryExponent E f) 1 * stripBoundary E f).order :=
      congrArg MvPowerSeries.order (boundary_factorization E f).symm
    _ = _ := by rw [order_mul,order_monomial_of_ne_zero one_ne_zero]

theorem strip_order_mono (E : Finset σ) {f g : MvPowerSeries σ k}
    (eq : f.order = g.order) (b : boundaryExponent E g ≤ boundaryExponent E f) :
    (stripBoundary E f).order ≤ (stripBoundary E g).order := by
  have db := Finsupp.degree_mono b
  apply (ENat.add_le_add_iff_left (k := ((boundaryExponent E g).degree : ℕ∞)) (by simp)).mp
  calc
    ((boundaryExponent E g).degree : ℕ∞) + (stripBoundary E f).order
        ≤ (boundaryExponent E f).degree + (stripBoundary E f).order :=
      add_le_add_left (by exact_mod_cast db) _
    _ = f.order := (order_eq_boundary_add E f).symm
    _ = _ := eq.trans (order_eq_boundary_add E g)

/-- A series with fewer terms has a larger common boundary factor
provided it still has a nonzero coefficient. -/
theorem boundaryExponent_antitone_support (E : Finset σ) {f g : MvPowerSeries σ k}
    (non : f.support.Nonempty) (sub : f.support ⊆ g.support) :
    boundaryExponent E g ≤ boundaryExponent E f := by
  classical
  intro i
  rw [boundaryExponent_apply,boundaryExponent_apply]
  split_ifs
  · obtain ⟨d,hd,eq⟩ := Nat.sInf_mem (non.image (fun v : σ →₀ ℕ => v i))
    rw [← eq]
    exact Nat.sInf_le ⟨d,sub hd,rfl⟩
  · exact le_rfl

/-- The order and an upper bound on all boundary exponents are certified
by one finite jet of the original nonzero series. -/
theorem exists_order_boundary_jet [Fintype σ] (E : Finset σ) (f : MvPowerSeries σ k) (nz : f ≠ 0) :
    ∃ N : ℕ, ∀ g : MvPowerSeries σ k,
      (∀ d : σ →₀ ℕ, d.degree < N → coeff d g = coeff d f) →
      g.order = f.order ∧ boundaryExponent E g ≤ boundaryExponent E f := by
  classical
  obtain ⟨v,hv,ord⟩ := exists_coeff_ne_zero_and_order (ne_zero_iff_order_finite.mp nz)
  have non : f.support.Nonempty := ⟨v,hv⟩
  choose w hw he using fun i : σ => Nat.sInf_mem (non.image (fun d : σ →₀ ℕ => d i))
  let B := Finset.univ.sup fun i => (w i).degree
  refine ⟨v.degree + B + 1,fun g same => ⟨?_,?_⟩⟩
  · rw [← ord]
    apply le_antisymm (order_le (show coeff v g ≠ 0 by rw [same v (by omega)]; exact hv))
    apply nat_le_order
    intro d hd
    rw [same d (by omega)]
    exact coeff_of_lt_order (ord ▸ (by exact_mod_cast hd))
  · intro i
    rw [boundaryExponent_apply,boundaryExponent_apply]
    split_ifs
    · have wi : (w i).degree ≤ B := Finset.le_sup (f := fun i => (w i).degree) (Finset.mem_univ i)
      rw [← he i]
      apply Nat.sInf_le
      refine ⟨w i,?_,rfl⟩
      change coeff (w i) g ≠ 0
      rw [same _ (by omega)]
      exact hw i
    · exact le_rfl

end Resolution.Inseparable
