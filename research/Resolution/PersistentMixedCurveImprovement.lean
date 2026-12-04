import research.Resolution.MixedGeometricCurveImprovement

/-! A persistent rational line sequence on a mixed p-cover gives a curve
whose blowup improves every point of the exceptional fiber in straightened
formal coordinates, when the linear coefficient has ordinary order at least p. -/
noncomputable section
namespace Resolution.ArtinSchreier
open AlgebraicGeometry MvPowerSeries Resolution.Inseparable Resolution.PointTransform IsLocalRing
universe u
variable {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "Series" => TernarySeries k

/-- Terms above degree p and p-th powers do not change a prepared
series of order p in the degrees that witness that order. -/
theorem prepared_order_p_perturbation {σ : Type*} (F b E : MvPowerSeries σ k)
    (ord : (prepared p F).order=p) (high : (p+1:ℕ) ≤ E.order) :
    (prepared p (F+b^p-E)).order=p := by
  have agree (d : σ →₀ ℕ) (lo : d.degree ≤ p) :
      coeff d (prepared p (F+b^p-E))=coeff d (prepared p F) := by
    by_cases mult : d ∈ Set.range (fun u : σ →₀ ℕ => p • u)
    · obtain ⟨u,rfl⟩ := mult
      simp only [coeff_prepared_multiple]
    · have lt : (d.degree:ℕ∞) < (↑(p+1:ℕ):ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le lo
      rw [coeff_prepared_off_multiples p _ d mult,coeff_prepared_off_multiples p F d mult,
        map_sub,map_add,coeff_pow_off_multiples p b d mult,coeff_of_lt_order (lt.trans_le high),
        add_zero,sub_zero]
  obtain ⟨⟨d,hd,deg⟩,low⟩ := order_eq_nat.mp ord
  exact order_eq_nat.mpr ⟨⟨d,by rwa [agree d deg.le],deg⟩,fun d lt => (agree d lt.le).trans (low d lt)⟩

/-- Either base-direction chart of the curve found from the infinite
rational line sequence has order strictly below p at every prime over
the origin after straightening the base and translating the ordinate. -/
theorem rational_mixed_improving_curve_of_linear_order (a : ℕ → k) (M F : ℕ → Series)
    (ord : (prepared p (F 0)).order=p) (linearOrder : p ≤ (M 0).order)
    (step : ∀ n, IsRationalLineSuccessor p (a n) (M n) (F n) (M (n+1)) (F (n+1))) :
    let T := other (1:Fin 3)
    let e := branchEquiv T 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) 0)
    ∃ b : Series, X 1 ∣ b ∧
      ∀ (i l : Fin 3), i ≠ l → ({l,i}:Set (Fin 3))={0,2} →
        let R := Polynomial Series
        let a' : R := Polynomial.C (X l)
        let D := affineBlowUpAlgebra (adaptedCurveCenter k i l) a'
        let h := algebraMap R D
        ∃ y : D, h (coverPolynomial p (e (M 0)) (e (F 0)+b^p-e (M 0)*b))=(h a')^p*y ∧
          ∀ (q : Ideal D) [q.IsPrime], (maximalIdeal Series).map (h.comp Polynomial.C) ≤ q →
            h Polynomial.X ∈ q →
            algebraMap D (Localization.AtPrime q) y ∉ maximalIdeal (Localization.AtPrime q)^p := by
  intro T e
  obtain ⟨b,curves⟩ := rational_mixed_curve_center p a M F step
  obtain ⟨xb,linear,constant⟩ := curves 0
  let J := Ideal.span {X (0:Fin 3),X 2} (α := Series)
  have hc : e (F 0)+(b 0)^p-e (M 0)*b 0 ∈ J^p := by
    simpa only [Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,Set.pair_comm (X (2:Fin 3)) (X 0)] using constant
  have hm : e (M 0)∈J^(p-1) := by
    simpa only [Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,Set.pair_comm (X (2:Fin 3)) (X 0)] using linear
  have high : p ≤ (e (M 0)).order := by
    dsimp only [e]
    rwa [branchEquiv_apply,branch_order T 1 (Finset.notMem_erase _ _)]
  have mp : e (M 0)∈maximalIdeal Series^p := by
    rwa [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order]
  have xm (j : Fin 3) : (X j:Series) ∈ maximalIdeal Series := by
    rw [maximalIdeal_eq_span_range_X]; exact Ideal.subset_span (Set.mem_range_self _)
  have lowb : b 0 ∈ maximalIdeal Series := (maximalIdeal Series).mem_of_dvd xb (xm 1)
  have prod := Ideal.mul_mem_mul mp lowb
  rw [← pow_succ,maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at prod
  have moved : (prepared p (e (F 0))).order=p := by
    dsimp only [e]
    rw [branchEquiv_apply]
    exact (branch_prepared_invariants p ∅ T 1 (Finset.notMem_erase _ _) (by simp) _ (F 0)).1.trans ord
  have order := prepared_order_p_perturbation p _ (b 0) _ moved prod
  refine ⟨b 0,xb,fun i l il pair => ?_⟩
  have axes : Ideal.span {X l,X i} (α := Series)=J := by
    simpa only [Set.image_insert_eq,Set.image_singleton] using
      congrArg (fun s : Set (Fin 3) => Ideal.span ((X : Fin 3 → Series) '' s)) pair
  exact mixed_curve_chart_all_primes_of_linear_order p _ _ i l il order high (axes ▸ hm) (axes ▸ hc)

/-- The fixed transverse parameter criterion implies the ordinary linear
order bound for a persistent rational line sequence. -/
theorem rational_mixed_improving_curve (a : ℕ → k) (M F : ℕ → Series)
    (ord : (prepared p (F 0)).order=p) (divides : X (0:Fin 3)^p ∣ M 0)
    (step : ∀ n, IsRationalLineSuccessor p (a n) (M n) (F n) (M (n+1)) (F (n+1))) :
    let T := other (1:Fin 3)
    let e := branchEquiv T 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) 0)
    ∃ b : Series, X 1 ∣ b ∧
      ∀ (i l : Fin 3), i ≠ l → ({l,i}:Set (Fin 3))={0,2} →
        let R := Polynomial Series
        let a' : R := Polynomial.C (X l)
        let D := affineBlowUpAlgebra (adaptedCurveCenter k i l) a'
        let h := algebraMap R D
        ∃ y : D, h (coverPolynomial p (e (M 0)) (e (F 0)+b^p-e (M 0)*b))=(h a')^p*y ∧
          ∀ (q : Ideal D) [q.IsPrime], (maximalIdeal Series).map (h.comp Polynomial.C) ≤ q →
            h Polynomial.X ∈ q →
            algebraMap D (Localization.AtPrime q) y ∉ maximalIdeal (Localization.AtPrime q)^p := by
  apply rational_mixed_improving_curve_of_linear_order p a M F ord _ step
  obtain ⟨w,hw⟩ := divides
  have x : (X 0:Series) ∈ maximalIdeal Series := by
    rw [maximalIdeal_eq_span_range_X]; exact Ideal.subset_span (Set.mem_range_self _)
  have high : M 0 ∈ maximalIdeal Series^p := hw ▸ (maximalIdeal Series^p).mul_mem_right w (Ideal.pow_mem_pow x p)
  rwa [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at high

end Resolution.ArtinSchreier
