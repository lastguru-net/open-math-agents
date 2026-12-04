import research.Resolution.GeneralPointOrdinate

/-! Bound the integer invariant even when the projection convention
changes at a point of the second affine chart. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries
variable {k k' : Type*} [Field k] [Field k']

/-- The two rounding conventions for the projected ordinate. -/
def pointChartGamma (e β : ℝ) : ℕ := if e=0 then max 1 ⌈β⌉₊ else 1+⌊β⌋₊

/-- Strict decrease of the real ordinate compares the two integer rounding conventions. -/
theorem signed_gamma_le_ordinary_of_lt {β β' : ℝ} (drop : β' < β) :
    1+⌊β'⌋₊ ≤ max 1 ⌈β⌉₊ := by
  by_cases pos' : 0 ≤ β'
  · have bound : (⌊β'⌋₊:ℝ) < (⌈β⌉₊:ℝ) := (Nat.floor_le pos').trans_lt (drop.trans_le (Nat.le_ceil _))
    have less : ⌊β'⌋₊ < ⌈β⌉₊ := by exact_mod_cast bound
    omega
  · rw [Nat.floor_of_nonpos (le_of_not_ge pos'),add_zero]; exact le_max_left _ _

theorem ChartRowBound.ordinaryToSigned {p q : ℕ} (hp : 0<p) {β β' : ℝ}
    (h : ChartRowBound p 0 (1/(p:ℝ)) q β β') :
    β'<β ∧ 1+⌊β'⌋₊ ≤ max 1 ⌈β⌉₊ := by
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  obtain ⟨l,n,lp,cap,weak,_⟩ := h
  have pos : (0:ℝ)<l := by exact_mod_cast lp
  simp only [mul_zero,zero_add] at weak
  rw [mul_one_div_cancel pp.ne'] at cap
  have drop : β' < β := cap.trans_lt ((div_lt_iff₀ pos).mpr (by rw [mul_comm]; linarith only [weak]))
  exact ⟨drop,signed_gamma_le_ordinary_of_lt drop⟩

/-- Integrality of the numerator and denominator prevents the rounded
invariant from increasing when the height returns to zero. At an integral
positive old ordinate any nontrivial residue extension gives strict descent. -/
theorem ChartRowBound.signedToOrdinary {p q : ℕ} (hp : 0<p) {β β' : ℝ}
    (h : ChartRowBound p (1/(p:ℝ)) 0 q β β') :
    max 1 ⌈β'⌉₊ ≤ 1+⌊β⌋₊ ∧ (1<q → ∀ j : ℕ, 0<j → β=j → max 1 ⌈β'⌉₊ ≤ j) := by
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  obtain ⟨l,n,lp,cap,weak,_,strict⟩ := h
  have pos : (0:ℝ)<l := by exact_mod_cast lp
  simp only [mul_zero,sub_zero] at cap
  rw [mul_one_div_cancel pp.ne'] at weak strict
  have round (m : ℕ) (pm : 0 < m) (le : n ≤ l*m) : max 1 ⌈β'⌉₊ ≤ m := by
    refine max_le (by omega) (Nat.ceil_le.mpr (cap.trans ((div_le_iff₀ pos).mpr ?_)))
    rw [mul_comm]; exact_mod_cast le
  constructor
  · apply round (1+⌊β⌋₊) (by omega)
    have lt := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one β) pos
    have le : (n:ℝ) < (l*(1+⌊β⌋₊)+1:ℕ) := by push_cast; linarith only [weak,lt]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast le)
  · intro ext j jp eq
    apply round j jp
    have positive : (0:ℝ)<β := eq ▸ (by exact_mod_cast jp)
    have lt := strict ext positive.le (by linarith)
    rw [eq] at lt
    have le : (n:ℝ)<(l*j+1:ℕ) := by push_cast; linarith only [lt]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast le)

/-- A nontrivial residue extension forces strict integer descent above one,
including when the type of the projection changes. -/
theorem ChartRowBound.gamma_drop {p q : ℕ} (hp : 0<p) {e e' β β' : ℝ} (h : ChartRowBound p e e' q β β')
    (kind : e=0 ∨ e=1/(p:ℝ)) (kind' : e'=0 ∨ e'=1/(p:ℝ))
    (ext : 1<q) (large : 1<pointChartGamma e β) : pointChartGamma e' β' < pointChartGamma e β := by
  obtain ⟨l,n,lp,cap,_,decay,_⟩ := h
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  have pos : (0:ℝ)<l := by exact_mod_cast lp
  have nz := (one_div_pos.mpr pp).ne'
  let g := pointChartGamma e β
  have high : 1<g := large
  let r := q*(n-1)+1
  have size (npos : 0<n) : r ≤ l*g := by
    specialize decay npos
    rcases kind with h|h
    · have bg : β ≤ (g:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈β⌉₊ ≤ g by simp [g,pointChartGamma,h]))
      rw [h,mul_zero,zero_add] at decay
      exact_mod_cast decay.trans (mul_le_mul_of_nonneg_left bg pos.le)
    · have bg : β < (g:ℝ) := by simpa [g,pointChartGamma,h,hp.ne',add_comm] using Nat.lt_floor_add_one β
      rw [h,mul_one_div_cancel pp.ne'] at decay
      have bound : (r:ℝ)<(l*g+1:ℕ) := by
        push_cast
        linarith only [show (r:ℝ)≤1+l*β from decay,mul_lt_mul_of_pos_left bg pos]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast bound)
  let m := g-1
  have gm : g=m+1 := by dsimp [m]; omega
  have enough : n ≤ l*m := by
    by_contra! greater
    specialize size (by omega)
    have low : 2*(l*m) < r := Nat.lt_succ_of_le (Nat.mul_le_mul (by omega) (by omega))
    rw [gm,Nat.mul_add,Nat.mul_one] at size
    have strict : l ≤ l*m := by
      have := Nat.mul_le_mul_left l (show 1 ≤ m by omega)
      simpa using this
    omega
  have ineq : (n:ℝ) ≤ (m:ℝ)*l := by rw [mul_comm]; exact_mod_cast enough
  suffices pointChartGamma e' β' ≤ m by omega
  rcases kind' with h|h
  · rw [h,mul_zero,sub_zero] at cap
    rw [h]; simp only [pointChartGamma,ite_true]
    exact max_le (by omega) (Nat.ceil_le.mpr (cap.trans ((div_le_iff₀ pos).mpr ineq)))
  · rw [h,mul_one_div_cancel pp.ne'] at cap
    have strict : β' < m := cap.trans_lt ((div_lt_iff₀ pos).mpr (by linarith only [ineq]))
    have fl : ⌊β'⌋₊ < m := by
      by_cases nn : 0 ≤ β'
      · exact (Nat.floor_lt nn).mpr strict
      · rw [Nat.floor_of_nonpos (le_of_not_ge nn)]; omega
    simp only [pointChartGamma,h,if_neg nz]
    omega

/-- One actual prepared chart cannot increase gamma for any of the four
ordinary/signed source and target pairs. The abscissa remains B−1. -/
theorem mixed_point_chart_gamma (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p]
    (M F : MvPowerSeries (Fin 3) k) (M' F' : MvPowerSeries (Fin 3) k') (q : ℕ)
    (step : IsMixedPointSuccessor p M F M' F' q) (prep : IsPolyhedronPrepared p M F)
    (prep' : IsPolyhedronPrepared p M' F') (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (D d e e' : ℝ) (kind : e=0 ∨ e=1/(p:ℝ)) (kind' : e'=0 ∨ e'=1/(p:ℝ))
    (rear : ∀ u, coeff u M ≠ 0 → D ≤ exponentPoint (p-1) u 0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (offset : ∃ n : ℤ, (p:ℝ)*(d+e)=n)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1) (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D)
    (next : ∀ x ∈ polyhedron p M' F', D+(D+d+e-1)+e' ≤ x 0+x 1+x 2) :
    let P := projectedRegion (polyhedron p M F) D d e
    let Q := projectedRegion (polyhedron p M' F') D (D+d+e-1) e'
    let β := sInf (faceOrdinates P (sInf (Prod.fst '' P)))
    let β' := sInf (faceOrdinates Q (sInf (Prod.fst '' Q)))
    IsLeast (Prod.fst '' Q) (sInf ((fun u : ℝ × ℝ => u.1+u.2) '' P)-1) ∧
      ChartRowBound p e e' q β β' ∧ pointChartGamma e' β' ≤ pointChartGamma e β ∧
      (1<q → 1<pointChartGamma e β → pointChartGamma e' β'<pointChartGamma e β) := by
  intro P Q β β'
  have comp := general_point_chart_rows p M F prep om of' D d e rear integral offset axis total slice e'
  obtain ⟨left,row⟩ := successor_of_chart_comparison p M F M' F' q step D d e e' _ comp
    (fun t => polyhedron_subset_of_prepared p M' F' t prep') next
  change ChartRowBound p e e' q β β' at row
  have hp := (Fact.out : p.Prime).pos
  refine ⟨left,row,?_,row.gamma_drop hp kind kind'⟩
  have pos : (0:ℝ)<p := by exact_mod_cast hp
  have nonzero := (one_div_pos.mpr pos).ne'
  generalize β=old at row ⊢
  generalize β'=new at row ⊢
  rcases kind with h|h <;> rcases kind' with j|j <;> rw [h,j] at row ⊢
  · simpa only [pointChartGamma,ite_true] using max_le_max_left 1 (Nat.ceil_le_ceil row.sameProjection.1)
  · simpa only [pointChartGamma,if_neg nonzero,ite_true] using (row.ordinaryToSigned hp).2
  · simpa only [pointChartGamma,if_neg nonzero,ite_true] using (row.signedToOrdinary hp).1
  · simpa only [pointChartGamma,if_neg nonzero,ite_true] using Nat.add_le_add_left (Nat.floor_le_floor row.sameProjection.1) 1

end Resolution.ArtinSchreier
