import research.Resolution.PointSequenceArcDiagram
import research.Resolution.OrdinarySignedPointChart

/-! The gamma-one or formal-arc alternative on the second affine chart
with arbitrary switches between the ordinary and signed projection. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries

/-- Either gamma is eventually one or a common formal arc runs through
all the points, with arbitrary switches between the two projections. -/
theorem switching_point_sequence_gamma_one_or_arc (p : ℕ) [Fact p.Prime] (s : ℕ → PointEquation p) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) (q i))
    (prep : ∀ i, IsPolyhedronPrepared p (s i).M (s i).F)
    (om : ∀ i, ((p-1:ℕ):ℕ∞) ≤ (s i).M.order) (of' : ∀ i, (p:ℕ∞) ≤ (s i).F.order)
    (D : ℝ) (d e : ℕ → ℝ) (kind : ∀ i, e i=0 ∨ e i=1/(p:ℝ))
    (rear : ∀ u, coeff u (s 0).M ≠ 0 → D ≤ exponentPoint (p-1) u 0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (initial : ∃ h : ℤ, (p:ℝ)*(d 0+e 0)=h)
    (trans : ∀ i, d (i+1)=D+d i+e i-1)
    (axis : ∀ i x, x ∈ polyhedron p (s i).M (s i).F → d i ≤ x 1)
    (total : ∀ i x, x ∈ polyhedron p (s i).M (s i).F → D+d i+e i ≤ x 0+x 1+x 2)
    (slice : ∀ i, ∃ x ∈ polyhedron p (s i).M (s i).F, x 0<D) :
    let P := fun i => projectedRegion (polyhedron p (s i).M (s i).F) D (d i) (e i)
    let β := fun i => sInf (faceOrdinates (P i) (sInf (Prod.fst '' P i)))
    let γ := fun i => pointChartGamma (e i) (β i)
    (∃ j, ∀ i ≥ j, γ i=1) ∨ ∃ j, HasPointArcDiagram s (s j).K := by
  intro P β γ
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have height (i) : ∃ h : ℤ, (p:ℝ)*e i=h := by
    rcases kind i with h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by simp [h,pp.ne']⟩
  have offset (i : ℕ) : ∃ h : ℤ, (p:ℝ)*(d i+e i)=h := by
    obtain ⟨N,dn⟩ := integral
    induction i with
    | zero => exact initial
    | succ i ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := height (i+1)
      refine ⟨N+a+b-p,?_⟩
      rw [trans i]; push_cast
      linear_combination dn+ha+hb
  have behind (i) : ∀ u, coeff u (s i).M ≠ 0 → D ≤ exponentPoint (p-1) u 0 := by
    induction i with
    | zero => exact rear
    | succ i ih =>
      intro u active
      obtain ⟨v,hv,first⟩ := successor_linear_exponent p _ _ _ _ _ (step i).mixed u active
      change D ≤ (u 0:ℝ)/(p-1:ℕ)
      rw [← first]; exact ih v hv
  have along (i) : γ (i+1) ≤ γ i ∧ (1<q i → 1<γ i → γ (i+1)<γ i) := by
    have result := mixed_point_chart_gamma p _ _ _ _ (q i) (step i).mixed (prep i) (prep (i+1)) (om i) (of' i)
      D (d i) (e i) (e (i+1)) (kind i) (kind (i+1)) (behind i) integral (offset i) (axis i) (total i) (slice i)
      (by simpa only [← trans i] using total (i+1))
    dsimp only [γ,β,P]; rw [trans i]
    exact result.2.2
  classical
  have range : ∃ m, m ∈ Set.range γ := ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec range
  have frozen (i) (ji : j ≤ i) : γ i=γ j :=
    le_antisymm (antitone_nat_of_succ_le (fun n => (along n).1) ji) (hj ▸ Nat.find_min' range ⟨i,rfl⟩)
  by_cases small : γ j=1
  · exact Or.inl ⟨j,fun i hi => (frozen i hi).trans small⟩
  right
  refine ⟨j,point_sequence_arc_diagram s q step j (point_equation_arc_of_degree_one s q step j (fun i ji => ?_))⟩
  have low : 1 ≤ γ j := by dsimp only [γ,pointChartGamma]; split <;> omega
  by_contra neq
  obtain ⟨_,_,P,irr,_,_,eq,_⟩ := (step i).mixed
  have pos := irr.natDegree_pos
  have strict := (along i).2 (by omega) (by rw [frozen i ji]; omega)
  rw [frozen (i+1) (by omega),frozen i ji] at strict
  exact lt_irrefl _ strict

end Resolution.ArtinSchreier
