import research.Resolution.PointSequenceArcDiagram
import research.Resolution.GeneralPointOrdinate
import research.Resolution.ProjectedOrdinateLattice

/-! The gamma-one or formal-arc alternative on the persistent second
point chart, for both ordinary and signed projections. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries

/-- On a point sequence in one fixed ordinary or signed projection, the
integer invariant is eventually one, or a single formal arc passes through
every sufficiently late point. Pure and mixed covers are both allowed.
Only the initial linear term has an abscissa hypothesis. -/
theorem point_sequence_gamma_one_or_arc (p : ℕ) [Fact p.Prime] (s : ℕ → PointEquation p) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) (q i))
    (prep : ∀ i, IsPolyhedronPrepared p (s i).M (s i).F)
    (om : ∀ i, ((p-1:ℕ):ℕ∞) ≤ (s i).M.order) (of' : ∀ i, (p:ℕ∞) ≤ (s i).F.order)
    (D e : ℝ) (kind : e=0 ∨ e=1/(p:ℝ)) (d : ℕ → ℝ)
    (rear : ∀ u, coeff u (s 0).M ≠ 0 → D ≤ exponentPoint (p-1) u 0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (initial : ∃ h : ℤ, (p:ℝ)*(d 0+e)=h)
    (trans : ∀ i, d (i+1)=D+d i+e-1)
    (axis : ∀ i x, x ∈ polyhedron p (s i).M (s i).F → d i ≤ x 1)
    (total : ∀ i x, x ∈ polyhedron p (s i).M (s i).F → D+d i+e ≤ x 0+x 1+x 2)
    (slice : ∀ i, ∃ x ∈ polyhedron p (s i).M (s i).F, x 0<D) :
    let P := fun i => projectedRegion (polyhedron p (s i).M (s i).F) D (d i) e
    let β := fun i => sInf (faceOrdinates (P i) (sInf (Prod.fst '' P i)))
    let γ := fun i => if e=0 then max 1 ⌈β i⌉₊ else 1+⌊β i⌋₊
    (∃ j, ∀ i ≥ j, γ i=1) ∨ ∃ j, HasCoverArcTail s j := by
  intro P β γ
  have hp := (Fact.out : p.Prime).one_lt
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have height : ∃ h : ℤ, (p:ℝ)*e=h := by
    rcases kind with h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by simp [h,pp.ne']⟩
  have offset (i : ℕ) : ∃ h : ℤ, (p:ℝ)*(d i+e)=h := by
    obtain ⟨N,dn⟩ := integral
    obtain ⟨h,hs⟩ := height
    induction i with
    | zero => exact initial
    | succ i ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨N+a+h-p,?_⟩
      rw [trans i]; push_cast
      linear_combination dn+ha+hs
  have behind (i) : ∀ u, coeff u (s i).M ≠ 0 → D ≤ exponentPoint (p-1) u 0 := by
    induction i with
    | zero => exact rear
    | succ i ih =>
      intro u active
      obtain ⟨v,hv,first⟩ := successor_linear_exponent p _ _ _ _ _ (step i).mixed u active
      change D ≤ (u 0:ℝ)/(p-1:ℕ)
      rw [← first]; exact ih v hv
  have along (i) : β (i+1) ≤ β i ∧ (1<q i → 0 ≤ β i → 1<p*e+β i → β (i+1)<β i) := by
    have comp := general_point_chart_beta p _ _ (prep i) (om i) (of' i) D (d i) e (behind i) integral
      (offset i) (axis i) (total i) (slice i)
    have h := successor_beta_of_chart_comparison p _ _ _ _ _ (step i).mixed D (d i) e comp
      (fun t => polyhedron_subset_of_prepared p _ _ t (prep (i+1))) (by simpa only [← trans i] using total (i+1))
    dsimp only [β,P]; rw [trans i]
    exact h.2
  have mono := antitone_nat_of_succ_le (fun i => (along i).1)
  by_cases hit : ∃ j, β j ≤ max 0 (1-p*e)
  · obtain ⟨j,small⟩ := hit
    refine Or.inl ⟨j,fun i ji => ?_⟩
    have cap := (mono ji).trans small
    dsimp only [γ]
    rcases kind with zero|signed
    · rw [if_pos zero]
      have h : β i ≤ 1 := by simpa [zero] using cap
      exact max_eq_left (Nat.ceil_le.mpr (by simpa using h))
    · have nonzero : e ≠ 0 := signed ▸ one_div_ne_zero pp.ne'
      rw [if_neg nonzero,Nat.floor_of_nonpos (by simpa [signed,pp.ne'] using cap),add_zero]
  · have large (i : ℕ) : max 0 (1-p*e)<β i := lt_of_not_ge (fun h => hit ⟨i,h⟩)
    have nn (i) : 0 ≤ β i := (le_max_left _ _).trans (large i).le
    have positive (i) : 1<p*e+β i := by linarith only [(le_max_right 0 (1-p*e)).trans_lt (large i)]
    obtain ⟨N,dn⟩ := integral
    obtain ⟨j,frozen⟩ := projected_ordinate_sequence_stabilizes p N hp (fun i => (s i).K) (fun i => (s i).M)
      (fun i => (s i).F) (fun _ => D) d (fun _ => e) (fun _ => ⟨N,le_rfl,dn⟩) (fun _ => height)
      axis total slice nn (fun i => (along i).1)
    refine Or.inr ⟨j,point_equation_arc_of_degree_one s q step j (fun i ji => ?_)⟩
    have equal : β (i+1)=β i := (frozen (i+1) (by omega)).trans (frozen i ji).symm
    by_cases largeq : 1<q i
    · exact False.elim (((along i).2 largeq (nn i) (positive i)).ne equal)
    · obtain ⟨_,_,P,irr,_,_,eq,_⟩ := (step i).mixed
      have positive := irr.natDegree_pos
      omega

/-- The formal-curve alternative holds on the original hypersurface as well:
the same complete DVR maps through all the chosen closed points. -/
theorem point_sequence_gamma_one_or_curve (p : ℕ) [Fact p.Prime] (s : ℕ → PointEquation p) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) (q i))
    (prep : ∀ i, IsPolyhedronPrepared p (s i).M (s i).F)
    (om : ∀ i, ((p-1:ℕ):ℕ∞) ≤ (s i).M.order) (of' : ∀ i, (p:ℕ∞) ≤ (s i).F.order)
    (D e : ℝ) (kind : e=0 ∨ e=1/(p:ℝ)) (d : ℕ → ℝ)
    (rear : ∀ u, coeff u (s 0).M ≠ 0 → D ≤ exponentPoint (p-1) u 0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (initial : ∃ h : ℤ, (p:ℝ)*(d 0+e)=h)
    (trans : ∀ i, d (i+1)=D+d i+e-1)
    (axis : ∀ i x, x ∈ polyhedron p (s i).M (s i).F → d i ≤ x 1)
    (total : ∀ i x, x ∈ polyhedron p (s i).M (s i).F → D+d i+e ≤ x 0+x 1+x 2)
    (slice : ∀ i, ∃ x ∈ polyhedron p (s i).M (s i).F, x 0<D) :
    let P := fun i => projectedRegion (polyhedron p (s i).M (s i).F) D (d i) e
    let β := fun i => sInf (faceOrdinates (P i) (sInf (Prod.fst '' P i)))
    let γ := fun i => if e=0 then max 1 ⌈β i⌉₊ else 1+⌊β i⌋₊
    (∃ j, ∀ i ≥ j, γ i=1) ∨ ∃ j, HasPointArcDiagram s (s j).K := by
  rcases point_sequence_gamma_one_or_arc p s q step prep om of' D e kind d rear integral initial trans axis total slice with hit|⟨j,tail⟩
  · exact Or.inl hit
  · exact Or.inr ⟨j,point_sequence_arc_diagram s q step j tail⟩

end Resolution.ArtinSchreier
