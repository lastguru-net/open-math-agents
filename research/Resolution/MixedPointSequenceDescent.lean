import research.Resolution.MixedExceptionalSuccessor
import research.Resolution.ProjectedOrdinateLattice

/-! Termination of repeated residue extensions on a persistent prepared
mixed point sequence whose ramification monomial lies beyond D. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries

/-- An infinite sequence of actual mixed point transforms with the
stated projection bounds reaches the small-ordinate range, or has
eventually constant ordinate and residue degree one at every later
point. Only the initial offsets have integrality hypotheses. -/
theorem mixed_point_sequence_descent (p : ℕ) [Fact p.Prime] (K : ℕ → Type*) [∀ i, Field (K i)]
    [∀ i, CharP (K i) p] [∀ i, PerfectField (K i)] (M F : (i : ℕ) → MvPowerSeries (Fin 3) (K i))
    (q : ℕ → ℕ) (step : ∀ i, IsMixedPointSuccessor p (M i) (F i) (M (i+1)) (F (i+1)) (q i))
    (b : ℕ → Fin 3 →₀ ℕ) (bound : ∀ i a, coeff a (M i) ≠ 0 → (p-1) • b i ≤ a)
    (vertex : ∀ i, coeff ((p-1) • b i) (M i) ≠ 0) (prep : ∀ i, IsPrepared p (b i) (F i))
    (om : ∀ i, ((p-1:ℕ):ℕ∞) ≤ (M i).order) (ord : ∀ i, (p:ℕ∞) ≤ (F i).order)
    (D e : ℝ) (d : ℕ → ℝ) (integral : ∃ N : ℕ, (p:ℝ)*D=N) (height : ∃ h : ℤ, (p:ℝ)*e=h)
    (rear : ∀ i, D ≤ b i 0) (initial : ∃ h : ℤ, (p:ℝ)*(d 0+e)=h)
    (trans : ∀ i, d (i+1)=D+d i+e-1)
    (axis : ∀ i x, x ∈ polyhedron p (M i) (F i) → d i ≤ x 1)
    (total : ∀ i x, x ∈ polyhedron p (M i) (F i) → D+d i+e ≤ x 0+x 1+x 2)
    (slice : ∀ i, ∃ x ∈ polyhedron p (M i) (F i), x 0<D) :
    let P := fun i => projectedRegion (polyhedron p (M i) (F i)) D (d i) e
    let β := fun i => sInf (faceOrdinates (P i) (sInf (Prod.fst '' P i)))
    (∃ i, β i ≤ max 0 (1-p*e)) ∨ ∃ j, ∀ i ≥ j, β i=β j ∧ q i=1 := by
  intro P β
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
  by_cases small : ∃ i, β i ≤ max 0 (1-p*e)
  · exact Or.inl small
  right
  have large (i : ℕ) : max 0 (1-p*e)<β i := lt_of_not_ge (fun h => small ⟨i,h⟩)
  have nn (i) : 0 ≤ β i := (le_max_left _ _).trans (large i).le
  have positive (i) : 1<p*e+β i := by linarith only [(le_max_right 0 (1-p*e)).trans_lt (large i)]
  have along (i) : β (i+1) ≤ β i ∧ (1<q i → β (i+1)<β i) := by
    have next (x) (hx : x ∈ polyhedron p (M (i+1)) (F (i+1))) := total (i+1) x hx
    have transition := mixed_successor_beta p (M i) (F i) (M (i+1)) (F (i+1)) (q i) (step i)
      (b i) (b (i+1)) (bound i) (prep i) (bound (i+1)) (vertex (i+1)) (prep (i+1)) (om i) (ord i)
      D (d i) e (rear i) integral (offset i) (axis i) (total i) (slice i) (by simpa only [← trans i] using next)
    dsimp only [β,P]
    rw [trans i]
    exact ⟨transition.2.1,fun ext => transition.2.2 ext (nn i) (positive i)⟩
  obtain ⟨N,hn⟩ := integral
  obtain ⟨j,frozen⟩ := projected_ordinate_sequence_stabilizes p N (Fact.out : p.Prime).one_lt K M F
    (fun _ => D) d (fun _ => e) (fun _ => ⟨N,le_rfl,hn⟩) (fun _ => height) axis total slice nn (fun i => (along i).1)
  refine ⟨j,fun i ji => ⟨frozen i ji,?_⟩⟩
  have later : β (i+1)=β i := (frozen (i+1) (by omega)).trans (frozen i ji).symm
  have irrdeg : 0<q i := by
    obtain ⟨_,_,P,irr,_,_,eq,_⟩ := step i
    exact eq ▸ irr.natDegree_pos
  by_contra! diff
  have drop := (along i).2 (by omega)
  linarith only [drop,later]

end Resolution.ArtinSchreier
