import research.Resolution.BoundaryCornerSequence

/-! Termination of the two-axis numerical transitions of Cossart–Piltant
6.17(b) on a quadrant, including arbitrary intervening curve centers on
either transverse axis. Coordinates are expressed in lattice units. -/
namespace Resolution.ArtinSchreier

namespace BoundaryChart

/-- At a point center after the available curve shifts, each axis is below
at least one of the two thresholds, the abscissa and the boundary threshold. -/
def BelowCurveThreshold (N K : ℤ) (a d : ℤ × ℤ) : Prop :=
  (a.1<N ∨ d.1<K) ∧ (a.2<N ∨ d.2<K)

/-- A corner point blowup with any subsequent shifts along the selected
exceptional coordinate. The inequalities retain only what is needed for
termination. N is one unit of projected abscissa and K corresponds to 1-D. -/
def ReducedPointStep (c : BoundaryChart) (N K : ℤ) (a d b e : ℤ × ℤ) : Prop :=
  match c with
  | .second => b.1 ≤ a.1+a.2-N ∧ b.2 ≤ a.2 ∧ e.1 ≤ d.1+d.2-K ∧ e.2 ≤ d.2
  | .third => b.1 ≤ a.1 ∧ b.2 ≤ a.1+a.2-N ∧ e.1 ≤ d.1 ∧ e.2 ≤ d.1+d.2-K

/-- An integer bound for the remaining number of point centers. Its three
cases correspond to two small abscissae, two small boundary offsets, or
opposite small coordinates on the two axes. -/
def cornerCurveRank (N K : ℤ) (a d : ℤ × ℤ) : ℤ :=
  if a.1<N ∧ a.2<N then a.1+a.2
  else if d.1<K ∧ d.2<K then 2*N+d.1+d.2
  else 2*N+2*K+(if a.1<N then d.1+a.2 else a.1+d.2)

private theorem rank_nonneg {N K : ℤ} {a d : ℤ × ℤ} (hn : 0 ≤ N) (hk : 0 ≤ K) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ cornerCurveRank N K a d := by
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hd₁,hd₂⟩ := hd
  change 0 ≤ a.1 at ha₁
  change 0 ≤ a.2 at ha₂
  change 0 ≤ d.1 at hd₁
  change 0 ≤ d.2 at hd₂
  unfold cornerCurveRank
  split_ifs <;> omega

/-- Every reduced point-to-point transition strictly lowers the same rank,
also when the exceptional coordinate switches. -/
theorem cornerCurveRank_drop (c : BoundaryChart) {N K : ℤ} {a d b e : ℤ × ℤ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (old : BelowCurveThreshold N K a d)
    (next : BelowCurveThreshold N K b e) (step : c.ReducedPointStep N K a d b e) :
    cornerCurveRank N K b e < cornerCurveRank N K a d := by
  obtain ⟨a₁,a₂⟩ := ha
  obtain ⟨d₁,d₂⟩ := hd
  change 0 ≤ a.1 at a₁
  change 0 ≤ a.2 at a₂
  change 0 ≤ d.1 at d₁
  change 0 ≤ d.2 at d₂
  obtain ⟨old₁,old₂⟩ := old
  obtain ⟨n₁,n₂⟩ := next
  unfold cornerCurveRank
  cases c <;> obtain ⟨s₁,s₂,s₃,s₄⟩ := step <;> split_ifs <;> omega

/-- An explicit finite bound on a sequence of point centers with arbitrary
intervening curve shifts, for either coordinate chart. -/
theorem reduced_corner_run_bound (N K : ℤ) (hn : 0 ≤ N) (hk : 0 ≤ K) (n : ℕ)
    (a d : ℕ → ℤ × ℤ) (nonneg : ∀ i ≤ n, 0 ≤ a i ∧ 0 ≤ d i)
    (stable : ∀ i ≤ n, BelowCurveThreshold N K (a i) (d i))
    (step : ∀ i<n, ∃ c : BoundaryChart, c.ReducedPointStep N K (a i) (d i) (a (i+1)) (d (i+1))) :
    (n:ℤ)+cornerCurveRank N K (a n) (d n) ≤ cornerCurveRank N K (a 0) (d 0) ∧
      (n:ℤ) ≤ cornerCurveRank N K (a 0) (d 0) := by
  have inv (i : ℕ) (hi : i ≤ n) : (i:ℤ)+cornerCurveRank N K (a i) (d i) ≤ cornerCurveRank N K (a 0) (d 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨c,s⟩ := step i hi
      obtain ⟨pos,off⟩ := nonneg i (by omega)
      have drop := cornerCurveRank_drop c pos off (stable i (by omega)) (stable (i+1) hi) s
      have prev := ih (by omega)
      push_cast
      omega
  have endRank := rank_nonneg hn hk (nonneg n le_rfl).1 (nonneg n le_rfl).2
  exact ⟨inv n le_rfl,by linarith [inv n le_rfl]⟩

end BoundaryChart
end Resolution.ArtinSchreier
