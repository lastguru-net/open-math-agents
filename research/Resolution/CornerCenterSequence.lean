import research.Resolution.CornerCurveTermination

/-! Termination for individual permissible curve and point charts at a
prepared three-component corner with fixed projection data. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
variable {p : ℕ} [Fact p.Prime]

/-- At a point selected for blowing up, no coordinate curve meets both
the projection condition and the coefficient-order condition. -/
def CurvesExhausted (s : BoundaryPoint p) (D : ℝ) : Prop :=
  ∀ c : BoundaryChart, (∀ v ∈ s.polygon D, c.permitsShift v) →
    ¬ HasCurveCenterOrder p c.exceptionalIndex s.equation.M s.equation.F

/-- An individual blowup that retains all three boundary components in
the chosen chart. A point center is available once the curves are exhausted. -/
def CornerCenterStep (s t : BoundaryPoint p) (D : ℝ) : Prop :=
  (s.CurvesExhausted D ∧ ∃ c, SelectedCorner c s t D) ∨ ∃ c, SelectedCurve c s t D

private theorem SelectedCurve.transport {s t : BoundaryPoint p} {D : ℝ} {c : BoundaryChart}
    (step : SelectedCurve c s t D) {u : ℝ × ℝ} (mem : u ∈ s.polygon D) :
    c.subtractOnAxis 1 u ∈ t.polygon D ∧ 0 ≤ c.subtractOnAxis 1 u := by
  constructor
  · rw [step.mem_polygon]
    have inverse : c.subtractOnAxis (-1) (c.subtractOnAxis 1 u)=u := by
      cases c <;> apply Prod.ext <;> simp [BoundaryChart.subtractOnAxis]
    rwa [inverse]
  · have ⟨_,_,_,bounds,_⟩ := step
    have old := bounds u mem
    cases c with
    | second => exact ⟨sub_nonneg.mpr old.1,old.2⟩
    | third => exact ⟨old.1,sub_nonneg.mpr old.2⟩

/-- Curve blowups alone cannot continue indefinitely, even when the
chosen curve changes at each step. Each blowup subtracts one from the
sum of the coordinates of any transported point in the initial polygon. -/
theorem not_infinite_corner_curves (s : ℕ → BoundaryPoint p) (D : ℝ) (start : ((s 0).polygon D).Nonempty)
    (steps : ∀ i, ∃ c, SelectedCurve c (s i) (s (i+1)) D) : False := by
  choose c step using steps
  obtain ⟨u,hu⟩ := start
  let v : ℕ → ℝ × ℝ := Nat.rec u (fun i a => (c i).subtractOnAxis 1 a)
  have mem (i : ℕ) : v i ∈ (s i).polygon D := by
    induction i with
    | zero => exact hu
    | succ i ih => exact ((step i).transport ih).1
  have total (i : ℕ) : (v i).1+(v i).2+(i:ℝ)=u.1+u.2 := by
    induction i with
    | zero => simp [v]
    | succ i ih =>
      change ((c i).subtractOnAxis 1 (v i)).1+((c i).subtractOnAxis 1 (v i)).2+((i+1:ℕ):ℝ)=_
      cases c i <;> simp [BoundaryChart.subtractOnAxis] <;> linarith
  obtain ⟨i,large⟩ := exists_nat_gt (u.1+u.2)
  have nonneg : 0 ≤ v (i+1) := ((step i).transport (mem i)).2
  have x : 0 ≤ (v (i+1)).1 := nonneg.1
  have y : 0 ≤ (v (i+1)).2 := nonneg.2
  have bound := total (i+1)
  push_cast at bound
  linarith

omit [Fact p.Prime] in
private theorem curveChain_of_interval (s : ℕ → BoundaryPoint p) (D : ℝ) (a n : ℕ)
    (edges : ∀ j<n, ∃ c, SelectedCurve c (s (a+j)) (s (a+j+1)) D) :
    ∃ m, CurveChain D m (s a) (s (a+n)) := by
  induction n generalizing a with
  | zero => exact ⟨_,.nil _⟩
  | succ n ih =>
    obtain ⟨c,head⟩ := edges 0 (Nat.zero_lt_succ n)
    obtain ⟨m,tail⟩ := ih (a+1) (fun j hj => by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using edges (j+1) (by omega))
    have endEq : a+1+n=a+(n+1) := by omega
    rw [endEq] at tail
    exact ⟨_,.cons head tail⟩

/-- Along a sequence with fixed rational projection height, prepared
equations and nonnegative boundary multiplicities, some blowup must
leave the three-component coordinate-corner regime. Both point charts
and both curve charts are allowed at every index. -/
theorem not_infinite_corner_center_sequence (s : ℕ → BoundaryPoint p) (D : ℚ)
    (prep : ∀ i, (s i).Prepared D) (offsets : ∀ i, 0 ≤ (s i).boundaryOffsets)
    (steps : ∀ i, CornerCenterStep (s i) (s (i+1)) D) : False := by
  classical
  let Point (i : ℕ) := (s i).CurvesExhausted D ∧ ∃ c, SelectedCorner c (s i) (s (i+1)) D
  have curve (i : ℕ) (skip : ¬ Point i) : ∃ c, SelectedCurve c (s i) (s (i+1)) D := (steps i).resolve_left skip
  have existsPoint (a : ℕ) : ∃ j, Point (a+j) := by
    by_contra! none
    apply not_infinite_corner_curves (fun i => s (a+i)) D
    · obtain ⟨x,hx,lt⟩ := (prep a).slice
      exact ⟨(_, _),x,hx,lt,le_rfl,le_rfl⟩
    · exact fun i => curve (a+i) (none i)
  let gap (a : ℕ) := Nat.find (existsPoint a)
  have atGap (a) : Point (a+gap a) := Nat.find_spec (existsPoint a)
  let t : ℕ → ℕ := Nat.rec (0+gap 0) (fun _ i => i+1+gap (i+1))
  have atPoint (i) : Point (t i) := by
    cases i with
    | zero => exact atGap 0
    | succ i => exact atGap (t i+1)
  apply not_infinite_mixed_corner_blocks (fun i => s (t i)) D (fun i => prep _) (fun i => offsets _)
    (fun i => (atPoint i).1)
  intro i
  obtain ⟨c,head⟩ := (atPoint i).2
  obtain ⟨m,tail⟩ := curveChain_of_interval s D (t i+1) (gap (t i+1))
    (fun j hj => curve _ (Nat.find_min (existsPoint _) hj))
  exact ⟨c,m,s (t i+1),head,tail⟩

end Resolution.ArtinSchreier.BoundaryPoint
