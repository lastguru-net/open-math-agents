import research.Resolution.QuadrantCurveTermination

/-! Termination of a sequence staying at prepared three-component coordinate
corners at a fixed projection height. Curve divisions translate every supporting point
by the same vector, so the initial lattice gap still bounds the number of
point centers needed to reach a quadrant. -/
noncomputable section
namespace Resolution.ArtinSchreier

private theorem SupportsRegion.translated {ι : Type*} {pts : ι → ℝ × ℝ} {P Q : Set (ℝ × ℝ)}
    (support : SupportsRegion pts P) (δ : ℝ × ℝ) (law : ∀ v, v ∈ Q ↔ v-δ ∈ P) :
    SupportsRegion (fun i => pts i+δ) Q := by
  refine ⟨fun i => (law _).mpr (by simpa using support.mem i),?_⟩
  intro a b c ha hb low v hv
  have bound := support.lower a b (c-a*δ.1-b*δ.2) ha hb (fun i => by
    have old := low i
    change c ≤ a*((pts i).1+δ.1)+b*((pts i).2+δ.2) at old
    linarith only [old]) (v-δ) ((law v).mp hv)
  change c-a*δ.1-b*δ.2 ≤ a*(v.1-δ.1)+b*(v.2-δ.2) at bound
  linarith only [bound]

namespace BoundaryPoint
variable {p : ℕ} [Fact p.Prime] {ι : Type*}

private theorem SelectedCurve.lattice_support {c : BoundaryChart} {s t : BoundaryPoint p} {D : ℝ}
    (step : SelectedCurve c s t D) {o : ℝ × ℝ} {scale : ℝ} {h : ι → ℕ × ℕ}
    (support : SupportsRegion (latticePointAt o scale ∘ h) (s.polygon D)) :
    ∃ o', SupportsRegion (latticePointAt o' scale ∘ h) (t.polygon D) := by
  let δ := c.subtractOnAxis 1 0
  have inverse (v : ℝ × ℝ) : c.subtractOnAxis (-1) v=v-δ := by
    cases c <;> apply Prod.ext <;> simp [δ,BoundaryChart.subtractOnAxis]
  have shifted := support.translated δ (fun v => (step.mem_polygon v).trans (by rw [inverse]))
  have ident : (fun i => (latticePointAt o scale ∘ h) i+δ)=latticePointAt (o+δ) scale ∘ h := by
    funext j
    apply Prod.ext <;> simp [latticePointAt] <;> ring
  exact ⟨o+δ,ident ▸ shifted⟩

private theorem CurveChain.lattice_support {s t : BoundaryPoint p} {D : ℝ} {m : ℕ × ℕ}
    (run : CurveChain D m s t) {o : ℝ × ℝ} {scale : ℝ} {h : ι → ℕ × ℕ}
    (support : SupportsRegion (latticePointAt o scale ∘ h) (s.polygon D)) :
    ∃ o', SupportsRegion (latticePointAt o' scale ∘ h) (t.polygon D) := by
  induction run generalizing o with
  | nil => exact ⟨o,support⟩
  | cons step _ ih => obtain ⟨o',next⟩ := step.lattice_support support; exact ih next

private theorem MixedCornerBlock.lattice_support {c : BoundaryChart} {s t : BoundaryPoint p} {D : ℝ} {m : ℕ × ℕ}
    (block : MixedCornerBlock c m s t D) (prep : s.Prepared D) {o : ℝ × ℝ} {scale : ℝ} {h : ι → ℕ × ℕ}
    (support : SupportsRegion (latticePointAt o scale ∘ h) (s.polygon D)) :
    ∃ o', SupportsRegion (latticePointAt o' scale ∘ (c.shear ∘ h)) (t.polygon D) := by
  obtain ⟨mid,point,run⟩ := block
  apply run.lattice_support (o := c.pointMap o)
  rw [point.region prep]
  have ident : c.pointMap ∘ (latticePointAt o scale ∘ h)=latticePointAt (c.pointMap o) scale ∘ (c.shear ∘ h) := by
    funext j
    exact c.pointMap_lattice o scale (h j)
  exact ident ▸ support.corner c

/-- Under any sequence of the two corner charts, interleaved with
permissible curve divisions on either axis, the polygon reaches
a quadrant. The number of point centers is bounded by the endpoint gap
of a lattice support of the initial equation. -/
theorem mixed_corner_blocks_reach_quadrant (s : ℕ → BoundaryPoint p) (D : ℚ)
    (prep : ∀ i, (s i).Prepared D)
    (blocks : ∀ i, ∃ (c : BoundaryChart) (n : ℕ × ℕ), MixedCornerBlock c n (s i) (s (i+1)) D) :
    ∃ j u, (s j).polygon D=Set.Ici u := by
  classical
  choose c n block using blocks
  obtain ⟨_,point,_⟩ := block 0
  obtain ⟨L,ne,N,npos,h,initial⟩ := projected_lattice_support p (s 0).equation.M (s 0).equation.F D (s 0).d (s 0).e
    (fun x hx => ⟨(prep 0).axis x hx,(prep 0).transverse point.1 x hx⟩) (prep 0).slice
  let : Nonempty L := ne.to_subtype
  let trace := boundaryCornerTrace h c
  let scale := 1/(N:ℝ)
  have propagate (i : ℕ) : ∃ o, SupportsRegion (latticePointAt o scale ∘ trace i) ((s i).polygon D) := by
    induction i with
    | zero => exact ⟨0,initial⟩
    | succ i ih =>
      obtain ⟨_,hold⟩ := ih
      exact (block i).lattice_support (prep i) hold
  let m := boundaryCornerGap h
  obtain ⟨j,least⟩ := boundary_corner_termination h c m le_rfl
  obtain ⟨o,support⟩ := propagate m
  have pos : 0 ≤ scale := by dsimp [scale]; positivity
  let pts := latticePointAt o scale ∘ trace m
  have realMin (i : L) : pts j ≤ pts i := by
    refine ⟨add_le_add_right (mul_le_mul_of_nonneg_left ?_ pos) _,add_le_add_right (mul_le_mul_of_nonneg_left ?_ pos) _⟩
    · exact_mod_cast (least i).1
    · exact_mod_cast (least i).2
  obtain ⟨above,_⟩ := support.width_zero_of_common_minimum j realMin
  refine ⟨m,pts j,Set.ext (fun v => ⟨above v,?_⟩)⟩
  intro hv
  obtain ⟨x,hx,small,left,right⟩ := support.mem j
  exact ⟨x,hx,small,left.trans hv.1,right.trans hv.2⟩

/-- A sequence of prepared point centers cannot stay forever at
three-component coordinate corners when the available coordinate curves
are selected before each new point. No initial polygon shape is required. -/
theorem not_infinite_mixed_corner_blocks (s : ℕ → BoundaryPoint p) (D : ℚ)
    (prep : ∀ i, (s i).Prepared D) (offsets : ∀ i, 0 ≤ (s i).boundaryOffsets)
    (reduced : ∀ i (c : BoundaryChart), (∀ v ∈ (s i).polygon D, c.permitsShift v) →
      ¬ HasCurveCenterOrder p c.exceptionalIndex (s i).equation.M (s i).equation.F)
    (blocks : ∀ i, ∃ (c : BoundaryChart) (n : ℕ × ℕ), MixedCornerBlock c n (s i) (s (i+1)) D) : False := by
  obtain ⟨j,u,shape⟩ := mixed_corner_blocks_reach_quadrant s D prep blocks
  exact not_infinite_mixed_quadrant_curve_blocks (fun i => s (j+i)) D (fun i => prep _) (fun i => offsets _)
    ⟨u,shape⟩ (fun i => reduced _) (fun i => blocks _)

/-- The single-axis block case also reaches a quadrant. -/
theorem corner_curve_blocks_reach_quadrant (s : ℕ → BoundaryPoint p) (D : ℚ)
    (prep : ∀ i, (s i).Prepared D)
    (blocks : ∀ i, ∃ (c : BoundaryChart) (n : ℕ), CornerCurveBlock c n (s i) (s (i+1)) D) :
    ∃ j u, (s j).polygon D=Set.Ici u := by
  apply mixed_corner_blocks_reach_quadrant s D prep
  intro i
  obtain ⟨c,_,b⟩ := blocks i
  exact ⟨c,b.mixed⟩

/-- A low-D sequence of prepared point centers cannot stay forever at
three-component coordinate corners when the available coordinate curves
are selected before each new point. No initial polygon shape is required. -/
theorem not_infinite_corner_curve_blocks (s : ℕ → BoundaryPoint p) (D : ℚ) (small : D<1)
    (prep : ∀ i, (s i).Prepared D) (offsets : ∀ i, 0 ≤ (s i).boundaryOffsets)
    (reduced : ∀ i (c : BoundaryChart), (∀ v ∈ (s i).polygon D, c.permitsShift v) →
      ¬ HasCurveCenterOrder p c.exceptionalIndex (s i).equation.M (s i).equation.F)
    (blocks : ∀ i, ∃ (c : BoundaryChart) (n : ℕ), CornerCurveBlock c n (s i) (s (i+1)) D) : False := by
  obtain ⟨j,u,shape⟩ := corner_curve_blocks_reach_quadrant s D prep blocks
  exact not_infinite_quadrant_curve_blocks (fun i => s (j+i)) D small (fun i => prep _) (fun i => offsets _)
    ⟨u,shape⟩ (fun i => reduced _) (fun i => blocks _)

end BoundaryPoint
end Resolution.ArtinSchreier
