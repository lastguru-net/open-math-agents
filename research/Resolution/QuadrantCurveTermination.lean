import research.Resolution.QuadrantCurveTransitions
import research.Resolution.ProjectedVerticalVertex

/-! Termination of the low-D, three-boundary quadrant regime for prescribed
point centers, with available coordinate curves used between them. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
open MvPowerSeries Resolution.Inseparable
variable {p : ℕ}

/-- The minimum of a quadrant projected from rational data has rational
coordinates. Both come from one actual coefficient of the local equation. -/
theorem quadrant_vertex_rational (s : BoundaryPoint p) (D : ℚ) (prep : s.Prepared D)
    {u : ℝ × ℝ} (shape : s.polygon D=Set.Ici u) : ∃ v : ℚ × ℚ, u=((v.1:ℝ),(v.2:ℝ)) := by
  let P := s.polygon D
  have minX : IsLeast (Prod.fst '' P) u.1 := by
    refine ⟨⟨u,by change u ∈ s.polygon D; rw [shape]; exact le_refl u,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (show v ∈ Set.Ici u by simpa only [P,shape] using hv).1
  have minY : IsLeast (faceOrdinates P u.1) u.2 := by
    refine ⟨?_,?_⟩
    · change (u.1,u.2) ∈ s.polygon D
      rw [shape]; exact le_refl u
    · intro b hb
      change (u.1,b) ∈ s.polygon D at hb
      rw [shape] at hb
      exact hb.2
  obtain ⟨x,_,_,raw,left,bottom⟩ := projected_vertical_vertex p s.equation.M s.equation.F D s.d s.e prep.axis prep.total prep.slice
  change _=sInf (Prod.fst '' P) at left
  change IsLeast (faceOrdinates P (sInf (Prod.fst '' P))) _ at bottom
  rw [minX.csInf_eq] at left bottom
  have both {n : ℕ} {a : Fin 3 →₀ ℕ} (id : x=exponentPoint n a) : ∃ v : ℚ × ℚ, u=((v.1:ℝ),(v.2:ℝ)) := by
    refine ⟨(((a 1:ℚ)/n-s.d)/(D-(a 0:ℚ)/n),((a 2:ℚ)/n-s.e)/(D-(a 0:ℚ)/n)),Prod.ext ?_ ?_⟩
    · simpa [id,exponentPoint] using left.symm
    · simpa [id,exponentPoint] using minY.unique bottom
  rcases raw with ⟨_,_,id⟩|⟨_,_,id⟩ <;> exact both id

private theorem stable_coordinates (s : BoundaryPoint p) (D : ℝ) (prep : s.Prepared D) (ss : s.three=true)
    {a : ℝ × ℝ} (shape : s.polygon D=Set.Ici a)
    (reduced : ∀ c : BoundaryChart, (∀ v ∈ s.polygon D, c.permitsShift v) →
      ¬ HasCurveCenterOrder p c.exceptionalIndex s.equation.M s.equation.F) (hp : 1<p) :
    (a.1<1 ∨ (s.d:ℝ)<1-D) ∧ (a.2<1 ∨ (s.e:ℝ)<1-D) := by
  have nonneg (v) (hv : v ∈ s.polygon D) : 0 ≤ v.1 ∧ 0 ≤ v.2 :=
    projectedRegion_nonnegative (fun x hx => ⟨prep.axis x hx,prep.transverse ss x hx⟩) hv
  constructor
  · by_contra! h
    have front (v) (hv : v ∈ s.polygon D) := h.1.trans (show v ∈ Set.Ici a by rwa [← shape]).1
    apply reduced .second (fun v hv => ⟨front v hv,(nonneg v hv).2⟩)
    apply (curve_center_order_iff p hp 1 (by decide) _ _).mpr
    intro x hx
    have b := curve_center_plane_bound prep.axis front x hx
    linarith [h.2]
  · by_contra! h
    have front (v) (hv : v ∈ s.polygon D) := h.1.trans (show v ∈ Set.Ici a by rwa [← shape]).2
    apply reduced .third (fun v hv => ⟨(nonneg v hv).1,front v hv⟩)
    apply (curve_center_order_iff p hp 2 (by decide) _ _).mpr
    intro x hx
    by_cases small : x 0<D
    · have hfrac : 1 ≤ (x 2-s.e)/(D-x 0) := front (_,_) ⟨x,hx,small,le_rfl,le_rfl⟩
      have bound := (le_div_iff₀ (sub_pos.mpr small)).mp hfrac
      linarith [h.2]
    · linarith [prep.transverse ss x hx,h.2]

/-- The selected point and curve divisions cannot give an infinite sequence
of three-component quadrants at any fixed rational projection height.
When D is at least one, both minima at a point center are strictly below
one, and the same lattice descent applies to the two minima alone. -/
theorem not_infinite_mixed_quadrant_curve_blocks [Fact p.Prime] (s : ℕ → BoundaryPoint p) (D : ℚ)
    (prep : ∀ i, (s i).Prepared D) (offsets : ∀ i, 0 ≤ (s i).boundaryOffsets)
    (initial : ∃ a : ℝ × ℝ, (s 0).polygon D=Set.Ici a)
    (reduced : ∀ i (c : BoundaryChart), (∀ v ∈ (s i).polygon D, c.permitsShift v) →
      ¬ HasCurveCenterOrder p c.exceptionalIndex (s i).equation.M (s i).equation.F)
    (blocks : ∀ i, ∃ (c : BoundaryChart) (n : ℕ × ℕ), MixedCornerBlock c n (s i) (s (i+1)) D) : False := by
  classical
  obtain ⟨u,base⟩ := initial
  obtain ⟨A,rat⟩ := quadrant_vertex_rational (s 0) D (prep 0) base
  choose c n block using blocks
  let a : ℕ → ℝ × ℝ := Nat.rec u (fun i v => (c i).afterChartCurves 1 (n i) v)
  have shape (i : ℕ) : (s i).polygon D=Set.Ici (a i) := by
    induction i with
    | zero => exact base
    | succ i ih => exact ((block i).quadrant (prep i) ih).1
  have three (i) : (s i).three=true := by obtain ⟨_,start,_⟩ := block i; exact start.1
  have nonneg (i) : 0 ≤ a i := by
    have mem : a i ∈ (s i).polygon D := (shape i).symm ▸ (show a i ∈ Set.Ici (a i) from le_refl (a i))
    exact projectedRegion_nonnegative (fun x hx => ⟨(prep i).axis x hx,(prep i).transverse (three i) x hx⟩) mem
  have stable (i) := stable_coordinates (s i) D (prep i) (three i) (shape i) (reduced i) (Fact.out : p.Prime).one_lt
  by_cases small : D<1
  · apply BoundaryChart.not_infinite_reduced_mixed_corner (1-D) (by linarith) a (fun i => (s i).boundaryOffsets) A
      ((s 0).d,(s 0).e) rat rfl (fun i => ⟨nonneg i,offsets i⟩)
    · intro i
      simpa [boundaryOffsets] using stable i
    · intro i
      exact ⟨c i,n i,rfl,by simpa using ((block i).quadrant (prep i) (shape i)).2⟩
  · have high : (1:ℝ) ≤ D := by exact_mod_cast le_of_not_gt small
    apply BoundaryChart.not_infinite_reduced_mixed_corner 1 zero_lt_one a a A A rat rat (fun i => ⟨nonneg i,nonneg i⟩)
    · intro i
      obtain ⟨sx,sy⟩ := stable i
      have ⟨dx,dy⟩ := offsets i
      change 0 ≤ ((s i).d:ℝ) at dx
      change 0 ≤ ((s i).e:ℝ) at dy
      exact ⟨Or.inl (sx.resolve_right (by linarith)),Or.inl (sy.resolve_right (by linarith))⟩
    · intro i
      exact ⟨c i,n i,rfl,by simp [a]⟩

/-- At D<1 the algorithm cannot give an infinite sequence of point centers
in the three-component quadrant regime. Each point may use either actual
corner chart followed by arbitrarily many permissible curve blowups along
that exceptional axis. An available order-p curve with projected minimum
at least one is used before the next point is selected. -/
theorem not_infinite_quadrant_curve_blocks [Fact p.Prime] (s : ℕ → BoundaryPoint p) (D : ℚ) (_small : D<1)
    (prep : ∀ i, (s i).Prepared D) (offsets : ∀ i, 0 ≤ (s i).boundaryOffsets)
    (initial : ∃ a : ℝ × ℝ, (s 0).polygon D=Set.Ici a)
    (reduced : ∀ i (c : BoundaryChart), (∀ v ∈ (s i).polygon D, c.permitsShift v) →
      ¬ HasCurveCenterOrder p c.exceptionalIndex (s i).equation.M (s i).equation.F)
    (blocks : ∀ i, ∃ (c : BoundaryChart) (n : ℕ), CornerCurveBlock c n (s i) (s (i+1)) D) : False := by
  apply not_infinite_mixed_quadrant_curve_blocks s D prep offsets initial reduced
  intro i
  obtain ⟨c,_,b⟩ := blocks i
  exact ⟨c,b.mixed⟩

end Resolution.ArtinSchreier.BoundaryPoint
