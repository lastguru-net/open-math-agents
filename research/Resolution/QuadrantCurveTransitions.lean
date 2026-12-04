import research.Resolution.BoundaryPointSequence
import research.Resolution.CurveCenterCriterion
import research.Resolution.CornerCurveLattice

/-! Actual point and curve divisions at a three-component boundary point.
The selected corner chart and every intervening curve chart determine both
the new quadrant and its two boundary offsets. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable

namespace BoundaryChart

def subtractOnAxis (c : BoundaryChart) (h : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  match c with
  | .second => (u.1-h,u.2)
  | .third => (u.1,u.2-h)

def permitsShift (c : BoundaryChart) (v : ℝ × ℝ) : Prop :=
  match c with
  | .second => 1 ≤ v.1 ∧ 0 ≤ v.2
  | .third => 0 ≤ v.1 ∧ 1 ≤ v.2

private theorem region_quadrant (c : BoundaryChart) (a : ℝ × ℝ) :
    c.region (Set.Ici a)=Set.Ici (c.pointMap a) := by
  ext b
  constructor
  · rintro ⟨v,hv,le⟩
    change a ≤ v at hv
    apply le_trans _ le
    cases c
    · exact ⟨sub_le_sub_right (add_le_add hv.1 hv.2) 1,hv.2⟩
    · exact ⟨hv.1,sub_le_sub_right (add_le_add hv.1 hv.2) 1⟩
  · intro h
    exact ⟨a,(show a ≤ a from le_refl a),h⟩

end BoundaryChart

namespace BoundaryPoint
variable {p : ℕ}

def boundaryOffsets (s : BoundaryPoint p) : ℝ × ℝ := ((s.d:ℝ),(s.e:ℝ))

/-- The selected coordinate division, including the two equations before and
after division. At a coordinate corner the residue field is unchanged. -/
def ChartDivision (s t : BoundaryPoint p) (T : Finset (Fin 3)) (j : Fin 3) : Prop :=
  ∃ M' F' : MvPowerSeries (Fin 3) s.equation.K, t.equation=s.equation.withCoefficients M' F' ∧
    subst (chartVariable T j) s.equation.M=X j^(p-1)*M' ∧ subst (chartVariable T j) s.equation.F=X j^p*F'

def SelectedCorner (c : BoundaryChart) (s t : BoundaryPoint p) (D : ℝ) : Prop :=
  s.three=true ∧ t.three=true ∧ t.boundaryOffsets=c.offsets D s.boundaryOffsets ∧
    s.ChartDivision t c.otherIndices c.exceptionalIndex

theorem SelectedCorner.step {c : BoundaryChart} {s t : BoundaryPoint p} {D : ℝ}
    (h : SelectedCorner c s t D) : s.Step t D 1 := by
  obtain ⟨ss,tt,offset,m,f,id,l,b⟩ := h
  rw [Step,if_pos tt]
  exact ⟨c,by simp [ss],offset,m,f,id,rfl,l,b⟩

theorem SelectedCorner.region [Fact p.Prime] {c : BoundaryChart} {s t : BoundaryPoint p} {D : ℝ}
    (h : SelectedCorner c s t D) (prep : s.Prepared D) :
    t.polygon D=c.region (s.polygon D) := by
  obtain ⟨ss,_,offset,m,f,id,lin,con⟩ := h
  have move := c.region_of_strict_transform p (Fact.out : p.Prime).one_lt _ _ _ _ D s.boundaryOffsets lin con
    (fun x hx => ⟨prep.axis x hx,prep.transverse ss x hx,prep.total x hx⟩)
  rw [← offset] at move
  have eq := congrArg (fun z : PointEquation p => polyhedron p z.M z.F) id
  change polyhedron p t.equation.M t.equation.F=polyhedron p m f at eq
  change _=c.region (s.polygon D) at move
  simpa only [polygon,eq,boundaryOffsets] using move

theorem SelectedCorner.quadrant [Fact p.Prime] {c : BoundaryChart} {s t : BoundaryPoint p} {D : ℝ}
    (h : SelectedCorner c s t D) (prep : s.Prepared D) {u : ℝ × ℝ} (shape : s.polygon D=Set.Ici u) :
    t.polygon D=Set.Ici (c.pointMap u) := by
  rw [h.region prep,shape,c.region_quadrant]

/-- A permissible chart on one of the curves (Z,u₁,uⱼ). The projection
condition identifies the chart where the primary data is being retained. -/
def SelectedCurve (c : BoundaryChart) (s t : BoundaryPoint p) (D : ℝ) : Prop :=
  s.three=true ∧ t.three=true ∧ t.boundaryOffsets=c.subtractOnAxis (1-D) s.boundaryOffsets ∧
    (∀ v ∈ s.polygon D, c.permitsShift v) ∧ HasCurveCenterOrder p c.exceptionalIndex s.equation.M s.equation.F ∧
    s.ChartDivision t {0} c.exceptionalIndex

theorem SelectedCurve.mem_polygon [Fact p.Prime] {c : BoundaryChart} {s t : BoundaryPoint p} {D : ℝ}
    (h : SelectedCurve c s t D) (v : ℝ × ℝ) :
    v ∈ t.polygon D ↔ c.subtractOnAxis (-1) v ∈ s.polygon D := by
  obtain ⟨_,_,offset,bounds,_,m,f,id,lin,con⟩ := h
  have eq := congrArg (fun z : PointEquation p => polyhedron p z.M z.F) id
  change polyhedron p t.equation.M t.equation.F=polyhedron p m f at eq
  have d0 := congrArg Prod.fst offset
  have e0 := congrArg Prod.snd offset
  cases c with
  | second =>
    have d : (t.d:ℝ)=D+s.d-1 := by change (t.d:ℝ)=(s.d:ℝ)-(1-D) at d0; linarith
    have e : (t.e:ℝ)=s.e := e0
    rw [polygon,eq,d,e,curve_center_polygon_shift p (Fact.out : p.Prime).one_lt _ _ _ _ D _ _ lin con bounds]
    simp [BoundaryChart.subtractOnAxis,polygon]
  | third =>
    have d : (t.d:ℝ)=s.d := d0
    have e : (t.e:ℝ)=D+s.e-1 := by change (t.e:ℝ)=(s.e:ℝ)-(1-D) at e0; linarith
    rw [polygon,eq,d,e,curve_center_polygon_shift_third p (Fact.out : p.Prime).one_lt _ _ _ _ D _ _ lin con bounds]
    simp [BoundaryChart.subtractOnAxis,polygon]

theorem SelectedCurve.quadrant [Fact p.Prime] {c : BoundaryChart} {s t : BoundaryPoint p} {D : ℝ}
    (h : SelectedCurve c s t D) {u : ℝ × ℝ} (shape : s.polygon D=Set.Ici u) :
    t.polygon D=Set.Ici (c.subtractOnAxis 1 u) := by
  ext v
  rw [h.mem_polygon,shape]
  cases c with
  | second =>
    change (u.1 ≤ v.1-(-1) ∧ u.2 ≤ v.2) ↔ u.1-1 ≤ v.1 ∧ u.2 ≤ v.2
    exact and_congr_left (fun _ => by constructor <;> intro k <;> linarith)
  | third =>
    change (u.1 ≤ v.1 ∧ u.2 ≤ v.2-(-1)) ↔ u.1 ≤ v.1 ∧ u.2-1 ≤ v.2
    exact and_congr_right (fun _ => by constructor <;> intro k <;> linarith)

inductive SelectedCurveRun (c : BoundaryChart) (D : ℝ) : ℕ → BoundaryPoint p → BoundaryPoint p → Prop where
  | nil (s) : SelectedCurveRun c D 0 s s
  | cons {s t v n} : SelectedCurve c s t D → SelectedCurveRun c D n t v → SelectedCurveRun c D (n+1) s v

theorem SelectedCurveRun.quadrant [Fact p.Prime] {c : BoundaryChart} {D : ℝ} {n : ℕ} {s t : BoundaryPoint p}
    (run : SelectedCurveRun c D n s t) {u : ℝ × ℝ} (shape : s.polygon D=Set.Ici u) :
    t.polygon D=Set.Ici (c.subtractOnAxis n u) ∧
      t.boundaryOffsets=c.subtractOnAxis ((n:ℝ)*(1-D)) s.boundaryOffsets := by
  induction run generalizing u with
  | nil s => cases c <;> simpa [BoundaryChart.subtractOnAxis] using shape
  | @cons s v t n step tail ih =>
    obtain ⟨poly,offset⟩ := ih (step.quadrant shape)
    rw [step.2.2.1] at offset
    refine ⟨poly.trans (congrArg Set.Ici ?_),offset.trans ?_⟩ <;> cases c <;> apply Prod.ext <;>
      simp [BoundaryChart.subtractOnAxis] <;> ring

/-- A point blowup with its chosen chart, followed by any finite run of
curve blowups along that exceptional coordinate. -/
def CornerCurveBlock (c : BoundaryChart) (n : ℕ) (s t : BoundaryPoint p) (D : ℝ) : Prop :=
  ∃ mid, SelectedCorner c s mid D ∧ SelectedCurveRun c D n mid t

theorem CornerCurveBlock.quadrant [Fact p.Prime] {c n} {s t : BoundaryPoint p} {D : ℝ}
    (block : CornerCurveBlock c n s t D) (prep : s.Prepared D) {u : ℝ × ℝ} (shape : s.polygon D=Set.Ici u) :
    t.polygon D=Set.Ici (c.afterPointCurves 1 n u) ∧
      t.boundaryOffsets=c.afterPointCurves (1-D) n s.boundaryOffsets := by
  obtain ⟨mid,point,run⟩ := block
  obtain ⟨polygon,offset⟩ := run.quadrant (point.quadrant prep shape)
  rw [point.2.2.1] at offset
  refine ⟨polygon.trans (congrArg Set.Ici ?_),offset.trans ?_⟩ <;> cases c <;> apply Prod.ext <;>
    simp [BoundaryChart.subtractOnAxis,BoundaryChart.pointMap,BoundaryChart.offsets,BoundaryChart.afterPointCurves] <;> ring

/-- The number of curve divisions on each transverse axis. -/
def incrementCurveCount (c : BoundaryChart) (m : ℕ × ℕ) : ℕ × ℕ :=
  match c with
  | .second => (m.1+1,m.2)
  | .third => (m.1,m.2+1)

private def subtractCurves (T : ℝ) (m : ℕ × ℕ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.1-m.1*T,u.2-m.2*T)

private theorem subtractCurves_cons (c : BoundaryChart) (T : ℝ) (m : ℕ × ℕ) (u : ℝ × ℝ) :
    subtractCurves T m (c.subtractOnAxis T u)=subtractCurves T (incrementCurveCount c m) u := by
  cases c <;> apply Prod.ext <;> simp [subtractCurves,incrementCurveCount,BoundaryChart.subtractOnAxis] <;> ring

/-- A finite sequence of permissible curve divisions. Consecutive centers
may use different axes. -/
inductive CurveChain (D : ℝ) : (ℕ × ℕ) → BoundaryPoint p → BoundaryPoint p → Prop where
  | nil (s) : CurveChain D (0,0) s s
  | cons {c s t v m} : SelectedCurve c s t D → CurveChain D m t v → CurveChain D (incrementCurveCount c m) s v

private theorem CurveChain.quadrant [Fact p.Prime] {D : ℝ} {m : ℕ × ℕ} {s t : BoundaryPoint p}
    (chain : CurveChain D m s t) {u : ℝ × ℝ} (shape : s.polygon D=Set.Ici u) :
    t.polygon D=Set.Ici (subtractCurves 1 m u) ∧ t.boundaryOffsets=subtractCurves (1-D) m s.boundaryOffsets := by
  induction chain generalizing u with
  | nil => simpa [subtractCurves] using shape
  | cons step _ ih =>
    obtain ⟨poly,offset⟩ := ih (step.quadrant shape)
    rw [step.2.2.1,subtractCurves_cons] at offset
    exact ⟨poly.trans (congrArg Set.Ici (subtractCurves_cons ..)),offset⟩

/-- One point blowup with either coordinate corner, followed by any finite
sequence of selected curve divisions in either coordinate. -/
def MixedCornerBlock (c : BoundaryChart) (m : ℕ × ℕ) (s t : BoundaryPoint p) (D : ℝ) : Prop :=
  ∃ mid, SelectedCorner c s mid D ∧ CurveChain D m mid t

theorem MixedCornerBlock.quadrant [Fact p.Prime] {c m} {s t : BoundaryPoint p} {D : ℝ}
    (block : MixedCornerBlock c m s t D) (prep : s.Prepared D) {u : ℝ × ℝ} (shape : s.polygon D=Set.Ici u) :
    t.polygon D=Set.Ici (c.afterChartCurves 1 m u) ∧ t.boundaryOffsets=c.afterChartCurves (1-D) m s.boundaryOffsets := by
  obtain ⟨mid,point,chain⟩ := block
  obtain ⟨poly,offset⟩ := chain.quadrant (point.quadrant prep shape)
  rw [point.2.2.1] at offset
  refine ⟨poly.trans (congrArg Set.Ici ?_),offset.trans ?_⟩ <;> cases c <;> apply Prod.ext <;>
    simp [subtractCurves,BoundaryChart.pointMap,BoundaryChart.offsets,BoundaryChart.afterChartCurves] <;> ring

theorem CornerCurveBlock.mixed {c n} {s t : BoundaryPoint p} {D : ℝ} (block : CornerCurveBlock c n s t D) :
    ∃ m, MixedCornerBlock c m s t D := by
  obtain ⟨mid,point,run⟩ := block
  suffices h : ∃ m, CurveChain D m mid t by
    obtain ⟨m,chain⟩ := h
    exact ⟨m,mid,point,chain⟩
  clear point
  induction run with
  | nil v => exact ⟨_,.nil v⟩
  | cons step _ ih => obtain ⟨_,chain⟩ := ih; exact ⟨_,.cons step chain⟩

end BoundaryPoint
end Resolution.ArtinSchreier
