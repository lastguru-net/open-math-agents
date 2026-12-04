import research.Resolution.OrdinaryUnitOrdinate
import research.Resolution.CornerCenterSequence

/-! Propagation of the small-abscissa condition (6.39) in the two finite
charts and at both coordinate corners of a prepared point blowup. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
open MvPowerSeries
variable {p : ℕ}

/-- The extra assumption (6.39) on the projected polygon. -/
def SmallAbscissa (s : BoundaryPoint p) (D : ℝ) : Prop :=
  s.abscissa D<1 ∧ (s.three=true → s.leftOrdinate D<1)

private theorem Prepared.first_le {s : BoundaryPoint p} {D : ℝ} (src : s.Prepared D) {u : ℝ × ℝ} (h : u ∈ s.polygon D) :
    s.abscissa D ≤ u.1 := by
  apply csInf_le _ (Set.mem_image_of_mem Prod.fst h)
  refine ⟨0,?_⟩
  rintro _ ⟨v,⟨x,hx,front,le,_⟩,rfl⟩
  exact (div_nonneg (sub_nonneg.mpr (src.axis x hx)) (sub_pos.mpr front).le).trans le

private theorem Prepared.ordinate_le {s : BoundaryPoint p} {D b : ℝ} (src : s.Prepared D)
    (h : (s.abscissa D,b) ∈ s.polygon D) : s.leftOrdinate D ≤ b :=
  csInf_le (section_bddBelow_of_total D s.d s.e (s.abscissa D) src.total) h

private theorem Step.finite_abscissa [Fact p.Prime] {s t : BoundaryPoint p} {D : ℝ} {q : ℕ}
    (h : s.Step t D q) (finite : t.three=false) (src : s.Prepared D) (dst : t.Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) : t.abscissa D=s.sumMinimum D-1 := by
  rw [Step,if_neg (by simp [finite])] at h
  obtain ⟨offset,h⟩ := h
  have move : IsMixedPointSuccessor p s.equation.M s.equation.F t.equation.M t.equation.F q := by
    cases ss : s.three with
    | false => rw [if_neg (by simp [ss])] at h; exact h.mixed
    | true => rw [if_pos ss] at h; exact h.mono (fun _ z => z.1)
  have next := dst.total
  rw [offset] at next
  obtain ⟨left,_⟩ := successor_of_chart_comparison p _ _ _ _ q move D s.d s.e t.e _
    (general_point_chart_rows p _ _ src.prep src.orderM src.orderF D s.d s.e src.rear integral src.offset src.axis src.total src.slice t.e)
    (fun z => polyhedron_subset_of_prepared p _ _ z dst.prep) next
  simpa only [abscissa,polygon,offset,sumMinimum] using left.csInf_eq

private theorem Step.coordinate_image [Fact p.Prime] {s t : BoundaryPoint p} {D : ℝ} {q : ℕ}
    (h : s.Step t D q) (corner : t.three=true) (src : s.Prepared D) :
    ∃ c : BoundaryChart, (s.three=false → c=.third) ∧ t.polygon D=c.region (s.polygon D) := by
  rw [Step,if_pos corner] at h
  obtain ⟨c,kind,offset,m,f,id,_,lin,con⟩ := h
  refine ⟨c,kind,?_⟩
  have eq := congrArg (fun z : PointEquation p => polyhedron p z.M z.F) id
  change polyhedron p t.equation.M t.equation.F=polyhedron p m f at eq
  cases ss : s.three with
  | true =>
    have law := c.region_of_strict_transform p (Fact.out : p.Prime).one_lt _ _ _ _ D (s.d,s.e) lin con
      (fun x hx => ⟨src.axis x hx,src.transverse ss x hx,src.total x hx⟩)
    rw [← offset] at law
    simpa only [polygon,eq] using law
  | false =>
    obtain rfl := kind ss
    have d : (t.d:ℝ)=s.d := congrArg Prod.fst offset
    have e : (t.e:ℝ)=D+s.d+s.e-1 := congrArg Prod.snd offset
    ext v
    change v ∈ projectedRegion (polyhedron p t.equation.M t.equation.F) D t.d t.e ↔
      ∃ u ∈ s.polygon D, u.1 ≤ v.1 ∧ u.1+u.2-1 ≤ v.2
    rw [eq,d,e]
    exact projected_region_point_transform p (Fact.out : p.Prime).one_lt _ _ _ _ D s.d s.e lin con src.axis src.total v

private theorem third_vertex {s t : BoundaryPoint p} {D : ℝ} (src : s.Prepared D) (dst : t.Prepared D)
    (image : t.polygon D=BoundaryChart.third.region (s.polygon D)) :
    t.abscissa D=s.abscissa D ∧ t.leftOrdinate D ≤ s.abscissa D+s.leftOrdinate D-1 := by
  have mem : (s.abscissa D,s.abscissa D+s.leftOrdinate D-1) ∈ t.polygon D := by
    rw [image]
    exact ⟨_,src.left_vertex.2,le_rfl⟩
  have first : IsLeast (Prod.fst '' t.polygon D) (s.abscissa D) := by
    refine ⟨⟨_,mem,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    rw [image] at hw
    obtain ⟨u,hu,le⟩ := hw
    exact (src.first_le hu).trans le.1
  have eq : t.abscissa D=s.abscissa D := first.csInf_eq
  exact ⟨eq,dst.ordinate_le (by rwa [eq])⟩

private theorem second_vertex {s t : BoundaryPoint p} {D : ℝ} (src : s.Prepared D) (dst : t.Prepared D)
    (ss : s.three=true) (image : t.polygon D=BoundaryChart.second.region (s.polygon D)) :
    t.abscissa D ≤ s.abscissa D+s.leftOrdinate D-1 ∧ t.leftOrdinate D ≤ s.leftOrdinate D := by
  obtain ⟨v,hv,least⟩ := projected_sum_witness p _ _ D s.d s.e (fun x hx => ⟨src.axis x hx,src.transverse ss x hx⟩) src.slice
  have on : (v.1+v.2-1,v.2) ∈ t.polygon D := by rw [image]; exact ⟨v,hv,le_rfl⟩
  have first : IsLeast (Prod.fst '' t.polygon D) (v.1+v.2-1) := by
    refine ⟨⟨_,on,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    rw [image] at hw
    obtain ⟨u,hu,le⟩ := hw
    exact (sub_le_sub_right (least u hu) 1).trans le.1
  have eq : t.abscissa D=v.1+v.2-1 := first.csInf_eq
  have sum := least _ src.left_vertex.2
  change v.1+v.2 ≤ s.abscissa D+s.leftOrdinate D at sum
  exact ⟨eq.trans_le (sub_le_sub_right sum 1),(dst.ordinate_le (by rwa [eq])).trans (by linarith [src.first_le hv])⟩

/-- Under (6.39), every point blowup has nonincreasing abscissa, and a
transition from three components to two has strictly smaller abscissa.
The small-abscissa condition holds again at the target. -/
theorem Step.small_abscissa [Fact p.Prime] {s t : BoundaryPoint p} {D : ℝ} {q : ℕ}
    (h : s.Step t D q) (src : s.Prepared D) (dst : t.Prepared D) (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (gamma : s.gamma D=1) (small : s.SmallAbscissa D) : t.SmallAbscissa D ∧ t.abscissa D ≤ s.abscissa D ∧
      (s.three=true → t.three=false → t.abscissa D<s.abscissa D) := by
  have beta : s.leftOrdinate D ≤ 1 := by
    cases ss : s.three with
    | true => exact (small.2 ss).le
    | false => exact (gamma_one_ordinate ss gamma).1
  cases tt : t.three with
  | false =>
    have eq := h.finite_abscissa tt src dst integral
    have sum := src.sumMinimum_le
    have decrease : t.abscissa D ≤ s.abscissa D := by linarith
    exact ⟨⟨decrease.trans_lt small.1,by simp [tt]⟩,decrease,fun ss _ => by linarith [small.2 ss]⟩
  | true =>
    obtain ⟨c,kind,image⟩ := h.coordinate_image tt src
    cases c with
    | third =>
      obtain ⟨eq,ord⟩ := third_vertex src dst image
      exact ⟨⟨eq.trans_lt small.1,fun _ => by linarith [small.1]⟩,eq.le,by simp⟩
    | second =>
      have ss : s.three=true := by cases b : s.three <;> simp_all
      have ⟨a,b⟩ := second_vertex src dst ss image
      have decrease : t.abscissa D < s.abscissa D := by linarith [small.2 ss]
      exact ⟨⟨decrease.trans small.1,fun _ => b.trans_lt (small.2 ss)⟩,decrease.le,by simp⟩

end Resolution.ArtinSchreier.BoundaryPoint
