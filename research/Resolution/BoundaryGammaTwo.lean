import research.Resolution.BoundaryPointSequence
import research.Resolution.UnitCornerPolygon

/-! The two-step geometry at gamma two, allowing either coordinate corner
or a closed point of either residue degree off the two axes. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
open MvPowerSeries Resolution.Inseparable

variable {p : ℕ}

def ordinate (s : BoundaryPoint p) (D : ℝ) :=
  sInf (faceOrdinates (s.polygon D) (sInf (Prod.fst '' s.polygon D)))

/-- The first transition in Lemma 6.15 has a translated unit-edge polygon,
without a hypothesis on the transformed polygon's vertices. -/
theorem Step.gamma_two_entry {s t : BoundaryPoint p} {D : ℝ} {q : ℕ} [Fact p.Prime]
    (step : s.Step t D q) (source : s.Prepared D) (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (ss : s.three=false) (tt : t.three=true) (old : s.gamma D=2) (new : t.gamma D=2)
    (initial : (s.e:ℝ)=0 ∨ s.ordinate D=1) :
    (∃ a b, t.polygon D=unitCornerRegion a b) ∧ ((s.e:ℝ)=0 → s.ordinate D=2) := by
  rw [Step,if_pos tt] at step
  obtain ⟨c,entry,offset,m,f,id,_,lin,con⟩ := step
  obtain rfl := entry ss
  have de : (t.d:ℝ)=s.d := congrArg Prod.fst offset
  have newE : (t.e:ℝ)=D+s.d+s.e-1 := congrArg Prod.snd offset
  have poly := congrArg (fun u : PointEquation p => polyhedron p u.M u.F) id
  change polyhedron p t.equation.M t.equation.F=polyhedron p m f at poly
  have law : t.polygon D=projectedRegion (polyhedron p m f) D s.d (D+s.d+s.e-1) := by
    simp only [polygon,poly,de,newE]
  have hp := (Fact.out : p.Prime).one_lt
  simp only [gamma,tt,if_true,law] at new
  rw [law]
  rcases source.kind ss with he|he
  · have bounds (x) (hx : x ∈ polyhedron p s.equation.M s.equation.F) :
        (s.d:ℝ) ≤ x 1 ∧ (s.e:ℝ) ≤ x 2 ∧ D+s.d+s.e ≤ x 0+x 1+x 2 := by
      have nn : x ∈ Set.Ici 0 := hx (Set.Ici 0) (convex_Ici _) (fun _ _ h h₀ => h₀.trans h)
        (fun u _ j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (fun u _ j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      exact ⟨source.axis x hx,he ▸ nn 2,source.total x hx⟩
    have oldGamma : max 1 ⌈s.ordinate D⌉₊=2 := by simpa only [gamma,ss,Bool.false_eq_true,if_false,pointChartGamma,he,if_true,ordinate] using old
    have eqcase := (two_boundary_third_chart p hp _ _ _ _ D s.d s.e lin con bounds source.slice).2.2.2
    exact ⟨⟨_,_,ordinary_gamma_two_polygon p hp _ _ _ _ D s.d s.e lin con bounds source.slice oldGamma new⟩,
      fun _ => (eqcase oldGamma.ge (oldGamma.trans new.symm).le).2.1⟩
  · have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
    have beta : s.ordinate D=1 := initial.resolve_left (by rw [he]; exact (one_div_pos.mpr pp).ne')
    have bounds (x) (hx : x ∈ polyhedron p s.equation.M s.equation.F) := And.intro (source.axis x hx) (source.total x hx)
    simp only [ordinate,polygon,he] at beta
    simp only [he] at new bounds ⊢
    refine ⟨⟨_,_,signed_gamma_two_polygon p hp _ _ _ _ D s.d lin con integral
      (fun a h small => False.elim (not_lt_of_ge (source.rear a h.prop) small)) bounds source.slice beta new⟩,fun h => False.elim ((one_div_pos.mpr pp).ne' h)⟩

theorem Step.gamma_two_unit_edge {s t : BoundaryPoint p} {D : ℝ} {q : ℕ} [Fact p.Prime]
    (step : s.Step t D q) (source : s.Prepared D) (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (ss : s.three=false) (tt : t.three=true) (old : s.gamma D=2) (new : t.gamma D=2)
    (initial : (s.e:ℝ)=0 ∨ s.ordinate D=1) :
    ∃ a b, t.polygon D=unitCornerRegion a b :=
  (step.gamma_two_entry source integral ss tt old new initial).1

/-- After a unit-edge transition, persistent gamma two forces the very next
point off the axes and rational over the current residue field. In the signed
case its ordinate is exactly one. In the ordinary case its ordinate is at most
two and is strictly smaller than two at an integral projection abscissa. -/
theorem gamma_two_exit {s t u : BoundaryPoint p} {D : ℝ} {q r : ℕ} [Fact p.Prime]
    (first : s.Step t D q) (second : t.Step u D r) (src : s.Prepared D) (middle : t.Prepared D)
    (dest : u.Prepared D) (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (ss : s.three=false) (tt : t.three=true) (gs : s.gamma D=2) (gt : t.gamma D=2) (gu : u.gamma D=2)
    (initial : (s.e:ℝ)=0 ∨ s.ordinate D=1) :
    u.three=false ∧ r=1 ∧
      (((u.e:ℝ)=0 ∧ u.ordinate D ≤ 2 ∧ ((∃ n : ℕ, D=n) → u.ordinate D < 2)) ∨
       ((u.e:ℝ)=1/(p:ℝ) ∧ u.ordinate D=1)) := by
  obtain ⟨a,b,shape⟩ := first.gamma_two_unit_edge src integral ss tt gs gt initial
  have width : projectedWidth (t.polygon D)=1 := by rw [shape,projectedWidth_unitCorner]
  have uu : u.three=false := by
    cases h : u.three with
    | false => rfl
    | true =>
      obtain ⟨c,law⟩ := second.corner_region middle tt h
      simp only [gamma,h,if_true,law,shape,BoundaryChart.region_unitCorner,projectedWidth_quadrant,Nat.floor_zero,add_zero] at gu
      omega
  have deg : r=1 := by
    by_contra wrong
    have raw := second
    simp only [Step,uu,tt,Bool.false_eq_true,if_false,if_true] at raw
    obtain ⟨_,_,P,irr,_,_,⟨eq,_⟩,_⟩ := raw.2
    have pos := irr.natDegree_pos
    have drop := (second.gamma_descent middle dest integral).2.2 (by omega) (by omega)
    omega
  refine ⟨uu,deg,?_⟩
  simp only [Step,uu,tt,Bool.false_eq_true,if_false,if_true] at second
  obtain ⟨de,step⟩ := second
  have axes (x) (hx : x ∈ polyhedron p t.equation.M t.equation.F) := And.intro (middle.axis x hx) (middle.transverse tt x hx)
  have axis := dest.axis
  have total := dest.total
  rw [de] at axis total
  have pos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have nonneg : 0 ≤ (u.e:ℝ) := by
    rcases dest.kind uu with h|h
    · exact h.ge
    · rw [h]; exact (one_div_pos.mpr pos).le
  obtain ⟨_,_,_,ordinary,integer,signed⟩ := off_axis_boundary_point_estimates p _ _ _ _ r step middle.prep dest.prep
    middle.orderM middle.orderF D t.d t.e u.e nonneg middle.rear integral middle.offset axes middle.total middle.slice axis total
  change projectedWidth (projectedRegion (polyhedron p t.equation.M t.equation.F) D t.d t.e)=1 at width
  rcases dest.kind uu with h|h
  · left
    refine ⟨h,?_,?_⟩
    · have cap := ordinary h
      simp only [width,deg,Nat.cast_one,div_one,Nat.floor_one] at cap
      simpa only [ordinate,polygon,de,one_add_one_eq_two] using cap
    · intro dn
      simpa only [ordinate,polygon,de] using integer h dn width.le
  · right
    refine ⟨h,le_antisymm ?_ ?_⟩
    · have cap := signed h
      simpa only [ordinate,polygon,de,width,deg,Nat.cast_one,div_one] using cap
    · have g : 1+⌊u.ordinate D⌋₊=2 := by
        simpa only [gamma,uu,Bool.false_eq_true,if_false,pointChartGamma,if_neg (h.trans_ne (one_div_pos.mpr pos).ne'),ordinate] using gu
      exact (Nat.one_le_floor_iff _).mp (by omega)

end Resolution.ArtinSchreier.BoundaryPoint
