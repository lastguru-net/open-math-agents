import research.Resolution.PureUnitIndexSequence

/-! A discrete ordinate for the portion of a quadratic sequence consisting
of signed two-boundary points and three-boundary points. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
open MvPowerSeries Resolution.Inseparable

variable {p : ℕ}

def boundaryHeight (s : BoundaryPoint p) (D : ℝ) :=
  if s.three then projectedWidth (s.polygon D) else s.ordinate D

/-- At fixed projection abscissa, the ordinate of a signed point, when
nonnegative, lies on a fixed lattice depending only on pD. -/
theorem signed_ordinate_lattice [Fact p.Prime] (s : BoundaryPoint p) (D : ℝ) (N : ℕ)
    (integral : (p:ℝ)*D=N) (src : s.Prepared D) (he : (s.e:ℝ)=1/p) (positive : 1 ≤ s.ordinate D) :
    ∃ n : ℕ, (N.factorial:ℝ)*s.ordinate D=n := by
  obtain ⟨x,hx,front,raw,_,least⟩ := projected_vertical_vertex p s.equation.M s.equation.F D s.d s.e src.axis src.total src.slice
  have beta : s.ordinate D=(x 2-s.e)/(D-x 0) := least.csInf_eq
  rcases raw with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
  · exact False.elim (not_lt_of_ge (src.rear v hv) front)
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  change (v 0:ℝ)/p < D at front
  have lt : v 0<N := by
    exact_mod_cast (show (v 0:ℝ)<N by rw [← integral]; linarith only [(div_lt_iff₀ pp).mp front])
  let l := N-v 0
  have lp : 0<l := Nat.sub_pos_of_lt lt
  have value : (l:ℝ)=(p:ℝ)*D-v 0 := by dsimp [l]; rw [Nat.cast_sub lt.le,integral]
  have z : ((p:ℝ)*D-v 0)≠0 := value ▸ (show (l:ℝ) ≠ 0 by exact_mod_cast lp.ne')
  have shape : s.ordinate D=((v 2:ℝ)-1)/l := by
    rw [beta,he,value]
    change ((v 2:ℝ)/p-1/p)/(D-v 0/p)=_
    field_simp [pp.ne',(sub_pos.mpr front).ne',z]
  have vpos : 1 ≤ v 2 := by
    rw [shape] at positive
    have le := (le_div_iff₀ (show (0:ℝ)<l by exact_mod_cast lp)).mp positive
    exact_mod_cast (show (1:ℝ) ≤ v 2 by linarith only [le,(Nat.cast_nonneg l : (0:ℝ) ≤ l)])
  obtain ⟨m,eq⟩ := Nat.dvd_factorial lp (show l ≤ N from Nat.sub_le _ _)
  refine ⟨m*(v 2-1),?_⟩
  rw [shape,eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub vpos,Nat.cast_one]
  field_simp [(show (l:ℝ)≠0 by exact_mod_cast lp.ne')]

/-- On the signed and three-component strata the real height cannot rise at
gamma two. Entering the three-component locus strictly reduces a signed
ordinate exceeding one. -/
theorem Step.signed_boundary_height {s t : BoundaryPoint p} {D : ℝ} {q : ℕ} [Fact p.Prime]
    (step : s.Step t D q) (src : s.Prepared D) (dest : t.Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (gs : s.gamma D=2) (gt : t.gamma D=2)
    (signed : s.three=false → (s.e:ℝ)=1/p) (signed' : t.three=false → (t.e:ℝ)=1/p) :
    t.boundaryHeight D ≤ s.boundaryHeight D ∧
      (s.three=false → t.three=true → 1<s.ordinate D → t.boundaryHeight D < s.boundaryHeight D) := by
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp := (Fact.out : p.Prime).one_lt
  cases tt : t.three with
  | false =>
    have deg := step.degree_one_of_gamma_two src dest integral gs gt
    simp only [Step,tt,Bool.false_eq_true,if_false] at step
    obtain ⟨de,step⟩ := step
    have next := dest.total
    rw [de] at next
    have ht := signed' tt
    cases ss : s.three with
    | false =>
      rw [if_neg (by simp [ss])] at step
      have res := mixed_point_chart_gamma p _ _ _ _ q step.mixed src.prep dest.prep src.orderM src.orderF
        D s.d s.e t.e (Or.inr (signed ss)) (Or.inr ht) src.rear integral src.offset src.axis src.total src.slice next
      obtain ⟨_,row,_⟩ := res
      have same : (t.e:ℝ)=s.e := ht.trans (signed ss).symm
      change ChartRowBound p s.e t.e q (s.ordinate D) _ at row
      rw [same] at row
      refine ⟨?_,by simp⟩
      simpa only [boundaryHeight,ss,tt,Bool.false_eq_true,if_false,ordinate,polygon,de,same] using row.sameProjection.1
    | true =>
      rw [if_pos ss] at step
      have ax := dest.axis
      rw [de] at ax
      obtain ⟨_,_,_,_,_,cap⟩ := off_axis_boundary_point_estimates p _ _ _ _ q step src.prep dest.prep src.orderM src.orderF
        D s.d s.e t.e (ht ▸ (one_div_pos.mpr pp).le) src.rear integral src.offset
        (fun x hx => ⟨src.axis x hx,src.transverse ss x hx⟩) src.total src.slice ax next
      refine ⟨?_,by simp⟩
      simpa only [boundaryHeight,ss,tt,if_true,Bool.false_eq_true,if_false,ordinate,polygon,de,deg,Nat.cast_one,div_one] using cap ht
  | true =>
    cases ss : s.three with
    | true =>
      obtain ⟨a,law⟩ := step.corner_region src ss tt
      have bounds := fun x hx => And.intro (src.axis x hx) (src.transverse ss x hx)
      obtain ⟨v,hv,least⟩ := projected_sum_witness p _ _ D s.d s.e bounds src.slice
      refine ⟨?_,by simp⟩
      simpa only [boundaryHeight,ss,tt,if_true,law] using a.width_le (s.polygon D) (fun u hu => projectedRegion_nonnegative bounds hu) v hv least
    | false =>
      rw [Step,if_pos tt] at step
      obtain ⟨c,entry,offset,m,f,id,_,lin,con⟩ := step
      obtain rfl := entry ss
      have de : (t.d:ℝ)=s.d := congrArg Prod.fst offset
      have ne : (t.e:ℝ)=D+s.d+s.e-1 := congrArg Prod.snd offset
      have law := congrArg (fun z : PointEquation p => polyhedron p z.M z.F) id
      change polyhedron p t.equation.M t.equation.F=polyhedron p m f at law
      have he := signed ss
      have bounds (x) (hx : x ∈ polyhedron p s.equation.M s.equation.F) := And.intro (src.axis x hx) (src.total x hx)
      simp only [he] at bounds
      obtain ⟨_,_,_,_,cap,_⟩ := signed_two_boundary_third_chart_of_front p hp _ _ _ _ D s.d lin con integral
        (fun a h small => False.elim (not_lt_of_ge (src.rear a h.prop) small)) bounds src.slice
      have left := cap.trans (min_le_left _ _)
      have right := cap.trans (min_le_right _ _)
      have round : 1+⌊s.ordinate D⌋₊=2 := by
        simpa only [gamma,ss,Bool.false_eq_true,if_false,pointChartGamma,if_neg (he.trans_ne (one_div_pos.mpr pp).ne'),ordinate] using gs
      have low : 1 ≤ s.ordinate D := (Nat.one_le_floor_iff _).mp (by omega)
      simp only [boundaryHeight,tt,if_true,ss,Bool.false_eq_true,if_false,ordinate,polygon,law,de,ne,he] at low ⊢
      exact ⟨by linarith only [left,right,low],fun _ _ high => by linarith only [left,right,high]⟩

end Resolution.ArtinSchreier.BoundaryPoint
