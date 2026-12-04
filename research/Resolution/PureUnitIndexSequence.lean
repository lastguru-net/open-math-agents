import research.Resolution.PureGammaTwoExit
import research.Resolution.PureUnitIndexPersistence

/-! Propagation of the unit-index condition through a sequence of ordinary
two-boundary points. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
open MvPowerSeries

variable {p : ℕ}

def HasUnitIndex (s : BoundaryPoint p) (D : ℝ) : Prop :=
  ∃ i j : ℕ, (p:ℝ)*D-i=1 ∧ coeff (spaceIndex i j 2) s.equation.F ≠ 0 ∧
    (j:ℝ)-p*s.d=sInf (Prod.fst '' s.polygon D)

theorem gamma_pos (s : BoundaryPoint p) (D : ℝ) : 1 ≤ s.gamma D := by
  dsimp only [gamma,pointChartGamma]; split <;> first | split <;> omega | omega

/-- At ordinary ordinate two the unit-index condition propagates through
a finite-chart step of a pure equation. If the preceding ordinate is smaller
than two, a step between ordinary points cannot raise it to two. -/
theorem Step.ordinary_unit_index {s t : BoundaryPoint p} {D : ℝ} {q : ℕ} [Fact p.Prime]
    (step : s.Step t D q) (src : s.Prepared D) (dest : t.Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (pure : s.equation.M=0) (ss : s.three=false) (tt : t.three=false)
    (hs : (s.e:ℝ)=0) (ht : (t.e:ℝ)=0) (gs : s.gamma D=2) (prior : s.ordinate D=2 → s.HasUnitIndex D)
    (beta : t.ordinate D=2) : t.HasUnitIndex D := by
  simp only [Step,ss,tt,Bool.false_eq_true,if_false] at step
  obtain ⟨de,line⟩ := step
  rw [hs] at de
  have offset := src.offset
  have total := src.total
  have axis := src.axis
  have next := dest.total
  have prep := src.prep
  have h := line.mixed
  rw [hs] at offset
  rw [pure,hs] at total
  rw [pure] at axis prep h
  rw [de,ht] at next
  obtain ⟨_,_,_,_,_,_,l,n,_,_,_,⟨lp,cap,weak,_⟩,_⟩ := mixed_point_ordinate_coefficient p 0 s.equation.F t.equation.M t.equation.F _ h
    prep dest.prep (by simp) src.orderF D s.d 0 0 (by simp) integral offset axis total (by simpa only [pure] using src.slice) next
  have oldBound : s.ordinate D ≤ 2 := by
    have round : max 1 ⌈s.ordinate D⌉₊=2 := by simpa only [gamma,ss,Bool.false_eq_true,if_false,pointChartGamma,hs,if_true,ordinate] using gs
    exact (Nat.le_ceil _).trans (show (⌈s.ordinate D⌉₊:ℝ) ≤ 2 by exact_mod_cast (show ⌈s.ordinate D⌉₊ ≤ 2 by omega))
  have cap' : t.ordinate D ≤ (n:ℝ)/l := by simpa only [ordinate,polygon,de,ht,mul_zero,sub_zero] using cap
  have weak' : (n:ℝ) ≤ l*s.ordinate D := by simpa only [ordinate,polygon,pure,hs,mul_zero,zero_add] using weak
  have lpos : (0:ℝ)<l := by exact_mod_cast lp
  have monotone : t.ordinate D ≤ s.ordinate D := cap'.trans ((div_le_iff₀ lpos).mpr (by simpa only [mul_comm (s.ordinate D) (l:ℝ)] using weak'))
  have equal : s.ordinate D=2 := le_antisymm oldBound (beta ▸ monotone)
  obtain ⟨i,j,unit,active,abscissa⟩ := prior equal
  simp only [ordinate,polygon,pure,hs] at equal
  simp only [polygon,pure,hs] at abscissa
  simp only [ordinate,polygon,de,ht] at beta
  obtain ⟨m,nz,last⟩ := pure_ordinary_unit_index_persists p _ _ _ q h prep dest.prep src.orderF D s.d integral offset axis total next
    equal beta i j unit active abscissa
  exact ⟨i,m,unit,nz,by simpa only [polygon,de,ht] using last⟩

/-- Either a signed ordinate-one point or a three-component point of width
at most one supplies the unit-index coefficient whenever its successor has
ordinary ordinate two. -/
theorem Step.unit_index_at_ordinary_exit {s t : BoundaryPoint p} {D : ℝ} {q : ℕ} [Fact p.Prime]
    (step : s.Step t D q) (src : s.Prepared D) (dest : t.Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (tt : t.three=false) (ht : (t.e:ℝ)=0)
    (start : (s.three=true ∧ projectedWidth (s.polygon D) ≤ 1) ∨ (s.three=false ∧ (s.e:ℝ)=1/p ∧ s.ordinate D=1))
    (beta : t.ordinate D=2) : t.HasUnitIndex D := by
  simp only [Step,tt,Bool.false_eq_true,if_false] at step
  obtain ⟨de,step⟩ := step
  have total := dest.total
  rw [de,ht] at total
  simp only [ordinate,polygon,de,ht] at beta
  simp only [HasUnitIndex,polygon,de,ht]
  rcases start with ⟨ss,width⟩|⟨ss,he,old⟩
  · rw [if_pos ss] at step
    exact off_axis_unit_index p _ _ _ _ q step src.prep dest.prep src.orderM src.orderF D s.d s.e src.rear integral src.offset
      (fun x hx => ⟨src.axis x hx,src.transverse ss x hx⟩) src.total src.slice total width beta
  · rw [if_neg (by simp [ss])] at step
    have offset := src.offset
    have before := src.total
    simp only [ordinate,polygon,he] at old
    rw [he] at total offset before beta ⊢
    exact signed_to_ordinary_unit_index p _ _ _ _ q step.mixed src.prep dest.prep src.orderM src.orderF D s.d src.rear
      integral offset src.axis before src.slice total old beta

theorem Step.degree_one_of_gamma_two {s t : BoundaryPoint p} {D : ℝ} {q : ℕ} [Fact p.Prime]
    (step : s.Step t D q) (src : s.Prepared D) (dest : t.Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (gs : s.gamma D=2) (gt : t.gamma D=2) : q=1 := by
  by_contra wrong
  have large : 1<q := by
    have raw := step
    cases tt : t.three with
    | true =>
      simp only [Step,tt,if_true] at raw
      obtain ⟨_,_,_,_,_,_,one,_⟩ := raw
      contradiction
    | false =>
      simp only [Step,tt,Bool.false_eq_true,if_false] at raw
      obtain ⟨_,data⟩ := raw
      cases ss : s.three with
      | true =>
        rw [if_pos ss] at data
        obtain ⟨_,_,P,irr,_,_,⟨eq,_⟩,_⟩ := data
        have := irr.natDegree_pos
        omega
      | false =>
        rw [if_neg (by simp [ss])] at data
        obtain ⟨_,_,P,irr,_,_,eq,_⟩ := data.mixed
        have := irr.natDegree_pos
        omega
  have drop := (step.gamma_descent src dest integral).2.2 large (by omega)
  omega

/-- At these two-boundary points an entrance into the three-boundary locus
would already force gamma one after the next step. -/
def HasControlledOrdinate (s : BoundaryPoint p) (D : ℝ) : Prop :=
  s.three=false ∧ (((s.e:ℝ)=0 ∧ (s.ordinate D=2 → s.HasUnitIndex D)) ∨ ((s.e:ℝ)=1/p ∧ s.ordinate D=1))

/-- At constant gamma two the two alternatives propagate in the pure case.
The type condition is the rational-point clause of Proposition 6.8(3). -/
theorem controlled_ordinate_next {s t u : BoundaryPoint p} {D : ℝ} {q r : ℕ} [Fact p.Prime]
    (first : s.Step t D q) (second : t.Step u D r) (src : s.Prepared D) (middle : t.Prepared D) (dest : u.Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (pure : s.equation.M=0) (gs : s.gamma D=2) (gt : t.gamma D=2) (gu : u.gamma D=2)
    (rational : s.three=false → (s.e:ℝ)=0 → t.three=false → q=1 → (t.e:ℝ)=0)
    (control : s.HasControlledOrdinate D) : t.HasControlledOrdinate D := by
  obtain ⟨ss,old⟩ := control
  have tt : t.three=false := by
    cases h : t.three with
    | false => rfl
    | true =>
      have initial : ((s.e:ℝ)=0 ∧ s.HasUnitIndex D) ∨ ((s.e:ℝ)=1/p ∧ s.ordinate D=1) := by
        rcases old with ⟨he,hc⟩|hs
        · exact Or.inl ⟨he,hc ((first.gamma_two_entry src integral ss h gs gt (Or.inl he)).2 he)⟩
        · exact Or.inr hs
      have drop := pure_gamma_two_resolves_edge first second src middle dest integral pure ss h gs gt initial
      omega
  refine ⟨tt,?_⟩
  rcases old with ⟨he,hc⟩|⟨he,beta⟩
  · have ht := rational ss he tt (first.degree_one_of_gamma_two src middle integral gs gt)
    exact Or.inl ⟨ht,first.ordinary_unit_index src middle integral pure ss tt he ht gs hc⟩
  · rcases middle.kind tt with ht|ht
    · exact Or.inl ⟨ht,first.unit_index_at_ordinary_exit src middle integral tt ht (Or.inr ⟨ss,he,beta⟩)⟩
    · right
      have line := first
      simp only [Step,tt,ss,Bool.false_eq_true,if_false] at line
      obtain ⟨de,line⟩ := line
      have next := middle.total
      rw [de] at next
      have res := mixed_point_chart_gamma p _ _ _ _ q line.mixed src.prep middle.prep src.orderM src.orderF
        D s.d s.e t.e (Or.inr he) (Or.inr ht) src.rear integral src.offset src.axis src.total src.slice next
      obtain ⟨_,row,_⟩ := res
      have same : (t.e:ℝ)=s.e := ht.trans he.symm
      change ChartRowBound p s.e t.e q (s.ordinate D) _ at row
      rw [same] at row
      have bound := row.sameProjection.1
      have cap : t.ordinate D ≤ s.ordinate D := by simpa only [ordinate,polygon,de,same] using bound
      have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
      have round : 1+⌊t.ordinate D⌋₊=2 := by
        simpa only [gamma,tt,Bool.false_eq_true,if_false,pointChartGamma,if_neg (ht.trans_ne (one_div_pos.mpr pp).ne'),ordinate] using gt
      exact ⟨ht,le_antisymm (cap.trans beta.le) ((Nat.one_le_floor_iff _).mp (by omega))⟩

/-- A constant-gamma-two entrance from an ordinary point produces a controlled
two-boundary point two steps later, even without an initial unit-index term. -/
theorem controlled_ordinate_after_entry {s t u : BoundaryPoint p} {D : ℝ} {q r : ℕ} [Fact p.Prime]
    (first : s.Step t D q) (second : t.Step u D r) (src : s.Prepared D) (middle : t.Prepared D)
    (dest : u.Prepared D) (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (ss : s.three=false) (tt : t.three=true) (gs : s.gamma D=2) (gt : t.gamma D=2) (gu : u.gamma D=2)
    (initial : (s.e:ℝ)=0 ∨ s.ordinate D=1) : u.HasControlledOrdinate D := by
  obtain ⟨a,b,eq⟩ := first.gamma_two_unit_edge src integral ss tt gs gt initial
  have width : projectedWidth (t.polygon D)=1 := by rw [eq,projectedWidth_unitCorner]
  obtain ⟨uu,_,exit⟩ := gamma_two_exit first second src middle dest integral ss tt gs gt gu initial
  refine ⟨uu,?_⟩
  rcases exit with ⟨he,_⟩|signed
  · exact Or.inl ⟨he,second.unit_index_at_ordinary_exit middle dest integral uu he (Or.inl ⟨tt,width.le⟩)⟩
  · exact Or.inr signed

end Resolution.ArtinSchreier.BoundaryPoint
