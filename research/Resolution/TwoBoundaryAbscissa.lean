import research.Resolution.BoundaryPointSequence
import research.Resolution.ProjectedOrdinateLattice

/-! The abscissa in a sequence of prepared two-component point charts at
gamma one. It strictly decreases at every signed source. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
open MvPowerSeries
variable {p : ℕ}

def abscissa (s : BoundaryPoint p) (D : ℝ) : ℝ := sInf (Prod.fst '' s.polygon D)
def leftOrdinate (s : BoundaryPoint p) (D : ℝ) : ℝ := sInf (faceOrdinates (s.polygon D) (s.abscissa D))
def sumMinimum (s : BoundaryPoint p) (D : ℝ) : ℝ := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' s.polygon D)

theorem Prepared.left_vertex {s : BoundaryPoint p} {D : ℝ} (prep : s.Prepared D) :
    0 ≤ s.abscissa D ∧ (s.abscissa D,s.leftOrdinate D) ∈ s.polygon D := by
  obtain ⟨x,hx,front,_,first,last⟩ := projected_vertical_vertex p _ _ D s.d s.e prep.axis prep.total prep.slice
  have pos := div_nonneg (sub_nonneg.mpr (prep.axis x hx)) (sub_pos.mpr front).le
  have val : s.leftOrdinate D=(x 2-s.e)/(D-x 0) := last.csInf_eq
  exact ⟨pos.trans_eq first,by rw [val]; exact last.1⟩

theorem Prepared.sumMinimum_le {s : BoundaryPoint p} {D : ℝ} (prep : s.Prepared D) :
    s.sumMinimum D ≤ s.abscissa D+s.leftOrdinate D := by
  unfold sumMinimum
  apply csInf_le _ (Set.mem_image_of_mem (fun u : ℝ × ℝ => u.1+u.2) prep.left_vertex.2)
  refine ⟨1,?_⟩
  rintro _ ⟨u,⟨x,hx,front,left,right⟩,rfl⟩
  have gap := sub_pos.mpr front
  have numer := prep.total x hx
  have sum : 1 ≤ (x 1-s.d)/(D-x 0)+(x 2-s.e)/(D-x 0) := by
    rw [← add_div]
    exact (le_div_iff₀ gap).mpr (by linarith)
  exact sum.trans (add_le_add left right)

theorem Step.two_abscissa [Fact p.Prime] {s t : BoundaryPoint p} {D : ℝ} {q : ℕ}
    (h : s.Step t D q) (ss : s.three=false) (tt : t.three=false) (src : s.Prepared D) (dst : t.Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) : t.abscissa D=s.sumMinimum D-1 := by
  simp only [Step,tt,ss,Bool.false_eq_true,if_false] at h
  obtain ⟨offset,chart⟩ := h
  have next := dst.total
  rw [offset] at next
  obtain ⟨left,_⟩ := mixed_point_chart_gamma p _ _ _ _ q chart.mixed src.prep dst.prep src.orderM src.orderF
    D s.d s.e t.e (src.kind ss) (dst.kind tt) src.rear integral src.offset src.axis src.total src.slice next
  simpa only [abscissa,polygon,offset,sumMinimum] using left.csInf_eq

theorem Prepared.first_offset_integral [Fact p.Prime] {s : BoundaryPoint p} {D : ℝ} (prep : s.Prepared D)
    (ss : s.three=false) : ∃ z : ℤ, (p:ℝ)*s.d=z := by
  have pp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨h,hh⟩ := prep.offset
  rcases prep.kind ss with he|he
  · exact ⟨h,by simpa only [he,add_zero] using hh⟩
  · refine ⟨h-1,?_⟩
    rw [mul_add,he,mul_one_div_cancel pp] at hh
    push_cast
    linarith

private theorem Prepared.two_grid [Fact p.Prime] {s : BoundaryPoint p} {D : ℝ} (prep : s.Prepared D)
    (ss : s.three=false) {N : ℕ} (int : (p:ℝ)*D=N) :
    ∃ z : ℤ, (((p*N).factorial:ℕ):ℝ)*s.abscissa D=z := by
  exact projected_abscissa_lattice p (Fact.out : p.Prime).one_lt N _ _ D s.d s.e ⟨N,le_rfl,int⟩ (prep.first_offset_integral ss) prep.axis prep.total prep.slice

theorem gamma_one_ordinate {s : BoundaryPoint p} {D : ℝ} (ss : s.three=false) (gammaOne : s.gamma D=1) :
    s.leftOrdinate D ≤ 1 ∧ (s.leftOrdinate D=1 → (s.e:ℝ)=0) := by
  change (if s.three then _ else pointChartGamma s.e (s.leftOrdinate D))=1 at gammaOne
  rw [if_neg (by simp [ss])] at gammaOne
  by_cases zero : (s.e:ℝ)=0
  · simp only [pointChartGamma,zero,ite_true] at gammaOne
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast (show ⌈s.leftOrdinate D⌉₊ ≤ 1 by omega)),fun _ => zero⟩
  · simp only [pointChartGamma,if_neg zero] at gammaOne
    have fl : ⌊s.leftOrdinate D⌋₊=0 := by omega
    have bound := Nat.lt_floor_add_one (s.leftOrdinate D)
    rw [fl,Nat.cast_zero,zero_add] at bound
    exact ⟨bound.le,fun h => False.elim (bound.ne h)⟩

/-- At fixed primary data and gamma one, an infinite sequence of point
blowups on the two-component locus must eventually have constant abscissa,
ordinary projection, and left ordinate exactly one. This includes mixed
covers and arbitrary finite residue extensions. -/
theorem two_boundary_gamma_one_plateau [Fact p.Prime] (s : ℕ → BoundaryPoint p) (D : ℝ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (two : ∀ i, (s i).three=false) (one : ∀ i, (s i).gamma D=1) (integral : ∃ N : ℕ, (p:ℝ)*D=N) :
    ∃ j, ∀ i ≥ j, (s i).abscissa D=(s j).abscissa D ∧ ((s i).e:ℝ)=0 ∧ (s i).leftOrdinate D=1 := by
  obtain ⟨N,hn⟩ := integral
  have bound (i) := gamma_one_ordinate (two i) (one i)
  have changeA (i) := (step i).two_abscissa (two i) (two (i+1)) (prep i) (prep (i+1)) ⟨N,hn⟩
  have decrease (i) : (s (i+1)).abscissa D ≤ (s i).abscissa D+(s i).leftOrdinate D-1 := by
    rw [changeA i]
    exact sub_le_sub_right (prep i).sumMinimum_le 1
  obtain ⟨j,frozen⟩ := discrete_ordinate_stabilizes (fun i => (s i).abscissa D) (p*N).factorial (Nat.factorial_pos _)
    (fun i => (prep i).two_grid (two i) hn) (fun i => (prep i).left_vertex.1)
    (fun i => by have h := decrease i; linarith [(bound i).1])
  refine ⟨j,fun i ge => ?_⟩
  have same := (frozen (i+1) (by omega)).trans (frozen i ge).symm
  have beta : (s i).leftOrdinate D=1 := by have h := decrease i; linarith [(bound i).1]
  exact ⟨frozen i ge,(bound i).2 beta,beta⟩

end Resolution.ArtinSchreier.BoundaryPoint
