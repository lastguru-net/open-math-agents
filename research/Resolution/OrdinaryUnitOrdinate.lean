import research.Resolution.TwoBoundaryAbscissa
import research.Resolution.BoundarySequenceArcDiagram

/-! A residue extension on the ordinary unit-ordinate plateau forces an
integral abscissa. Otherwise every sufficiently late point is rational and
the blowup sequence has a compatible formal arc. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem unit_row {q l n : ℕ} (ext : 1<q) (row : ChartRowEstimate p 0 0 q 1 1 l n) : l=1 := by
  obtain ⟨lp,top,weak,decay,_⟩ := row
  have pos : (0:ℝ)<l := by exact_mod_cast lp
  simp only [mul_zero,sub_zero,zero_add,mul_one] at top weak decay
  have ge : l ≤ n := by exact_mod_cast (show (l:ℝ) ≤ n by simpa using (le_div_iff₀ pos).mp top)
  have le : n ≤ l := by exact_mod_cast weak
  have eq : n=l := le_antisymm le ge
  subst n
  have cap : q*(l-1)+1 ≤ l := by exact_mod_cast decay lp
  have lower := Nat.mul_le_mul_right (l-1) (show 2 ≤ q by omega)
  omega

/-- At consecutive ordinary two-component points of left ordinate one,
a nontrivial residue extension forces the next abscissa to be integral.
The surviving row has denominator one and integral transverse numerator. -/
theorem Step.integer_abscissa_of_extension {s t : BoundaryPoint p} {D : ℝ} {q : ℕ}
    (h : s.Step t D q) (ss : s.three=false) (tt : t.three=false) (src : s.Prepared D) (dst : t.Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (e : (s.e:ℝ)=0) (e' : (t.e:ℝ)=0)
    (beta : s.leftOrdinate D=1) (beta' : t.leftOrdinate D=1) (ext : 1<q) :
    ∃ z : ℤ, t.abscissa D=z := by
  simp only [Step,tt,ss,Bool.false_eq_true,if_false] at h
  obtain ⟨offset,chart⟩ := h
  obtain ⟨g,f,lin,con,all⟩ := general_point_chart_coefficients p s.equation.M s.equation.F src.prep
    src.orderM src.orderF D s.d s.e src.rear integral src.offset src.axis src.total src.slice t.e
  obtain ⟨P,irr,deg,z,smaller,actual⟩ := chart.mixed.realizes_coefficients g f lin con
    (fun z => polyhedron_subset_of_prepared p _ _ z dst.prep)
  have next := dst.total
  rw [offset] at next
  have lower := section_bddBelow_of_total D (D+s.d+s.e-1) t.e (s.sumMinimum D-1) next
  obtain ⟨left,i,m,l,n,_,_,coord,row,_⟩ := all P irr z smaller (by simpa only [actual,sumMinimum,polygon] using lower)
  have ident : t.abscissa D=s.sumMinimum D-1 := by simpa only [abscissa,polygon,offset,actual,sumMinimum] using left.csInf_eq
  have est : ChartRowEstimate p 0 0 q 1 1 l n := by
    have normalized : ChartRowEstimate p (s.e:ℝ) (t.e:ℝ) P.natDegree (s.leftOrdinate D) (t.leftOrdinate D) l n := by
      simpa only [actual,leftOrdinate,polygon,abscissa,offset] using row
    simpa only [deg,e,e',beta,beta'] using normalized
  rw [unit_row ext est,Nat.cast_one,div_one] at coord
  obtain ⟨h,hh⟩ := dst.offset
  rw [e',add_zero] at hh
  refine ⟨(m:ℤ)-h,?_⟩
  rw [ident]
  change ((m:ℝ)-p*(D+s.d+s.e-1))=s.sumMinimum D-1 at coord
  rw [← offset,hh] at coord
  simpa using coord.symm

/-- On an infinite two-component gamma-one sequence the stable abscissa
is an integer, or all sufficiently late point blowups have residue degree
one and there is a compatible arc through every chart, including the prefix. -/
theorem two_boundary_gamma_one_integer_or_arc (s : ℕ → BoundaryPoint p) (D : ℝ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (two : ∀ i, (s i).three=false) (one : ∀ i, (s i).gamma D=1) (integral : ∃ N : ℕ, (p:ℝ)*D=N) :
    ∃ j, (∀ i ≥ j, (s i).abscissa D=(s j).abscissa D ∧ ((s i).e:ℝ)=0 ∧ (s i).leftOrdinate D=1) ∧
      ((∃ z : ℤ, (s j).abscissa D=z) ∨ (∀ i ≥ j, q i=1) ∧ HasBoundaryArcDiagram s (s j).equation.K) := by
  obtain ⟨j,frozen⟩ := two_boundary_gamma_one_plateau s D q step prep two one integral
  refine ⟨j,frozen,?_⟩
  by_cases integer : ∃ z : ℤ, (s j).abscissa D=z
  · exact Or.inl integer
  right
  have ordinary (i) : (s i).equation.Step (s (i+1)).equation (q i) := by
    have data := step i
    simp only [Step,two,Bool.false_eq_true,if_false] at data
    exact data.2
  have degree (i) (ge : j ≤ i) : q i=1 := by
    obtain ⟨_,_,P,irr,_,_,eq,_⟩ := (ordinary i).mixed
    have pos := irr.natDegree_pos
    by_contra diff
    obtain ⟨_,e,b⟩ := frozen i ge
    obtain ⟨a,e',b'⟩ := frozen (i+1) (by omega)
    obtain ⟨z,hz⟩ := (step i).integer_abscissa_of_extension (two _) (two _) (prep _) (prep _) integral e e' b b' (by omega)
    exact integer ⟨z,a.symm.trans hz⟩
  refine ⟨degree,boundary_arc_diagram_of_tail s D q step j (fun n _ => two n) ?_⟩
  let eqs (i : ℕ) := (s (j+i)).equation
  let deg (i : ℕ) := q (j+i)
  have line (i) : (eqs i).Step (eqs (i+1)) (deg i) := ordinary (j+i)
  exact point_sequence_arc_diagram eqs deg line 0 (point_equation_arc_of_degree_one eqs deg line 0 (fun i _ => degree _ (by omega)))

end Resolution.ArtinSchreier.BoundaryPoint
