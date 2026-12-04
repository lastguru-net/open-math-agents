import research.Resolution.TwoBoundaryAbscissa
import research.Resolution.BoundarySequenceArcDiagram

/-! A residue extension on the ordinary unit-ordinate plateau forces an
integral abscissa. Otherwise every sufficiently late point is rational and
the blowup sequence has a compatible formal arc. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime]

/-- The nonrational unit-ordinate transition forces the numerator pD to
be one modulo p, and similarly fixes the residue of the first chart
coordinate at the target. -/
theorem Step.ordinary_extension_congruences {s t : BoundaryPoint p} {D : ℝ} {q : ℕ}
    (h : s.Step t D q) (ss : s.three=false) (tt : t.three=false) (src : s.Prepared D) (dst : t.Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (e : (s.e:ℝ)=0) (e' : (t.e:ℝ)=0)
    (beta : s.leftOrdinate D=1) (beta' : t.leftOrdinate D=1) (ext : 1<q) :
    ∃ a b : ℕ, (p:ℝ)*D=p*a+1 ∧ t.abscissa D+p*t.d=p*b := by
  simp only [Step,tt,ss,Bool.false_eq_true,if_false] at h
  obtain ⟨offset,chart⟩ := h
  obtain ⟨g,f,lin,con,all⟩ := general_point_chart_coefficients_and_congruences p s.equation.M s.equation.F src.prep
    src.orderM src.orderF D s.d s.e src.rear integral src.offset src.axis src.total src.slice t.e
  obtain ⟨P,irr,deg,z,smaller,actual⟩ := chart.mixed.realizes_coefficients g f lin con
    (fun z => polyhedron_subset_of_prepared p _ _ z dst.prep)
  have next := dst.total
  rw [offset] at next
  have lower := section_bddBelow_of_total D (D+s.d+s.e-1) t.e (s.sumMinimum D-1) next
  obtain ⟨left,_,residues⟩ := all P irr z smaller (by simpa only [actual,sumMinimum,polygon] using lower)
  have ident : t.abscissa D=s.sumMinimum D-1 := by simpa only [abscissa,polygon,offset,actual,sumMinimum] using left.csInf_eq
  have congruences : UnitOrdinateCongruences p q D t.d s.e t.e (s.sumMinimum D-1) (s.leftOrdinate D) (t.leftOrdinate D) := by
    simpa only [deg,actual,offset,sumMinimum,leftOrdinate,abscissa,polygon] using residues
  rw [ident]
  exact congruences ext e e' beta beta'

/-- At consecutive ordinary two-component points of left ordinate one,
a nontrivial residue extension forces the next abscissa to be integral.
The surviving row has denominator one and integral transverse numerator. -/
theorem Step.integer_abscissa_of_extension {s t : BoundaryPoint p} {D : ℝ} {q : ℕ}
    (h : s.Step t D q) (ss : s.three=false) (tt : t.three=false) (src : s.Prepared D) (dst : t.Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (e : (s.e:ℝ)=0) (e' : (t.e:ℝ)=0)
    (beta : s.leftOrdinate D=1) (beta' : t.leftOrdinate D=1) (ext : 1<q) :
    ∃ z : ℤ, t.abscissa D=z := by
  obtain ⟨_,b,_,h⟩ := h.ordinary_extension_congruences ss tt src dst integral e e' beta beta' ext
  obtain ⟨v,hv⟩ := dst.offset
  rw [e',add_zero] at hv
  refine ⟨(p:ℤ)*b-v,?_⟩
  push_cast
  linarith only [h,hv]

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
