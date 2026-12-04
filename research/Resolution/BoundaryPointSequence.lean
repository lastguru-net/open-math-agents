import research.Resolution.OffAxisBoundaryPoint
import research.Resolution.SignedThirdChart
import research.Resolution.BoundaryCornerWidth
import research.Resolution.BoundaryCornerTermination
import research.Resolution.SwitchingPointSequence

/-! Quadratic sequences of prepared covers in the two affine charts of the
exceptional line. The rational projection abscissa is fixed along the sequence. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable

/-- An equation with its transverse projection offsets and boundary type.
At a three-component point gamma is computed from width. At a two-component
point the height selects the ordinary or signed projection. -/
structure BoundaryPoint.{u} (p : ℕ) where
  equation : PointEquation.{u} p
  d : ℚ
  e : ℚ
  three : Bool

namespace BoundaryPoint
variable {p : ℕ}

def polygon (s : BoundaryPoint p) (D : ℝ) :=
  projectedRegion (polyhedron p s.equation.M s.equation.F) D s.d s.e

def gamma (s : BoundaryPoint p) (D : ℝ) : ℕ :=
  if s.three then 1+⌊projectedWidth (s.polygon D)⌋₊
  else pointChartGamma s.e (sInf (faceOrdinates (s.polygon D) (sInf (Prod.fst '' s.polygon D))))

/-- Local hypotheses for a sequence preserving the primary data of the projection. -/
structure Prepared (s : BoundaryPoint p) (D : ℝ) : Prop where
  prep : IsPolyhedronPrepared p s.equation.M s.equation.F
  orderM : ((p-1:ℕ):ℕ∞) ≤ s.equation.M.order
  orderF : (p:ℕ∞) ≤ s.equation.F.order
  rear : ∀ u, coeff u s.equation.M ≠ 0 → D ≤ exponentPoint (p-1) u 0
  offset : ∃ h : ℤ, (p:ℝ)*((s.d:ℝ)+s.e)=h
  axis : ∀ x ∈ polyhedron p s.equation.M s.equation.F, (s.d:ℝ) ≤ x 1
  total : ∀ x ∈ polyhedron p s.equation.M s.equation.F, D+s.d+s.e ≤ x 0+x 1+x 2
  slice : ∃ x ∈ polyhedron p s.equation.M s.equation.F, x 0<D
  transverse : s.three=true → ∀ x ∈ polyhedron p s.equation.M s.equation.F, (s.e:ℝ) ≤ x 2
  kind : s.three=false → (s.e:ℝ)=0 ∨ (s.e:ℝ)=1/(p:ℝ)

/-- The coordinate corner uses its actual strict transform over the same field.
The finite chart permits a translated equation and an extended residue field. -/
def Step (s t : BoundaryPoint p) (D : ℝ) (q : ℕ) : Prop :=
  if t.three then
    ∃ c : BoundaryChart, (s.three=false → c=.third) ∧ ((t.d:ℝ),(t.e:ℝ))=c.offsets D (s.d,s.e) ∧
      ∃ M' F' : MvPowerSeries (Fin 3) s.equation.K, t.equation=s.equation.withCoefficients M' F' ∧ q=1 ∧
        subst (chartVariable c.otherIndices c.exceptionalIndex) s.equation.M=X c.exceptionalIndex^(p-1)*M' ∧
        subst (chartVariable c.otherIndices c.exceptionalIndex) s.equation.F=X c.exceptionalIndex^p*F'
  else (t.d:ℝ)=D+s.d+s.e-1 ∧
    if s.three then IsMixedPointOver p s.equation.M s.equation.F t.equation.M t.equation.F
      (fun P => P.natDegree=q ∧ ¬ P ∣ Polynomial.X)
    else s.equation.Step t.equation q

theorem Step.corner_region {s t : BoundaryPoint p} {D : ℝ} {q : ℕ} (h : s.Step t D q) [Fact p.Prime]
    (source : s.Prepared D) (ss : s.three=true) (tt : t.three=true) :
    ∃ c : BoundaryChart, t.polygon D=c.region (s.polygon D) := by
  rw [Step,if_pos tt] at h
  obtain ⟨c,_,offset,m,f,id,_,lin,con⟩ := h
  refine ⟨c,?_⟩
  have law := c.region_of_strict_transform p (Fact.out : p.Prime).one_lt _ _ _ _ D ((s.d:ℝ),(s.e:ℝ))
    lin con (fun x hx => ⟨source.axis x hx,source.transverse ss x hx,source.total x hx⟩)
  rw [← offset] at law
  have poly := congrArg (fun u : PointEquation p => polyhedron p u.M u.F) id
  change polyhedron p t.equation.M t.equation.F=polyhedron p m f at poly
  simpa only [polygon,poly] using law

/-- Gamma is nonincreasing at all four transitions. Entering the three-boundary
locus strictly decreases any gamma above two. A nontrivial residue extension
also forces strict descent above one. -/
theorem Step.gamma_descent {s t : BoundaryPoint p} {D : ℝ} {q : ℕ} [Fact p.Prime]
    (h : s.Step t D q) (source : s.Prepared D) (dest : t.Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) :
    t.gamma D ≤ s.gamma D ∧ (s.three=false → t.three=true → 2<s.gamma D → t.gamma D<s.gamma D) ∧
      (1<q → 1<s.gamma D → t.gamma D<s.gamma D) := by
  have hp := (Fact.out : p.Prime).one_lt
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  cases tt : t.three with
  | false =>
    rw [Step,if_neg (by simp [tt])] at h
    obtain ⟨offset,h⟩ := h
    have next := dest.total
    rw [offset] at next
    cases ss : s.three with
    | false =>
      rw [if_neg (by simp [ss])] at h
      have res := mixed_point_chart_gamma p _ _ _ _ q h.mixed source.prep dest.prep source.orderM source.orderF
        D s.d s.e t.e (source.kind ss) (dest.kind tt) source.rear integral source.offset source.axis source.total source.slice next
      obtain ⟨_,_,le,drop⟩ := res
      simp only [gamma,ss,tt,Bool.false_eq_true,if_false,polygon,offset]
      exact ⟨le,by simp,drop⟩
    | true =>
      rw [if_pos ss] at h
      have axis := dest.axis
      rw [offset] at axis
      have positive : 0 ≤ (t.e:ℝ) := by
        rcases dest.kind tt with eq|eq
        · exact eq.ge
        · rw [eq]; exact (one_div_pos.mpr pp).le
      have res := off_axis_boundary_point_gamma p _ _ _ _ q h source.prep dest.prep source.orderM source.orderF
        D s.d s.e t.e positive source.rear integral source.offset (fun x hx => ⟨source.axis x hx,source.transverse ss x hx⟩)
        source.total source.slice axis next
      obtain ⟨_,le,drop⟩ := res
      simp only [gamma,ss,tt,Bool.false_eq_true,if_false,if_true,polygon,offset]
      refine ⟨le,by simp,fun ext large => drop ?_ ext⟩
      exact (Nat.one_le_floor_iff _).mp (by omega)
  | true =>
    have data := h
    rw [Step,if_pos tt] at data
    obtain ⟨c,entry,offset,m,f,id,rfl,lin,con⟩ := data
    cases ss : s.three with
    | true =>
      obtain ⟨a,law⟩ := h.corner_region source ss tt
      have bounds := fun x hx => And.intro (source.axis x hx) (source.transverse ss x hx)
      obtain ⟨v,hv,least⟩ := projected_sum_witness p _ _ D s.d s.e bounds source.slice
      have le := a.width_le (s.polygon D) (fun u hu => projectedRegion_nonnegative bounds hu) v hv least
      simpa [gamma,ss,tt,law] using (Nat.floor_mono le)
    | false =>
      obtain rfl := entry ss
      have de : (t.d:ℝ)=s.d := congrArg Prod.fst offset
      have newE : (t.e:ℝ)=D+s.d+s.e-1 := congrArg Prod.snd offset
      have poly := congrArg (fun u : PointEquation p => polyhedron p u.M u.F) id
      change polyhedron p t.equation.M t.equation.F=polyhedron p m f at poly
      simp only [gamma,ss,tt,Bool.false_eq_true,if_false,if_true,polygon,poly,de,newE]
      rcases source.kind ss with he|he
      · have bounds (x) (hx : x ∈ polyhedron p s.equation.M s.equation.F) :
            (s.d:ℝ) ≤ x 1 ∧ (s.e:ℝ) ≤ x 2 ∧ D+s.d+s.e ≤ x 0+x 1+x 2 :=
          ⟨source.axis x hx,he ▸ (hx (Set.Ici 0) (convex_Ici _) (fun _ _ h h₀ => h₀.trans h) (fun u _ j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun u _ j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) 2),source.total x hx⟩
        obtain ⟨_,_,le,equal⟩ := two_boundary_third_chart p hp _ _ _ _ D s.d s.e lin con bounds source.slice
        simp only [pointChartGamma,he,if_true] at le equal ⊢
        exact ⟨le,fun _ _ high => lt_of_not_ge (fun ge => by have := (equal (by omega) ge).1; omega),by omega⟩
      · have bounds (x) (hx : x ∈ polyhedron p s.equation.M s.equation.F) :
            (s.d:ℝ) ≤ x 1 ∧ D+s.d+1/p ≤ x 0+x 1+x 2 := ⟨source.axis x hx,by simpa only [he] using source.total x hx⟩
        obtain ⟨_,_,_,_,_,le,equal⟩ := signed_two_boundary_third_chart_of_front p hp _ _ _ _ D s.d lin con integral
          (fun a h small => False.elim (not_lt_of_ge (source.rear a h.prop) small)) bounds source.slice
        simp only [pointChartGamma,he,if_neg (one_div_pos.mpr pp).ne']
        exact ⟨le,fun _ _ high => lt_of_not_ge (fun ge => by have := (equal (by omega) ge).1; omega),by omega⟩

/-- If all successive centers remain on three components, some later projected
polygon has width zero. Its proof uses the lattice of the first polygon in
this tail, independently of the order of subsequent coordinate corners. -/
theorem corner_tail_reaches_one [Fact p.Prime] (s : ℕ → BoundaryPoint p) (D : ℚ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (j : ℕ) (corner : ∀ i ≥ j, (s i).three=true) : ∃ i ≥ j, (s i).gamma D=1 := by
  classical
  let P := fun n => (s (j+n)).polygon D
  obtain ⟨L,ne,N,npos,h,initial⟩ := projected_lattice_support p (s j).equation.M (s j).equation.F D (s j).d (s j).e
    (fun x hx => ⟨(prep j).axis x hx,(prep j).transverse (corner j le_rfl) x hx⟩) (prep j).slice
  let : Nonempty L := ne.to_subtype
  have move (n : ℕ) : ∃ c : BoundaryChart, P (n+1)=c.region (P n) :=
    (step (j+n)).corner_region (prep _) (corner _ (by omega)) (corner _ (by omega))
  choose c hc using move
  let n := boundaryCornerGap h
  obtain ⟨_,width⟩ := corner_region_termination h 0 (1/(N:ℝ)) (by positivity) c P initial n le_rfl (fun i _ => hc i)
  exact ⟨j+n,by omega,by simp only [gamma,corner (j+n) (by omega),if_true,← show P n=(s (j+n)).polygon D from rfl,width,Nat.floor_zero,add_zero]⟩

/-- For arbitrary transitions on the exceptional line, either the integer
invariant eventually stays at most two, or a tail of the actual equations
has a compatible formal arc over one finite-stage residue field. -/
theorem gamma_le_two_or_arc_tail [Fact p.Prime] (s : ℕ → BoundaryPoint p) (D : ℚ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*(D:ℝ)=N) :
    (∃ j, ∀ i ≥ j, (s i).gamma D ≤ 2) ∨ ∃ j,
      (∀ i ≥ j, (s i).three=false ∧ q i=1) ∧
        HasPointArcDiagram (fun n => (s (j+n)).equation) (s j).equation.K := by
  classical
  let γ := fun i => (s i).gamma D
  have along (i) := (step i).gamma_descent (prep i) (prep (i+1)) integral
  have nonempty : ∃ m, m ∈ Set.range γ := ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec nonempty
  have frozen (i) (ji : j ≤ i) : γ i=γ j :=
    le_antisymm (antitone_nat_of_succ_le (fun n => (along n).1) ji) (hj ▸ Nat.find_min' nonempty ⟨i,rfl⟩)
  by_cases small : γ j ≤ 2
  · exact Or.inl ⟨j,fun i hi => (frozen i hi).trans_le small⟩
  right
  have high (i) (ji : j ≤ i) : 2<γ i := by rw [frozen i ji]; omega
  have exitPoint : ∃ m ≥ j, (s m).three=false := by
    by_contra! h
    obtain ⟨i,ji,one⟩ := corner_tail_reaches_one s D q step prep j (fun n hn => by simpa using h n hn)
    exact (by have := high i ji; change γ i=1 at one; omega)
  obtain ⟨m,jm,off⟩ := exitPoint
  have outside (n : ℕ) : (s (m+n)).three=false := by
    induction n with
    | zero => exact off
    | succ n ih =>
      cases h : (s (m+(n+1))).three with
      | false => rfl
      | true =>
        have drop := (along (m+n)).2.1 ih h (high _ (by omega))
        change γ (m+n+1)<γ (m+n) at drop
        rw [frozen _ (by omega),frozen (m+n) (by omega)] at drop
        omega
  let eqs := fun n => (s (m+n)).equation
  let deg := fun n => q (m+n)
  have line (n : ℕ) : (eqs n).Step (eqs (n+1)) (deg n) := by
    have data := step (m+n)
    simp only [Step,show (s (m+n+1)).three=false from outside (n+1),outside n,Bool.false_eq_true,if_false] at data
    exact data.2
  have degree (n : ℕ) : deg n=1 := by
    obtain ⟨_,_,P,irr,_,_,eq,_⟩ := (line n).mixed
    have pos := irr.natDegree_pos
    by_contra wrong
    have ext : 1<deg n := by omega
    have drop := (along (m+n)).2.2 ext (by have := high (m+n) (by omega); change 1<γ (m+n); omega)
    change γ (m+n+1)<γ (m+n) at drop
    rw [frozen _ (by omega),frozen (m+n) (by omega)] at drop
    omega
  refine ⟨m,?_,point_sequence_arc_diagram eqs deg line 0 (point_equation_arc_of_degree_one eqs deg line 0 (fun n _ => degree n))⟩
  intro i mi
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le mi
  exact ⟨outside n,degree n⟩

end BoundaryPoint
end Resolution.ArtinSchreier
