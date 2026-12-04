import research.Resolution.ConsecutiveThirdCharts
import research.Resolution.ProjectedVerticalVertex
import research.Resolution.SignedThirdChart
import research.Resolution.BoundaryCornerPolygon

/-! The polygon at equality in the two cases of Cossart–Piltant Lemma 6.15.
A single bounded edge connects the two coordinate minima. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable

/-- Perspective projection below a fixed abscissa, followed by upper closure,
preserves convexity. -/
theorem convex_projectedRegion {K : Set (Fin 3 → ℝ)} (cv : Convex ℝ K) (D d e : ℝ) :
    Convex ℝ (projectedRegion K D d e) := by
  rintro u ⟨x,hx,sx,x₁,x₂⟩ v ⟨y,hy,sy,y₁,y₂⟩ a b ha hb hab
  let r := a/(D-x 0)
  let s := b/(D-y 0)
  have dx := sub_pos.mpr sx
  have dy := sub_pos.mpr sy
  have hr : 0 ≤ r := div_nonneg ha dx.le
  have hs : 0 ≤ s := div_nonneg hb dy.le
  have rx : r*(D-x 0)=a := div_mul_cancel₀ _ dx.ne'
  have sy' : s*(D-y 0)=b := div_mul_cancel₀ _ dy.ne'
  have pos : 0 < r+s := by
    by_contra! h
    obtain rr : r=0 := by linarith
    obtain ss : s=0 := by linarith
    rw [rr,zero_mul] at rx
    rw [ss,zero_mul] at sy'
    linarith
  let z := (r/(r+s)) • x+(s/(r+s)) • y
  have zm : z ∈ K := cv hx hy (div_nonneg hr pos.le) (div_nonneg hs pos.le) (by rw [← add_div,div_self pos.ne'])
  have scale (i : Fin 3) : (r+s)*z i=r*x i+s*y i := by
    change (r+s)*(r/(r+s)*x i+s/(r+s)*y i)=_
    field_simp [pos.ne']
  have gap : (D-z 0)*(r+s)=1 := by linarith only [scale 0,rx,sy',hab]
  have front : z 0 < D := sub_pos.mp (pos_of_mul_pos_left (gap ▸ zero_lt_one) pos.le)
  have val (i : Fin 3) (off : ℝ) :
      (z i-off)/(D-z 0)=a*((x i-off)/(D-x 0))+b*((y i-off)/(D-y 0)) := by
    have rhs : a*((x i-off)/(D-x 0))+b*((y i-off)/(D-y 0))=r*(x i-off)+s*(y i-off) := by
      dsimp [r,s]; ring
    rw [rhs]
    apply (div_eq_iff (sub_pos.mpr front).ne').mpr
    calc z i-off = ((r+s)*z i-(r+s)*off)*(D-z 0) := by rw [← mul_sub]; linear_combination -(z i-off)*gap
         _ = _ := by rw [scale]; ring
  exact ⟨z,zm,front,(val 1 d).trans_le (add_le_add (mul_le_mul_of_nonneg_left x₁ ha) (mul_le_mul_of_nonneg_left y₁ hb)),
    (val 2 e).trans_le (add_le_add (mul_le_mul_of_nonneg_left x₂ ha) (mul_le_mul_of_nonneg_left y₂ hb))⟩

/-- A translated quadrant with its unit triangle cut off. -/
def unitCornerRegion (a b : ℝ) : Set (ℝ × ℝ) := {u | a ≤ u.1 ∧ b ≤ u.2 ∧ a+b+1 ≤ u.1+u.2}

private theorem unitCornerRegion_of_endpoints {p : ℕ} {k : Type*} [Field k]
    (M F : MvPowerSeries (Fin 3) k) (D d e a b : ℝ)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2) :
    let Q := projectedRegion (polyhedron p M F) D d e
    sInf (Prod.fst '' Q)=a → sInf (Prod.snd '' Q)=b →
    sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)=a+b+1 →
    (a,b+1) ∈ Q → (a+1,b) ∈ Q → Q=unitCornerRegion a b := by
  intro Q first second sum top right
  have cv : Convex ℝ (polyhedron p M F) := fun x hx y hy i j hi hj h C cv up lin con =>
    cv (hx C cv up lin con) (hy C cv up lin con) hi hj h
  have upper : IsUpperSet Q := by
    rintro u v le ⟨x,hx,lt,h₁,h₂⟩
    exact ⟨x,hx,lt,h₁.trans le.1,h₂.trans le.2⟩
  have nn (u) (hu : u ∈ Q) := projectedRegion_nonnegative bounds hu
  ext u
  constructor
  · intro hu
    have lower (f : ℝ × ℝ → ℝ) (h : ∀ v ∈ Q, 0 ≤ f v) : sInf (f '' Q) ≤ f u :=
      csInf_le ⟨0,by rintro _ ⟨v,hv,rfl⟩; exact h v hv⟩ ⟨u,hu,rfl⟩
    exact ⟨first ▸ lower _ (fun v hv => (nn v hv).1),second ▸ lower _ (fun v hv => (nn v hv).2),
      sum ▸ lower _ (fun v hv => add_nonneg (nn v hv).1 (nn v hv).2)⟩
  · rintro ⟨h₁,h₂,h₃⟩
    by_cases beyond : a+1 ≤ u.1
    · exact upper (show (a+1,b) ≤ u from ⟨beyond,h₂⟩) right
    let t := u.1-a
    have tpos : 0 ≤ t := sub_nonneg.mpr h₁
    have tsmall : 0 ≤ 1-t := by dsimp [t]; linarith
    have seg := convex_projectedRegion cv D d e top right tsmall tpos (by ring)
    apply upper _ seg
    constructor
    · change (1-t)*a+t*(a+1) ≤ u.1; dsimp [t]; linarith
    · change (1-t)*(b+1)+t*b ≤ u.2; dsimp [t]; linarith

/-- Equality in the ordinary two-boundary chart gives a unit edge of slope
minus one in the transformed polygon. -/
theorem ordinary_gamma_two_polygon {k : Type*} [Field k] (p : ℕ) (hp : 1<p)
    (M F M' F' : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (lin : subst (chartVariable {0,1} 2) M = X 2^(p-1)*M')
    (con : subst (chartVariable {0,1} 2) F = X 2^p*F')
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2 ∧ D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D) :
    let P := projectedRegion (polyhedron p M F) D d e
    let Q := projectedRegion (polyhedron p M' F') D d (D+d+e-1)
    let A := sInf (Prod.fst '' P)
    max 1 ⌈sInf (faceOrdinates P A)⌉₊=2 → 1+⌊projectedWidth Q⌋₊=2 → Q=unitCornerRegion A A := by
  intro P Q A old new
  obtain ⟨first,second,_,sum,ordinate,next,slice'⟩ := third_chart_gamma_two_geometry p hp M F M' F' D d e lin con bounds slice old new
  have axes (x) (hx : x ∈ polyhedron p M F) := And.intro (bounds x hx).1 (bounds x hx).2.1
  have axes' (x) (hx : x ∈ polyhedron p M' F') := And.intro (next x hx).1 (next x hx).2.1
  obtain ⟨_,_,_,_,_,vertical⟩ := projected_vertical_vertex p M' F' D d (D+d+e-1) (fun x hx => (next x hx).1)
    (fun x hx => (next x hx).2.2) slice'
  rw [first] at vertical
  have top := vertical.1
  rw [← vertical.csInf_eq,ordinate] at top
  obtain ⟨v,hv,least⟩ := projected_sum_witness p M F D d e axes slice
  have law := projected_region_point_transform p hp M F M' F' D d e lin con (fun x hx => (bounds x hx).1) (fun x hx => (bounds x hx).2.2)
  have nn (u) (hu : u ∈ P) := projectedRegion_nonnegative axes hu
  have s₀ := (width_after_point_image law nn v hv least).2.1
  have ev : v.1+v.2-1=A := s₀.symm.trans second
  have hit : (v.1,A) ∈ Q := (law _).mpr ⟨v,hv,le_rfl,ev.le⟩
  let S := fun u : ℝ × ℝ => u.1+u.2
  have low : BddBelow (S '' Q) := ⟨0,by
    rintro _ ⟨u,hu,rfl⟩; obtain ⟨a,b⟩ := projectedRegion_nonnegative axes' hu; exact add_nonneg a b⟩
  have bound := csInf_le low (Set.mem_image_of_mem S hit)
  change sInf (S '' Q) ≤ v.1+A at bound
  change sInf (S '' Q)=2*A+1 at sum
  rw [sum] at bound
  have v₁ : v.1=A+1 := by linarith only [ev,bound,(nn v hv).2]
  rw [v₁] at hit
  exact unitCornerRegion_of_endpoints M' F' D d (D+d+e-1) A A axes' first second (by convert sum using 1; ring) top hit

/-- At signed height and ordinate one the same unit edge occurs, shifted down
by one. Only linear exponents in front of the projection center need an
integrality hypothesis. -/
theorem signed_gamma_two_polygon {k : Type*} [Field k] (p : ℕ) (hp : 1<p)
    (M F M' F' : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (lin : subst (chartVariable {0,1} 2) M = X 2^(p-1)*M')
    (con : subst (chartVariable {0,1} 2) F = X 2^p*F')
    (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (linear : ∀ a, Minimal (fun u => coeff u M ≠ 0) a → exponentPoint (p-1) a 0<D → p-1 ∣ a 0)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ D+d+1/p ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D) :
    let P := projectedRegion (polyhedron p M F) D d (1/p)
    let Q := projectedRegion (polyhedron p M' F') D d (D+d+1/p-1)
    let A := sInf (Prod.fst '' P)
    sInf (faceOrdinates P A)=1 → 1+⌊projectedWidth Q⌋₊=2 → Q=unitCornerRegion A (A-1) := by
  intro P Q A beta new
  obtain ⟨first,second,_,sum,x,hx,gap,zero,abscissa,_⟩ := signed_gamma_two_source_of_front p hp M F M' F' D d lin con
    integral linear bounds slice beta new
  have pp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have axis (x) (hx : x ∈ polyhedron p M F) := (bounds x hx).1
  have total (x) (hx : x ∈ polyhedron p M F) := (bounds x hx).2
  obtain ⟨_,_,_,_,_,vertical⟩ := projected_vertical_vertex p M F D d (1/p) axis total slice
  have old := vertical.1
  rw [← vertical.csInf_eq,beta] at old
  have law := projected_region_point_transform p hp M F M' F' D d (1/p) lin con axis total
  have right : (A+1,-1) ∈ P := ⟨x,hx,by linarith only [gap,one_div_pos.mpr pp],abscissa.le,by rw [gap,zero]; field_simp; simp⟩
  have top : (A,A-1+1) ∈ Q := (law _).mpr ⟨(A,1),old,le_rfl,by dsimp; linarith⟩
  have bot : (A+1,A-1) ∈ Q := (law _).mpr ⟨(A+1,-1),right,le_rfl,by dsimp; linarith⟩
  have axes := point_chart_transverse_bounds p hp M F M' F' d (D+d+1/p) lin con (fun x hx => ⟨axis x hx,total x hx⟩)
  exact unitCornerRegion_of_endpoints M' F' D d (D+d+1/p-1) A (A-1) axes first second (by convert sum using 1; ring) top bot

/-- The two coordinate minima and the least sum determine the width. -/
private theorem width_at_vertices {P : Set (ℝ × ℝ)} {a b w : ℝ}
    (bounds : ∀ u ∈ P, a ≤ u.1 ∧ b ≤ u.2 ∧ a+b+w ≤ u.1+u.2)
    (top : (a,b+w) ∈ P) (right : (a+w,b) ∈ P) : projectedWidth P=w := by
  have first : IsLeast (Prod.fst '' P) a := ⟨⟨_,top,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact (bounds u hu).1⟩
  have second : IsLeast (Prod.snd '' P) b := ⟨⟨_,right,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact (bounds u hu).2.1⟩
  have sum : IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' P) (a+b+w) :=
    ⟨⟨_,right,by dsimp; ring⟩,by rintro _ ⟨u,hu,rfl⟩; exact (bounds u hu).2.2⟩
  rw [projectedWidth,first.csInf_eq,second.csInf_eq,sum.csInf_eq]; ring

theorem projectedWidth_unitCorner (a b : ℝ) : projectedWidth (unitCornerRegion a b)=1 :=
  width_at_vertices (a := a) (b := b) (fun _ hu => hu) ⟨le_rfl,by dsimp; linarith,by dsimp; linarith⟩
    ⟨by dsimp; linarith,le_rfl,by dsimp; linarith⟩

theorem projectedWidth_quadrant (u : ℝ × ℝ) : projectedWidth (Set.Ici u)=0 := by
  apply width_at_vertices (a := u.1) (b := u.2)
  · intro v hv; exact ⟨hv.1,hv.2,by simpa using add_le_add hv.1 hv.2⟩
  · simp
  · simp

/-- Either coordinate blowup of the unit edge has a single vertex. -/
theorem BoundaryChart.region_unitCorner (c : BoundaryChart) (a b : ℝ) :
    c.region (unitCornerRegion a b)=Set.Ici (match c with | .second => (a+b,b) | .third => (a,a+b)) := by
  ext u
  cases c with
  | second =>
    constructor
    · rintro ⟨v,⟨_,hb,h⟩,le⟩
      exact ⟨(show a+b ≤ v.1+v.2-1 by linarith).trans le.1,hb.trans le.2⟩
    · intro h
      exact ⟨(a+1,b),⟨by dsimp; linarith,le_rfl,by dsimp; linarith⟩,
        (show a+1+b-1=a+b by ring).le.trans h.1,h.2⟩
  | third =>
    constructor
    · rintro ⟨v,⟨ha,_,h⟩,le⟩
      exact ⟨ha.trans le.1,(show a+b ≤ v.1+v.2-1 by linarith).trans le.2⟩
    · intro h
      exact ⟨(a,b+1),⟨le_rfl,by dsimp; linarith,by dsimp; linarith⟩,
        h.1,(show a+(b+1)-1=a+b by ring).le.trans h.2⟩

end Resolution.ArtinSchreier
