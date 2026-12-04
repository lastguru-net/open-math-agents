import research.Resolution.ProjectedVerticalVertex
import research.Resolution.OrdinaryBoundaryCharts

/-! The curve-center chart in Cossart–Piltant, Proposition 6.17(a). Blowing up
the first two parameters and the cover coordinate translates the projected
polygon horizontally by one. The ordinate of its left vertex is unchanged. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable
variable {k : Type*} [Field k]

/-- Project to an ordered pair of transverse coordinates, keeping the first
coordinate of the three-dimensional polyhedron as the projection axis. -/
private def orderedProjection (P : Set (Fin 3 → ℝ)) (D d e : ℝ) (j l : Fin 3) : Set (ℝ × ℝ) :=
  {v | ∃ x ∈ P, x 0<D ∧ (x j-d)/(D-x 0) ≤ v.1 ∧ (x l-e)/(D-x 0) ≤ v.2}

private theorem curve_center_shift_axes (j l : Fin 3) (hj : j≠0) (hl : l≠j)
    (p : ℕ) (hp : 1<p) (M F M' F' : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (lin : subst (chartVariable {0} j) M=X j^(p-1)*M') (con : subst (chartVariable {0} j) F=X j^p*F')
    (bounds : ∀ v ∈ orderedProjection (polyhedron p M F) D d e j l, 1 ≤ v.1 ∧ 0 ≤ v.2) (v : ℝ × ℝ) :
    v ∈ orderedProjection (polyhedron p M' F') D (D+d-1) e j l ↔
      (v.1+1,v.2) ∈ orderedProjection (polyhedron p M F) D d e j l := by
  let f := chartPoint ({0} : Finset (Fin 3)) j
  have x0 (x) : f x 0=x 0 := by simp [f,chartPoint,Ne.symm hj]
  have xj (x) : f x j=x 0+x j-1 := by simp [f,chartPoint]; ring
  have xl (x) : f x l=x l := by simp [f,chartPoint,hl]
  have image := mem_strict_transform_polyhedron_iff {0} j (by simpa using hj) p hp M F M' F' lin con
  have move (x : Fin 3 → ℝ) (lt : x 0<D) :
      ((f x j-(D+d-1))/(D-f x 0))+1=(x j-d)/(D-x 0) := by
    rw [x0,xj]
    field_simp [(sub_pos.mpr lt).ne']; ring
  constructor
  · rintro ⟨y,hy,ys,h1,h2⟩
    obtain ⟨x,hx,le⟩ := (image y).mp hy
    have le0 : x 0 ≤ y 0 := (x0 x) ▸ le 0
    have xs := le0.trans_lt ys
    have lb := bounds (_,_) ⟨x,hx,xs,le_rfl,le_rfl⟩
    have low1 : 0 ≤ f x j-(D+d-1) := by
      have u := (le_div_iff₀ (sub_pos.mpr xs)).mp lb.1
      rw [xj]
      linarith
    have low2 : 0 ≤ f x l-e := by rw [xl]; simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr xs)).mp lb.2
    have ratio (i : Fin 3) (a : ℝ) (low : 0 ≤ f x i-a) :
        (f x i-a)/(D-f x 0) ≤ (y i-a)/(D-y 0) :=
      div_le_div₀ (low.trans (sub_le_sub_right (le i) a)) (sub_le_sub_right (le i) a)
        (sub_pos.mpr ys) (sub_le_sub_left (le 0) D)
    refine ⟨x,hx,xs,?_,?_⟩
    · rw [← move x xs]
      exact add_le_add ((ratio j _ low1).trans h1) (le_refl 1)
    · simpa only [xl,x0] using (ratio l e low2).trans h2
  · rintro ⟨x,hx,xs,h1,h2⟩
    refine ⟨f x,(image _).mpr ⟨x,hx,le_rfl⟩,by rwa [x0],?_,?_⟩
    · exact (add_le_add_iff_right 1).mp ((move x xs).trans_le h1)
    · simpa only [xl,x0] using h2

/-- On the chart with exceptional parameter u₂ of the curve center
(Z,u₁,u₂), a projection contained in [1,∞) × [0,∞) shifts left by one. -/
theorem curve_center_polygon_shift (p : ℕ) (hp : 1<p) (M F M' F' : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (lin : subst (chartVariable {0} 1) M=X 1^(p-1)*M') (con : subst (chartVariable {0} 1) F=X 1^p*F')
    (bounds : ∀ v ∈ projectedRegion (polyhedron p M F) D d e, 1 ≤ v.1 ∧ 0 ≤ v.2) (v : ℝ × ℝ) :
    v ∈ projectedRegion (polyhedron p M' F') D (D+d-1) e ↔
      (v.1+1,v.2) ∈ projectedRegion (polyhedron p M F) D d e := by
  exact curve_center_shift_axes 1 2 (by decide) (by decide) p hp M F M' F' D d e lin con bounds v

/-- At the curve (Z,u₁,u₃) the same chart shifts the second projected
coordinate, leaving the first coordinate unchanged. -/
theorem curve_center_polygon_shift_third (p : ℕ) (hp : 1<p) (M F M' F' : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (lin : subst (chartVariable {0} 2) M=X 2^(p-1)*M') (con : subst (chartVariable {0} 2) F=X 2^p*F')
    (bounds : ∀ v ∈ projectedRegion (polyhedron p M F) D d e, 0 ≤ v.1 ∧ 1 ≤ v.2) (v : ℝ × ℝ) :
    v ∈ projectedRegion (polyhedron p M' F') D d (D+e-1) ↔
      (v.1,v.2+1) ∈ projectedRegion (polyhedron p M F) D d e := by
  have flip (P : Set (Fin 3 → ℝ)) (b c : ℝ) (w : ℝ × ℝ) :
      w ∈ orderedProjection P D c b 2 1 ↔ w.swap ∈ projectedRegion P D b c := by
    constructor <;> rintro ⟨x,hx,lt,h1,h2⟩ <;> exact ⟨x,hx,lt,h2,h1⟩
  have bound (w) (hw : w ∈ orderedProjection (polyhedron p M F) D e d 2 1) :=
    (bounds _ ((flip _ _ _ _).mp hw)).symm
  have move := curve_center_shift_axes 2 1 (by decide) (by decide) p hp M F M' F' D e d lin con bound v.swap
  rw [flip,flip] at move
  exact move

/-- The horizontal shift is exact on the least abscissa and preserves
its entire vertical face. -/
theorem curve_center_vertical_face {P Q : Set (ℝ × ℝ)} {A : ℝ}
    (least : IsLeast (Prod.fst '' P) A) (shift : ∀ v : ℝ × ℝ, v ∈ Q ↔ (v.1+1,v.2) ∈ P) :
    IsLeast (Prod.fst '' Q) (A-1) ∧ faceOrdinates Q (A-1)=faceOrdinates P A := by
  have move (y : ℝ) : (A-1,y) ∈ Q ↔ (A,y) ∈ P := by simpa using shift (A-1,y)
  constructor
  · obtain ⟨⟨a,b⟩,mem,eq⟩ := least.1
    change a=A at eq
    subst a
    refine ⟨⟨(A-1,b),(move b).mpr mem,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    have h : A ≤ v.1+1 := least.2 ⟨_,(shift v).mp hv,rfl⟩
    linarith
  · ext y
    exact move y

/-- The number of consecutive permissible shifts is at most the initial left
abscissa. This also records the exact abscissa and the preserved vertical
face at every intermediate stage. -/
theorem curve_center_run_bound (p : ℕ) (hp : 1<p) (M F : ℕ → MvPowerSeries (Fin 3) k) (D e : ℝ)
    (d : ℕ → ℝ) (n : ℕ) (A : ℝ)
    (offset : ∀ i<n, d (i+1)=D+d i-1)
    (lin : ∀ i<n, subst (chartVariable {0} 1) (M i)=X 1^(p-1)*M (i+1))
    (con : ∀ i<n, subst (chartVariable {0} 1) (F i)=X 1^p*F (i+1)) :
    let P := fun i => projectedRegion (polyhedron p (M i) (F i)) D (d i) e
    IsLeast (Prod.fst '' P 0) A → 0 ≤ A →
      (∀ i<n, ∀ v ∈ P i, 1 ≤ v.1 ∧ 0 ≤ v.2) →
      (n:ℝ) ≤ A ∧ ∀ i ≤ n, IsLeast (Prod.fst '' P i) (A-i) ∧
        faceOrdinates (P i) (A-i)=faceOrdinates (P 0) A := by
  intro P least pos bounds
  have invariant (i : ℕ) (hi : i ≤ n) : IsLeast (Prod.fst '' P i) (A-i) ∧
      faceOrdinates (P i) (A-i)=faceOrdinates (P 0) A := by
    induction i with
    | zero => simpa using And.intro least (rfl : faceOrdinates (P 0) A=faceOrdinates (P 0) A)
    | succ i ih =>
      have lt : i<n := hi
      obtain ⟨left,face⟩ := ih lt.le
      have shift (v : ℝ × ℝ) : v ∈ P (i+1) ↔ (v.1+1,v.2) ∈ P i := by
        dsimp only [P]; rw [offset i lt]
        exact curve_center_polygon_shift p hp _ _ _ _ D (d i) e (lin i lt) (con i lt) (bounds i lt) v
      obtain ⟨left',face'⟩ := curve_center_vertical_face left shift
      rw [Nat.cast_succ,← sub_sub]
      exact ⟨left',face'.trans face⟩
  refine ⟨?_,invariant⟩
  cases n with
  | zero => simpa using pos
  | succ i =>
    obtain ⟨v,hv,eq⟩ := (invariant i (by omega)).1.1
    have low := (bounds i (by omega) v hv).1
    rw [eq] at low
    push_cast
    linarith

end Resolution.ArtinSchreier
