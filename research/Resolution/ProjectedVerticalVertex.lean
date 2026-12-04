import research.Resolution.ThirdChartTwoBoundary

/-! The leftmost vertex of the projected characteristic polygon is
attained by an actual coefficient, also for the signed projection. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries
variable {k : Type*} [Field k]

/-- An actual source coefficient realizes both A and beta at the same
time. The total-order bound also handles generators beyond the center
of projection, including when the signed ordinate is negative. -/
theorem projected_vertical_vertex (p : ℕ) (M F : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let P := projectedRegion (polyhedron p M F) D d e
    let A := sInf (Prod.fst '' P)
    ∃ x ∈ polyhedron p M F, x 0<D ∧
      ((∃ v, coeff v M ≠ 0 ∧ x=exponentPoint (p-1) v) ∨ (∃ v, coeff v F ≠ 0 ∧ x=exponentPoint p v)) ∧
      (x 1-d)/(D-x 0)=A ∧ IsLeast (faceOrdinates P A) ((x 2-e)/(D-x 0)) := by
  classical
  intro P A
  obtain ⟨z,hz,sz,raw,_,weight⟩ := weighted_projected_slope_attained p M F D d 0 le_rfl (by simpa using axis) slice
  let a := weightedProjectedSlope D d 0 z
  have primary (x) (hx : x ∈ polyhedron p M F) : a*D+d ≤ a*x 0+x 1 := by simpa [a] using weight.1.2 x hx
  have az : (z 1-d)/(D-z 0)=a := by simp [a,weightedProjectedSlope]
  have left : IsLeast (Prod.fst '' P) a := by
    refine ⟨⟨(a,(z 2-e)/(D-z 0)),⟨z,hz,sz,az.le,le_rfl⟩,rfl⟩,?_⟩
    rintro _ ⟨u,⟨x,hx,small,h₁,_⟩,rfl⟩
    exact ((le_div_iff₀ (sub_pos.mpr small)).mpr (by linarith only [primary x hx])).trans h₁
  have aa : A=a := left.csInf_eq
  let H := fun x : Fin 3 → ℝ => a*x 0+x 1-(a*D+d)
  have hz0 : H z=0 := by dsimp [H]; linarith only [(div_eq_iff (sub_pos.mpr sz).ne').mp az]
  obtain ⟨G,inside,actual,span⟩ := finite_polyhedron_generators p M F
  let L := (insert z G).filter fun x => x 0<D ∧ H x=0
  have lne : L.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,sz,hz0⟩⟩
  obtain ⟨v,hv,min⟩ := L.exists_min_image (fun x => (x 2-e)/(D-x 0)) lne
  obtain ⟨src,sv,atv⟩ := Finset.mem_filter.mp hv
  have vm : v ∈ polyhedron p M F := by rcases Finset.mem_insert.mp src with rfl | h; exact hz; exact inside h
  have va := show (∃ u, coeff u M ≠ 0 ∧ v=exponentPoint (p-1) u) ∨ (∃ u, coeff u F ≠ 0 ∧ v=exponentPoint p u) by
    rcases Finset.mem_insert.mp src with rfl | h; exact raw; exact actual v h
  let b := (v 2-e)/(D-v 0)
  have vb : b*(D-v 0)=v 2-e := div_mul_cancel₀ _ (sub_pos.mpr sv).ne'
  have base : 1-a ≤ b := by
    apply (le_div_iff₀ (sub_pos.mpr sv)).mpr
    dsimp [H] at atv
    linarith only [total v vm,atv]
  let J := fun x : Fin 3 → ℝ => (a+b)*x 0+x 1+x 2-((a+b)*D+d+e)
  let K := {x : Fin 3 → ℝ | 0 ≤ H x ∧ (H x=0 → 0 ≤ J x)}
  have ih (x y : Fin 3 → ℝ) (l r : ℝ) (sum : l+r=1) : H (l • x+r • y)=l*H x+r*H y := by
    change a*(l*x 0+r*y 0)+(l*x 1+r*y 1)-(a*D+d)=_
    dsimp [H]
    linear_combination (a*D+d)*sum
  have ij (x y : Fin 3 → ℝ) (l r : ℝ) (sum : l+r=1) : J (l • x+r • y)=l*J x+r*J y := by
    change (a+b)*(l*x 0+r*y 0)+(l*x 1+r*y 1)+(l*x 2+r*y 2)-_=_
    dsimp [J]
    linear_combination ((a+b)*D+d+e)*sum
  have convex : Convex ℝ K := by
    rintro x ⟨hx,sx⟩ y ⟨hy,sy⟩ l r hl hr sum
    change 0 ≤ H _ ∧ (H _=0 → 0 ≤ J _)
    rw [ih x y l r sum,ij x y l r sum]
    have lx := mul_nonneg hl hx
    have ry := mul_nonneg hr hy
    refine ⟨add_nonneg lx ry,fun zero => ?_⟩
    have product {w t q : ℝ} (wn : 0 ≤ w) (wt : w*t=0) (h : t=0 → 0 ≤ q) : 0 ≤ w*q := by
      rcases mul_eq_zero.mp wt with eq | eq
      · simp [eq]
      · exact mul_nonneg wn (h eq)
    exact add_nonneg (product hl (by linarith) sx) (product hr (by linarith) sy)
  have up : IsUpperSet K := by
    rintro x y le ⟨hx,sx⟩
    have h : H x ≤ H y := by dsimp [H]; linarith only [mul_le_mul_of_nonneg_left (le 0) weight.1.1,le 1]
    have j : J x ≤ J y := by dsimp [J]; linarith only [mul_le_mul_of_nonneg_left (le 0) (show 0 ≤ a+b by linarith),le 1,le 2]
    exact ⟨hx.trans h,fun zero => (sx (by linarith only [h,hx,zero])).trans j⟩
  have all : polyhedron p M F ⊆ K := by
    apply span K convex up
    intro x h
    refine ⟨sub_nonneg.mpr (primary x (inside h)),fun eq => ?_⟩
    have sub : b*(D-x 0) ≤ x 2-e := by
      by_cases lt : x 0<D
      · exact (le_div_iff₀ (sub_pos.mpr lt)).mp (min x (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem h,lt,eq⟩))
      · have far := mul_le_mul_of_nonpos_right base (sub_nonpos.mpr (le_of_not_gt lt))
        dsimp [H] at eq
        linarith only [total x (inside h),eq,far]
    dsimp [H] at eq
    dsimp [J]
    linarith only [sub,eq]
  have first : (v 1-d)/(D-v 0)=A := by
    rw [aa]
    apply (div_eq_iff (sub_pos.mpr sv).ne').mpr
    dsimp [H] at atv
    linarith only [atv]
  refine ⟨v,vm,sv,va,first,⟨⟨v,vm,sv,first.le,le_rfl⟩,?_⟩⟩
  rintro y ⟨x,hx,small,h₁,h₂⟩
  change (x 1-d)/(D-x 0) ≤ A at h₁
  rw [aa] at h₁
  have eq : H x=0 := by dsimp [H]; linarith only [(div_le_iff₀ (sub_pos.mpr small)).mp h₁,primary x hx]
  have h := (all hx).2 eq
  dsimp [J] at h
  dsimp [H] at eq
  exact ((le_div_iff₀ (sub_pos.mpr small)).mpr (by change b*(D-x 0) ≤ x 2-e; linarith only [h,eq])).trans h₂

end Resolution.ArtinSchreier
