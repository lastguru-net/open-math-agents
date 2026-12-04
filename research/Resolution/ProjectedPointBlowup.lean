import research.Resolution.ProjectedPolyhedronSlope
import research.Resolution.ArtinSchreierBlowup

/-! Transformation of the projected polygon in the third coordinate chart
of a closed point blowup, as in Cossart–Piltant, Proposition 6.13. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable
variable {k : Type*} [Field k]

private def pointImage (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0,x 1,x 0+x 1+x 2-1]

private theorem chartPoint_eq_pointImage (x : Fin 3 → ℝ) :
    chartPoint {0,1} 2 x = pointImage x := by
  ext i
  fin_cases i <;> simp [chartPoint,pointImage]
  ring

/-- The new characteristic polyhedron is exactly the upward closure of the
affine image of the old one. No further convex hull construction is needed. -/
private theorem point_polyhedron_image (p : ℕ) (hp : 1 < p)
    (M F M' F' : MvPowerSeries (Fin 3) k)
    (lin : subst (chartVariable {0,1} 2) M = X 2^(p-1)*M')
    (con : subst (chartVariable {0,1} 2) F = X 2^p*F') (y : Fin 3 → ℝ) :
    y ∈ polyhedron p M' F' ↔ ∃ x ∈ polyhedron p M F, pointImage x ≤ y := by
  rw [polyhedron_strict_transform {0,1} 2 (by decide) p hp M F M' F' lin con]
  let H := {z | ∃ x ∈ polyhedron p M F, pointImage x ≤ z}
  have cv : Convex ℝ (polyhedron p M F) := fun x hx y hy a c ha hc sum C conv up hM hF =>
    conv (hx C conv up hM hF) (hy C conv up hM hF) ha hc sum
  have ch : Convex ℝ H := by
    rintro z ⟨x,hx,xz⟩ w ⟨y,hy,yw⟩ a c ha hc sum
    refine ⟨a • x+c • y,cv hx hy ha hc sum,?_⟩
    intro i
    have aff : pointImage (a • x+c • y) i = a*pointImage x i+c*pointImage y i := by
      fin_cases i <;> simp [pointImage]
      linarith
    rw [aff]
    exact add_le_add (mul_le_mul_of_nonneg_left (xz i) ha) (mul_le_mul_of_nonneg_left (yw i) hc)
  constructor
  · intro hy
    exact hy H ch (fun _ _ le ⟨x,hx,h⟩ => ⟨x,hx,h.trans le⟩)
      (fun x hx => ⟨x,hx,(chartPoint_eq_pointImage x).ge⟩)
  · rintro ⟨x,hx,le⟩ C _ up inc
    exact up ((chartPoint_eq_pointImage x) ▸ le) (inc x hx)

/-- The old transverse and total lower bounds become coordinate bounds
throughout the third-chart polyhedron, including beyond the projection center. -/
theorem point_chart_transverse_bounds (p : ℕ) (hp : 1 < p)
    (M F M' F' : MvPowerSeries (Fin 3) k) (d δ : ℝ)
    (lin : subst (chartVariable {0,1} 2) M = X 2^(p-1)*M')
    (con : subst (chartVariable {0,1} 2) F = X 2^p*F')
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ δ ≤ x 0+x 1+x 2) :
    ∀ y ∈ polyhedron p M' F', d ≤ y 1 ∧ δ-1 ≤ y 2 := by
  intro y hy
  obtain ⟨x,hx,le⟩ := (point_polyhedron_image p hp M F M' F' lin con y).mp hy
  exact ⟨(bounds x hx).1.trans (le 1),(sub_le_sub_right (bounds x hx).2 1).trans (le 2)⟩

/-- Project from first coordinate D onto the two transverse coordinates,
with offsets d and e, and include the positive quadrant above each point. -/
def projectedRegion (P : Set (Fin 3 → ℝ)) (D d e : ℝ) : Set (ℝ × ℝ) :=
  {w | ∃ x ∈ P, x 0 < D ∧ (x 1-d)/(D-x 0) ≤ w.1 ∧ (x 2-e)/(D-x 0) ≤ w.2}

/-- In an upper polyhedron this is the actual projected image. Each point of
the positive quadrant is obtained by increasing only the transverse coordinates. -/
theorem mem_projectedRegion_iff (P : Set (Fin 3 → ℝ)) (up : IsUpperSet P) (D d e : ℝ) (w : ℝ × ℝ) :
    w ∈ projectedRegion P D d e ↔ ∃ x ∈ P, x 0 < D ∧
      (x 1-d)/(D-x 0) = w.1 ∧ (x 2-e)/(D-x 0) = w.2 := by
  constructor
  · rintro ⟨x,hx,lt,h1,h2⟩
    have den := sub_pos.mpr lt
    let y : Fin 3 → ℝ := ![x 0,d+w.1*(D-x 0),e+w.2*(D-x 0)]
    have le : x ≤ y := by
      have h1' := (div_le_iff₀ den).mp h1
      have h2' := (div_le_iff₀ den).mp h2
      intro i
      fin_cases i <;> simp [y] <;> linarith
    refine ⟨y,up le hx,lt,?_,?_⟩ <;> apply (div_eq_iff den.ne').mpr <;> simp [y]
  · rintro ⟨x,hx,lt,h1,h2⟩
    exact ⟨x,hx,lt,h1.le,h2.le⟩

/-- For the third coordinate chart the projected polygon transforms by
(u,v) ↦ (u,u+v−1) followed by addition of the positive quadrant. -/
theorem projected_region_point_transform (p : ℕ) (hp : 1 < p)
    (M F M' F' : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (lin : subst (chartVariable {0,1} 2) M = X 2^(p-1)*M')
    (con : subst (chartVariable {0,1} 2) F = X 2^p*F')
    (first : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2) (w : ℝ × ℝ) :
    w ∈ projectedRegion (polyhedron p M' F') D d (D+d+e-1) ↔
      ∃ u ∈ projectedRegion (polyhedron p M F) D d e, u.1 ≤ w.1 ∧ u.1+u.2-1 ≤ w.2 := by
  have trans (x : Fin 3 → ℝ) (lt : x 0 < D) :
      (x 1-d)/(D-x 0)+(x 2-e)/(D-x 0)-1 = (pointImage x 2-(D+d+e-1))/(D-x 0) := by
    change _ = (x 0+x 1+x 2-1-(D+d+e-1))/(D-x 0)
    field_simp [(sub_pos.mpr lt).ne']
    ring
  constructor
  · rintro ⟨y,hy,lt,h1,h2⟩
    obtain ⟨x,hx,le⟩ := (point_polyhedron_image p hp M F M' F' lin con y).mp hy
    have l0 : x 0 ≤ y 0 := le 0
    have xl := l0.trans_lt lt
    let u := ((x 1-d)/(D-x 0),(x 2-e)/(D-x 0))
    refine ⟨u,⟨x,hx,xl,le_rfl,le_rfl⟩,?_,?_⟩
    · apply le_trans _ h1
      exact div_le_div₀ (sub_nonneg.mpr ((first x hx).trans (le 1)))
        (sub_le_sub_right (le 1) d) (sub_pos.mpr lt) (sub_le_sub_left l0 D)
    · change (x 1-d)/(D-x 0)+(x 2-e)/(D-x 0)-1 ≤ _
      rw [trans x xl]
      apply le_trans _ h2
      apply div_le_div₀ _ (sub_le_sub_right (le 2) _) (sub_pos.mpr lt) (sub_le_sub_left l0 D)
      have h : x 0+x 1+x 2-1 ≤ y 2 := le 2
      linarith [total x hx]
  · rintro ⟨u,⟨x,hx,lt,h1,h2⟩,hw1,hw2⟩
    refine ⟨pointImage x,(point_polyhedron_image p hp M F M' F' lin con _).mpr ⟨x,hx,le_rfl⟩,
      lt,h1.trans hw1,?_⟩
    change (pointImage x 2-(D+d+e-1))/(D-x 0) ≤ _
    rw [← trans x lt]
    linarith

end Resolution.ArtinSchreier
