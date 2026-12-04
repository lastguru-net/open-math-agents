import research.Resolution.BoundaryCornerPolygon

/-! Both ordinary coordinate charts of a three-boundary point blowup, in
one fixed ordering of the transverse axes. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable
variable {k : Type*} [Field k]

namespace BoundaryChart

def exceptionalIndex : BoundaryChart → Fin 3
  | .second => 1
  | .third => 2

def otherIndices : BoundaryChart → Finset (Fin 3)
  | .second => {0,2}
  | .third => {0,1}

theorem exceptionalIndex_notMem (c : BoundaryChart) : c.exceptionalIndex ∉ c.otherIndices := by cases c <;> decide

/-- Boundary exponents after the point blowup. -/
def offsets (c : BoundaryChart) (D : ℝ) (de : ℝ × ℝ) : ℝ × ℝ :=
  match c with
  | .second => (D+de.1+de.2-1,de.2)
  | .third => (de.1,D+de.1+de.2-1)

private def spaceMap (c : BoundaryChart) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  match c with
  | .second => ![x 0,x 0+x 1+x 2-1,x 2]
  | .third => ![x 0,x 1,x 0+x 1+x 2-1]

private theorem chartPoint_eq_spaceMap (c : BoundaryChart) (x : Fin 3 → ℝ) :
    chartPoint c.otherIndices c.exceptionalIndex x=c.spaceMap x := by
  ext i
  cases c <;> fin_cases i <;> simp [spaceMap,chartPoint,otherIndices,exceptionalIndex] <;> ring

private theorem spaceMap_zero (c : BoundaryChart) (x : Fin 3 → ℝ) : c.spaceMap x 0=x 0 := by cases c <;> rfl

private def proj (D : ℝ) (de : ℝ × ℝ) (x : Fin 3 → ℝ) := ((x 1-de.1)/(D-x 0),(x 2-de.2)/(D-x 0))

private theorem projection_spaceMap (c : BoundaryChart) (D : ℝ) (de : ℝ × ℝ) (x : Fin 3 → ℝ) (lt : x 0 < D) :
    proj D (c.offsets D de) (c.spaceMap x)=c.pointMap (proj D de x) := by
  cases c <;> ext <;> simp [proj,pointMap,spaceMap,offsets]
  all_goals field_simp [(sub_pos.mpr lt).ne']; ring

private theorem point_monotone (c : BoundaryChart) : Monotone c.pointMap := by
  intro u v le
  cases c
  · exact ⟨sub_le_sub_right (add_le_add le.1 le.2) 1,le.2⟩
  · exact ⟨le.1,sub_le_sub_right (add_le_add le.1 le.2) 1⟩

private theorem spaceImage (c : BoundaryChart) (p : ℕ) (hp : 1 < p)
    (M F M' F' : MvPowerSeries (Fin 3) k)
    (lin : subst (chartVariable c.otherIndices c.exceptionalIndex) M = X c.exceptionalIndex^(p-1)*M')
    (con : subst (chartVariable c.otherIndices c.exceptionalIndex) F = X c.exceptionalIndex^p*F')
    (y : Fin 3 → ℝ) : y ∈ polyhedron p M' F' ↔ ∃ x ∈ polyhedron p M F, c.spaceMap x ≤ y := by
  simpa only [chartPoint_eq_spaceMap] using mem_strict_transform_polyhedron_iff c.otherIndices c.exceptionalIndex
    c.exceptionalIndex_notMem p hp M F M' F' lin con y

private theorem transverse_spaceMap (c : BoundaryChart) (D : ℝ) (de : ℝ × ℝ) (x : Fin 3 → ℝ)
    (bounds : de.1 ≤ x 1 ∧ de.2 ≤ x 2 ∧ D+de.1+de.2 ≤ x 0+x 1+x 2) :
    (c.offsets D de).1 ≤ c.spaceMap x 1 ∧ (c.offsets D de).2 ≤ c.spaceMap x 2 := by
  obtain ⟨h₁,h₂,total⟩ := bounds
  cases c
  · exact ⟨sub_le_sub_right total 1,h₂⟩
  · exact ⟨h₁,sub_le_sub_right total 1⟩

/-- The old total bound and boundary factors imply the new transverse
coordinate bounds at either coordinate corner. -/
theorem transverse_strict_transform (c : BoundaryChart) (p : ℕ) (hp : 1 < p)
    (M F M' F' : MvPowerSeries (Fin 3) k) (D : ℝ) (de : ℝ × ℝ)
    (lin : subst (chartVariable c.otherIndices c.exceptionalIndex) M = X c.exceptionalIndex^(p-1)*M')
    (con : subst (chartVariable c.otherIndices c.exceptionalIndex) F = X c.exceptionalIndex^p*F')
    (bounds : ∀ x ∈ polyhedron p M F, de.1 ≤ x 1 ∧ de.2 ≤ x 2 ∧ D+de.1+de.2 ≤ x 0+x 1+x 2) :
    ∀ y ∈ polyhedron p M' F', (c.offsets D de).1 ≤ y 1 ∧ (c.offsets D de).2 ≤ y 2 := by
  intro y hy
  obtain ⟨x,hx,le⟩ := (c.spaceImage p hp M F M' F' lin con y).mp hy
  obtain ⟨h₁,h₂⟩ := c.transverse_spaceMap D de x (bounds x hx)
  exact ⟨h₁.trans (le 1),h₂.trans (le 2)⟩

/-- The projected characteristic polygon transforms by the corresponding
affine shear and upward closure in either ordinary chart. -/
theorem region_of_strict_transform (c : BoundaryChart) (p : ℕ) (hp : 1 < p)
    (M F M' F' : MvPowerSeries (Fin 3) k) (D : ℝ) (de : ℝ × ℝ)
    (lin : subst (chartVariable c.otherIndices c.exceptionalIndex) M = X c.exceptionalIndex^(p-1)*M')
    (con : subst (chartVariable c.otherIndices c.exceptionalIndex) F = X c.exceptionalIndex^p*F')
    (bounds : ∀ x ∈ polyhedron p M F, de.1 ≤ x 1 ∧ de.2 ≤ x 2 ∧ D+de.1+de.2 ≤ x 0+x 1+x 2) :
    projectedRegion (polyhedron p M' F') D (c.offsets D de).1 (c.offsets D de).2 =
      c.region (projectedRegion (polyhedron p M F) D de.1 de.2) := by
  have image := c.spaceImage p hp M F M' F' lin con
  have low := fun x hx => c.transverse_spaceMap D de x (bounds x hx)
  ext v
  constructor
  · rintro ⟨y,hy,ys,h₁,h₂⟩
    obtain ⟨x,hx,le⟩ := (image y).mp hy
    have base : x 0 ≤ y 0 := (c.spaceMap_zero x) ▸ le 0
    have xs := base.trans_lt ys
    refine ⟨proj D de x,⟨x,hx,xs,le_rfl,le_rfl⟩,?_⟩
    rw [← c.projection_spaceMap D de x xs]
    have nz := sub_pos.mpr ys
    have ratio (i : Fin 3) (b : ℝ) (lb : b ≤ c.spaceMap x i) :
        (c.spaceMap x i-b)/(D-c.spaceMap x 0) ≤ (y i-b)/(D-y 0) := by
      exact div_le_div₀ (sub_nonneg.mpr (lb.trans (le i))) (sub_le_sub_right (le i) b) nz (sub_le_sub_left (le 0) D)
    exact ⟨(ratio 1 _ (low x hx).1).trans h₁,(ratio 2 _ (low x hx).2).trans h₂⟩
  · rintro ⟨u,⟨x,hx,xs,h₁,h₂⟩,le⟩
    have cmp := (c.point_monotone (show proj D de x ≤ u from ⟨h₁,h₂⟩)).trans le
    rw [← c.projection_spaceMap D de x xs] at cmp
    exact ⟨c.spaceMap x,(image _).mpr ⟨x,hx,le_rfl⟩,by rw [c.spaceMap_zero]; exact xs,cmp.1,cmp.2⟩

end BoundaryChart
end Resolution.ArtinSchreier
