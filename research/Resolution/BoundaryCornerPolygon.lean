import research.Resolution.BoundaryCornerSequence
import research.Resolution.ProjectedWidthDescent

/-! Passage from lattice supports to the full projected polygons under
successive choices of the second and third coordinate corners. -/
noncomputable section
namespace Resolution.ArtinSchreier

namespace BoundaryChart

/-- Change of the projected coordinates at the ordinary boundary corner. -/
def pointMap (chart : BoundaryChart) (u : ℝ × ℝ) : ℝ × ℝ :=
  match chart with
  | .third => (u.1,u.1+u.2-1)
  | .second => (u.1+u.2-1,u.2)

/-- The transformed polygon is the upper closure of the point image. -/
def region (chart : BoundaryChart) (P : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {v | ∃ u ∈ P, chart.pointMap u ≤ v}

end BoundaryChart

/-- The given points lie in the region and suffice to test every affine
lower bound with nonnegative coefficients. -/
structure SupportsRegion {ι : Type*} (points : ι → ℝ × ℝ) (P : Set (ℝ × ℝ)) : Prop where
  mem : ∀ i, points i ∈ P
  lower : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → (∀ i, c ≤ a*(points i).1+b*(points i).2) →
    ∀ u ∈ P, c ≤ a*u.1+b*u.2

theorem SupportsRegion.corner {ι : Type*} {points : ι → ℝ × ℝ} {P : Set (ℝ × ℝ)}
    (support : SupportsRegion points P) (chart : BoundaryChart) :
    SupportsRegion (chart.pointMap ∘ points) (chart.region P) := by
  refine ⟨fun i => ⟨points i,support.mem i,le_rfl⟩,?_⟩
  intro a b c ha hb start v hv
  obtain ⟨u,hu,le⟩ := hv
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left le.1 ha) (mul_le_mul_of_nonneg_left le.2 hb))
  cases chart with
  | third =>
    have old := support.lower (a+b) b (c+b) (add_nonneg ha hb) hb (fun i => by
      have h := start i
      change c ≤ a*(points i).1+b*((points i).1+(points i).2-1) at h
      linarith only [h]) u hu
    change c ≤ a*u.1+b*(u.1+u.2-1)
    linarith only [old]
  | second =>
    have old := support.lower a (a+b) (c+a) ha (add_nonneg ha hb) (fun i => by
      have h := start i
      change c ≤ a*((points i).1+(points i).2-1)+b*(points i).2 at h
      linarith only [h]) u hu
    change c ≤ a*(u.1+u.2-1)+b*u.2
    linarith only [old]

/-- Actual coordinates of a lattice point with a common scale and origin. -/
def latticePointAt (base : ℝ × ℝ) (scale : ℝ) (u : ℕ × ℕ) : ℝ × ℝ :=
  (base.1+scale*u.1,base.2+scale*u.2)

theorem BoundaryChart.pointMap_lattice (chart : BoundaryChart) (base : ℝ × ℝ) (s : ℝ) (u : ℕ × ℕ) :
    chart.pointMap (latticePointAt base s u) = latticePointAt (chart.pointMap base) s (chart.shear u) := by
  cases chart <;> ext <;> simp [BoundaryChart.pointMap,BoundaryChart.shear,latticePointAt] <;> ring

/-- A common coordinate minimum of a supporting family is also the common
minimum of the whole region. In particular its projected width is zero. -/
theorem SupportsRegion.width_zero_of_common_minimum {ι : Type*} {pts : ι → ℝ × ℝ} {P : Set (ℝ × ℝ)}
    (support : SupportsRegion pts P) (j : ι) (least : ∀ t, pts j ≤ pts t) :
    (∀ u ∈ P, pts j ≤ u) ∧ projectedWidth P=0 := by
  have first (u) (hu : u ∈ P) : (pts j).1 ≤ u.1 := by
    simpa using support.lower 1 0 (pts j).1 zero_le_one le_rfl (fun i => by simpa using (least i).1) u hu
  have second (u) (hu : u ∈ P) : (pts j).2 ≤ u.2 := by
    simpa using support.lower 0 1 (pts j).2 le_rfl zero_le_one (fun i => by simpa using (least i).2) u hu
  have fst : IsLeast (Prod.fst '' P) (pts j).1 := ⟨⟨_,support.mem j,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact first u hu⟩
  have snd : IsLeast (Prod.snd '' P) (pts j).2 := ⟨⟨_,support.mem j,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact second u hu⟩
  have sum : IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' P) ((pts j).1+(pts j).2) := by
    refine ⟨⟨_,support.mem j,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact add_le_add (first u hu) (second u hu)
  exact ⟨fun u hu => ⟨first u hu,second u hu⟩,by rw [projectedWidth,fst.csInf_eq,snd.csInf_eq,sum.csInf_eq]; ring⟩

/-- Along any sequence of coordinate corners the full projected polygon
has width zero from the initial lattice endpoint gap onward. -/
theorem corner_region_termination {ι : Type*} [Nonempty ι] (h : ι → ℕ × ℕ) (base : ℝ × ℝ)
    (scale : ℝ) (positive : 0 ≤ scale) (charts : ℕ → BoundaryChart) (P : ℕ → Set (ℝ × ℝ))
    (start : SupportsRegion (latticePointAt base scale ∘ h) (P 0))
    (n : ℕ) (enough : boundaryCornerGap h ≤ n)
    (step : ∀ j < n, P (j+1)=(charts j).region (P j)) :
    (∃ u ∈ P n, ∀ v ∈ P n, u ≤ v) ∧ projectedWidth (P n)=0 := by
  let trace := boundaryCornerTrace h charts
  have propagate (t) (ht : t ≤ n) : ∃ o : ℝ × ℝ, SupportsRegion (latticePointAt o scale ∘ trace t) (P t) := by
    induction t with
    | zero => exact ⟨base,start⟩
    | succ i ih =>
      obtain ⟨o,hold⟩ := ih (by omega)
      refine ⟨(charts i).pointMap o,?_⟩
      rw [step i (by omega)]
      have ident : (charts i).pointMap ∘ (latticePointAt o scale ∘ trace i) =
          latticePointAt ((charts i).pointMap o) scale ∘ trace (i+1) := by
        funext j
        exact (charts i).pointMap_lattice o scale (trace i j)
      exact ident ▸ hold.corner (charts i)
  obtain ⟨j,least⟩ := boundary_corner_termination h charts n enough
  obtain ⟨o,now⟩ := propagate n le_rfl
  have realMin (t : ι) : (latticePointAt o scale ∘ trace n) j ≤ (latticePointAt o scale ∘ trace n) t := by
    refine ⟨add_le_add_right (mul_le_mul_of_nonneg_left ?_ positive) _,add_le_add_right (mul_le_mul_of_nonneg_left ?_ positive) _⟩
    · exact_mod_cast (least t).1
    · exact_mod_cast (least t).2
  obtain ⟨le,zero⟩ := now.width_zero_of_common_minimum j realMin
  exact ⟨⟨_,now.mem j,le⟩,zero⟩

end Resolution.ArtinSchreier
