import research.Resolution.ArtinSchreierPolyhedron
import Mathlib.Data.Finsupp.PWO
import Mathlib.Analysis.Convex.Function

/-! The slope B of the projected characteristic polyhedron in the first two
boundary cases of Cossart–Piltant §6, formulas (6.4)–(6.6) and Remark 6.6. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries
variable {k σ : Type*} [Field k]

/-- Coordinatewise minimal exponents of a power series form a finite set.
Every nonzero coefficient lies above one of them. -/
theorem exists_minimal_support_finset [Finite σ] (f : MvPowerSeries σ k) :
    ∃ T : Finset (σ →₀ ℕ), (∀ a ∈ T, coeff a f ≠ 0) ∧
      ∀ d, coeff d f ≠ 0 → ∃ a ∈ T, a ≤ d := by
  classical
  let S := {a | Minimal (fun x => coeff x f ≠ 0) a}
  have anti : IsAntichain (· ≤ ·) S := by
    intro a ha b hb ne le
    change Minimal (fun x => coeff x f ≠ 0) a at ha
    change Minimal (fun x => coeff x f ≠ 0) b at hb
    exact ne (le_antisymm le (hb.le_of_le ha.prop le))
  have fin := WellQuasiOrderedLE.finite_of_isAntichain anti
  refine ⟨fin.toFinset,fun a ha => (show Minimal (fun x => coeff x f ≠ 0) a from fin.mem_toFinset.mp ha).prop,fun d hd => ?_⟩
  obtain ⟨a,le,h⟩ := exists_minimal_le_of_wellFoundedLT (fun x => coeff x f ≠ 0) d hd
  exact ⟨a,fin.mem_toFinset.mpr h,le⟩

/-- Finite actual coefficient points determine the characteristic polyhedron.
Containment in any convex upper set can be checked on these points alone. -/
theorem finite_polyhedron_generators [Finite σ] (p : ℕ) (M F : MvPowerSeries σ k) :
    ∃ G : Finset (σ → ℝ), (↑G : Set _) ⊆ polyhedron p M F ∧
      (∀ x ∈ G, (∃ a, coeff a M ≠ 0 ∧ x = exponentPoint (p-1) a) ∨
        (∃ a, coeff a F ≠ 0 ∧ x = exponentPoint p a)) ∧
      ∀ C : Set (σ → ℝ), Convex ℝ C → IsUpperSet C → (↑G : Set _) ⊆ C → polyhedron p M F ⊆ C := by
  classical
  obtain ⟨T,tm,tc⟩ := exists_minimal_support_finset M
  obtain ⟨U,um,uc⟩ := exists_minimal_support_finset F
  let G := T.image (exponentPoint (p-1)) ∪ U.image (exponentPoint p)
  have gen (x) (hx : x ∈ G) : (∃ a, coeff a M ≠ 0 ∧ x = exponentPoint (p-1) a) ∨
      (∃ a, coeff a F ≠ 0 ∧ x = exponentPoint p a) := by
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨a,tm a ha,rfl⟩
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨a,um a ha,rfl⟩
  refine ⟨G,fun x hx C _ _ hM hF => ?_,gen,fun C hc up incl x hx => hx C hc up ?_ ?_⟩
  · rcases gen x hx with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact hM a ha
    · exact hF a ha
  · intro d hd
    obtain ⟨a,ha,le⟩ := tc d hd
    exact up (fun i => div_le_div_of_nonneg_right (Nat.cast_le.mpr (le i)) (Nat.cast_nonneg _))
      (incl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)))
  · intro d hd
    obtain ⟨a,ha,le⟩ := uc d hd
    exact up (fun i => div_le_div_of_nonneg_right (Nat.cast_le.mpr (le i)) (Nat.cast_nonneg _))
      (incl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)))

/-- The sum of the two projected coordinates from the vertex with first
coordinate D and transverse coordinate sum b. -/
def projectedSlope (D b : ℝ) (x : Fin 3 → ℝ) : ℝ := (x 1 + x 2 - b) / (D - x 0)

/-- A projected linear functional giving nonnegative weight to the second ordinate. -/
def weightedProjectedSlope (D b k₂ : ℝ) (x : Fin 3 → ℝ) : ℝ := (x 1+k₂*x 2-b)/(D-x 0)

/-- The infimum of a nonnegative transverse functional is attained at an
actual coefficient. The weights zero and one yield the abscissa and the
minimum coordinate sum, respectively. -/
theorem weighted_projected_slope_attained_above (p : ℕ) (M F : MvPowerSeries (Fin 3) k) (D b k₂ : ℝ) (hk₂ : 0 ≤ k₂)
    (r : ℝ) (hr : 0 ≤ r) (lower : ∀ x ∈ polyhedron p M F, r*(D-x 0)+b ≤ x 1+k₂*x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    ∃ x ∈ polyhedron p M F, x 0 < D ∧
      ((∃ a, coeff a M ≠ 0 ∧ x = exponentPoint (p-1) a) ∨ (∃ a, coeff a F ≠ 0 ∧ x = exponentPoint p a)) ∧
      IsLeast {v | ∃ z ∈ polyhedron p M F, z 0 < D ∧ v = weightedProjectedSlope D b k₂ z} (weightedProjectedSlope D b k₂ x) ∧
      IsGreatest {t : ℝ | 0 ≤ t ∧ ∀ z ∈ polyhedron p M F, t*D+b ≤ t*z 0+z 1+k₂*z 2} (weightedProjectedSlope D b k₂ x) := by
  classical
  obtain ⟨G,inside,actual,spanG⟩ := finite_polyhedron_generators p M F
  let L := G.filter (fun x => x 0 < D)
  have ne : L.Nonempty := by
    by_contra! h
    have inc : (↑G : Set (Fin 3 → ℝ)) ⊆ {z | D ≤ z 0} := by
      intro x hx
      change D ≤ x 0
      by_contra! lt
      have mem : x ∈ L := Finset.mem_filter.mpr ⟨hx,lt⟩
      simp [h] at mem
    have convex : Convex ℝ {z : Fin 3 → ℝ | D ≤ z 0} := by
      intro x hx y hy a c ha hc sum
      change D ≤ a*x 0 + c*y 0
      calc D = a*D+c*D := by rw [← add_mul,sum,one_mul]
           _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
    obtain ⟨z,hz,lt⟩ := slice
    exact lt.not_ge (spanG _ convex (fun x y le hx => hx.trans (le 0)) inc hz)
  obtain ⟨x,hx,min⟩ := L.exists_min_image (weightedProjectedSlope D b k₂) ne
  obtain ⟨gx,small⟩ := Finset.mem_filter.mp hx
  let B := weightedProjectedSlope D b k₂ x
  have start : r ≤ B := (le_div_iff₀ (sub_pos.mpr small)).mpr (by linarith only [lower x (inside gx)])
  have pos : 0 ≤ B := hr.trans start
  let H := {z : Fin 3 → ℝ | B*D+b ≤ B*z 0+z 1+k₂*z 2}
  have convex : Convex ℝ H := by
    intro z hz w hw a c ha hc sum
    change B*D+b ≤ B*(a*z 0+c*w 0)+(a*z 1+c*w 1)+k₂*(a*z 2+c*w 2)
    calc B*D+b = a*(B*D+b)+c*(B*D+b) := by rw [← add_mul,sum,one_mul]
         _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hz ha) (mul_le_mul_of_nonneg_left hw hc)).trans_eq (by ring)
  have up : IsUpperSet H := fun z w le hz => hz.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (le 0) pos) (le 1)) (mul_le_mul_of_nonneg_left (le 2) hk₂))
  have support : polyhedron p M F ⊆ H := by
    apply spanG H convex up
    intro z gz
    change B*D+b ≤ B*z 0+z 1+k₂*z 2
    by_cases lt : z 0 < D
    · have h := (le_div_iff₀ (sub_pos.mpr lt)).mp (min z (Finset.mem_filter.mpr ⟨gz,lt⟩))
      change B * (D - z 0) ≤ z 1 + k₂*z 2 - b at h
      linarith only [h]
    · have h := mul_nonneg (sub_nonneg.mpr start) (sub_nonneg.mpr (le_of_not_gt lt))
      linarith only [h,lower z (inside gz)]
  refine ⟨x,inside gx,small,actual x gx,⟨⟨x,inside gx,small,rfl⟩,?_⟩,⟨⟨pos,fun z hz => support hz⟩,?_⟩⟩
  · rintro _ ⟨z,hz,lt,rfl⟩
    apply (le_div_iff₀ (sub_pos.mpr lt)).mpr
    have h : B*D+b ≤ B*z 0+z 1+k₂*z 2 := support hz
    change B*(D-z 0) ≤ _
    linarith only [h]
  · rintro t ⟨_,h⟩
    apply (le_div_iff₀ (sub_pos.mpr small)).mpr
    linarith only [h x (inside gx)]

/-- Nonnegative transverse order is the zero starting-slope case. -/
theorem weighted_projected_slope_attained (p : ℕ) (M F : MvPowerSeries (Fin 3) k) (D b k₂ : ℝ) (hk₂ : 0 ≤ k₂)
    (lower : ∀ x ∈ polyhedron p M F, b ≤ x 1+k₂*x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    ∃ x ∈ polyhedron p M F, x 0 < D ∧
      ((∃ a, coeff a M ≠ 0 ∧ x = exponentPoint (p-1) a) ∨ (∃ a, coeff a F ≠ 0 ∧ x = exponentPoint p a)) ∧
      IsLeast {v | ∃ z ∈ polyhedron p M F, z 0 < D ∧ v = weightedProjectedSlope D b k₂ z} (weightedProjectedSlope D b k₂ x) ∧
      IsGreatest {t : ℝ | 0 ≤ t ∧ ∀ z ∈ polyhedron p M F, t*D+b ≤ t*z 0+z 1+k₂*z 2} (weightedProjectedSlope D b k₂ x) := by
  exact weighted_projected_slope_attained_above p M F D b k₂ hk₂ 0 le_rfl (by simpa using lower) slice

/-- B is attained at an actual coefficient and is also the greatest
nonnegative supporting weight ratio of the characteristic polyhedron.
Here D=d₁+ω/p and b=d₂+d₃ in the first two boundary cases. -/
theorem projected_slope_attained (p : ℕ) (M F : MvPowerSeries (Fin 3) k) (D b : ℝ)
    (lower : ∀ x ∈ polyhedron p M F, b ≤ x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    ∃ x ∈ polyhedron p M F, x 0 < D ∧
      ((∃ a, coeff a M ≠ 0 ∧ x = exponentPoint (p-1) a) ∨ (∃ a, coeff a F ≠ 0 ∧ x = exponentPoint p a)) ∧
      IsLeast {v | ∃ z ∈ polyhedron p M F, z 0 < D ∧ v = projectedSlope D b z} (projectedSlope D b x) ∧
      IsGreatest {t : ℝ | 0 ≤ t ∧ ∀ z ∈ polyhedron p M F, t*D+b ≤ t*z 0+z 1+z 2} (projectedSlope D b x) := by
  simpa only [weightedProjectedSlope,projectedSlope,one_mul] using
    weighted_projected_slope_attained p M F D b 1 zero_le_one (by simpa only [one_mul] using lower) slice

end Resolution.ArtinSchreier
