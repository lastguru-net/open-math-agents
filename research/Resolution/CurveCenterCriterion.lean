import research.Resolution.CurveCenterProjection
import research.Resolution.EquimultipleCoordinateChart

/-! Equimultiplicity of the coordinate curve for a prepared p-cover and
construction of its divided equation from the projected polygon. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable
variable {k : Type*} [Field k]

/-- The order conditions on both coefficients of the cover along the curve
with base ideal (u₁,uⱼ). -/
def HasCurveCenterOrder (p : ℕ) (j : Fin 3) (M F : MvPowerSeries (Fin 3) k) : Prop :=
  let I := Ideal.span (X '' (insert j (({0} : Finset (Fin 3)) : Set (Fin 3))))
  M ∈ I^(p-1) ∧ F ∈ I^p

/-- An exact test on the full characteristic polyhedron for the curve-center
coefficient orders. It includes the linear term in a mixed cover. -/
theorem curve_center_order_iff (p : ℕ) (hp : 1<p) (j : Fin 3) (hj : j≠0)
    (M F : MvPowerSeries (Fin 3) k) :
    HasCurveCenterOrder p j M F ↔ ∀ x ∈ polyhedron p M F, 1 ≤ x 0+x j := by
  have out : j ∉ ({0} : Finset (Fin 3)) := by simpa using hj
  have co (n : ℕ) (pos : 0<n) (G : MvPowerSeries (Fin 3) k) :
      G ∈ Ideal.span (X '' (insert j (({0} : Finset (Fin 3)) : Set (Fin 3))))^n ↔
      ∀ a, coeff a G ≠ 0 → 1 ≤ exponentPoint n a 0+exponentPoint n a j := by
    rw [← centerOrder_iff_ideal_power {0} j out]
    have eq (a : Fin 3 →₀ ℕ) : 1 ≤ exponentPoint n a 0+exponentPoint n a j ↔ n ≤ a j+a 0 := by
      unfold exponentPoint
      rw [← add_div,le_div_iff₀ (by exact_mod_cast pos : (0:ℝ)<n),one_mul,add_comm]
      exact_mod_cast Iff.rfl
    simp only [CenterOrderAtLeast,Finset.sum_insert out,Finset.sum_singleton,eq]
  rw [HasCurveCenterOrder,co _ (by omega),co _ (by omega)]
  constructor
  · rintro ⟨hm,hf⟩ x hx
    let C : Set (Fin 3 → ℝ) := {y | 1 ≤ y 0+y j}
    apply hx C _ _ hm hf
    · intro a ha b hb u v hu hv sum
      change 1 ≤ a 0+a j at ha
      change 1 ≤ b 0+b j at hb
      change 1 ≤ u*a 0+v*b 0+(u*a j+v*b j)
      linarith only [mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hv,sum]
    · intro a b le mem
      exact mem.trans (add_le_add (le 0) (le j))
  · intro test
    exact ⟨fun a h => test _ (fun _ _ _ ml _ => ml a h),fun a h => test _ (fun _ _ _ _ con => con a h)⟩

/-- The projection bound A₂ ≥ 1 and the old boundary exponent force every
point, including those behind the projection plane, above the curve-center
supporting plane. -/
theorem curve_center_plane_bound {P : Set (Fin 3 → ℝ)} {D d e : ℝ}
    (axis : ∀ x ∈ P, d ≤ x 1) (front : ∀ v ∈ projectedRegion P D d e, 1 ≤ v.1) :
    ∀ x ∈ P, D+d ≤ x 0+x 1 := by
  intro x hx
  by_cases lt : x 0<D
  · have h := front (_,_) ⟨x,hx,lt,le_rfl,le_rfl⟩
    have le := (le_div_iff₀ (sub_pos.mpr lt)).mp h
    linarith
  · linarith [axis x hx]

/-- At a supporting point of sum D+d, the numerical test D+d ≥ 1 is
both necessary and sufficient, as in the coefficient part of (6.40). -/
theorem curve_center_threshold (p : ℕ) (hp : 1<p) (M F : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (front : ∀ v ∈ projectedRegion (polyhedron p M F) D d e, 1 ≤ v.1)
    (contact : ∃ x ∈ polyhedron p M F, x 0+x 1=D+d) :
    HasCurveCenterOrder p 1 M F ↔ 1 ≤ D+d := by
  rw [curve_center_order_iff p hp 1 (by decide)]
  constructor
  · intro h
    obtain ⟨x,hx,eq⟩ := contact
    exact eq ▸ h x hx
  · intro h x hx
    exact h.trans (curve_center_plane_bound axis front x hx)

/-- Construct the prepared divided equation at the exceptional chart of the
curve blowup. The characteristic polygon determines the shift and guarantees
the new boundary lower bound, so the construction can be iterated. -/
theorem exists_projected_curve_chart (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : MvPowerSeries (Fin 3) k) (D d e : ℝ) (prep : IsPolyhedronPrepared p M F)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1) (threshold : 1 ≤ D+d)
    (bounds : ∀ v ∈ projectedRegion (polyhedron p M F) D d e, 1 ≤ v.1 ∧ 0 ≤ v.2) :
    HasCurveCenterOrder p 1 M F ∧ ∃ M' F' : MvPowerSeries (Fin 3) k,
      subst (chartVariable {0} 1) M=X 1^(p-1)*M' ∧ subst (chartVariable {0} 1) F=X 1^p*F' ∧
      IsPolyhedronPrepared p M' F' ∧ (∀ y ∈ polyhedron p M' F', D+d-1 ≤ y 1) ∧
      ∀ v : ℝ × ℝ, v ∈ projectedRegion (polyhedron p M' F') D (D+d-1) e ↔
        (v.1+1,v.2) ∈ projectedRegion (polyhedron p M F) D d e := by
  have hp := (Fact.out : p.Prime).one_lt
  have plane := curve_center_plane_bound axis (fun v hv => (bounds v hv).1)
  have order := (curve_center_order_iff p hp 1 (by decide) M F).mpr (fun x hx => threshold.trans (plane x hx))
  obtain ⟨m,f,l,c,prepared,_⟩ := exists_minimal_strict_transform p {0} 1 (by decide) M F order.1 order.2 prep
  refine ⟨order,m,f,l,c,prepared,?_,curve_center_polygon_shift p hp M F m f D d e l c bounds⟩
  intro y hy
  obtain ⟨x,hx,le⟩ := (mem_strict_transform_polyhedron_iff {0} 1 (by decide) p hp M F m f l c y).mp hy
  have lb := le 1
  simp [chartPoint] at lb
  linarith [plane x hx]

end Resolution.ArtinSchreier
