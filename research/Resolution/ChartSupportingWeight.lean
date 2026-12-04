import research.Resolution.SourceFaceProjection

/-! Reading a supporting weight back from the projected polygon after
a point blowup, including source exponents outside the projection domain. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp
variable {k : Type*} [Field k]

theorem chart_weight_real (w : Fin 2 → ℕ) (b : Fin 2 →₀ ℕ) :
    (weight w b:ℝ)=(w 0:ℝ)*b 0+w 1*b 1 := by
  rw [weight_eq_sum,Fin.sum_univ_two]
  change ((b 0*w 0+b 1*w 1:ℕ):ℝ)=_
  push_cast
  ring

/-- A lower bound on the projected sum and the total degree gives the
supporting half-space for every source exponent, including x₀ ≥ D. -/
theorem source_support_of_projected_sum {K : Set (Fin 3 → ℝ)} (D d e s : ℝ)
    (sn : 0 ≤ s) (total : ∀ x ∈ K, D+d+e ≤ x 0+x 1+x 2)
    (face : s+1 ∈ lowerBounds ((fun u : ℝ × ℝ => u.1+u.2) '' projectedRegion K D d e)) :
    ∀ x ∈ K, s*(D-x 0)+(D+d+e-1) ≤ x 0+x 1+x 2-1 := by
  intro x hx
  by_cases small : x 0 < D
  · let u := ((x 1-d)/(D-x 0),(x 2-e)/(D-x 0))
    have hu : u ∈ projectedRegion K D d e := ⟨x,hx,small,le_rfl,le_rfl⟩
    have h := face (Set.mem_image_of_mem (fun v : ℝ × ℝ => v.1+v.2) hu)
    change s+1 ≤ (x 1-d)/(D-x 0)+(x 2-e)/(D-x 0) at h
    rw [← add_div] at h
    linarith only [(le_div_iff₀ (sub_pos.mpr small)).mp h]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos sn (sub_nonpos.mpr (le_of_not_gt small)),total x hx]

/-- A real supporting inequality on the source gives the integral weight
inequality on every coefficient of the divided exceptional chart. A strict
source inequality remains strict. -/
theorem exceptional_chart_weight (q : ℕ) (pos : 0 < q) (F : MvPowerSeries (Fin 3) k)
    (h : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables F=X 1^q*h)
    (w : Fin 2 → ℕ) (s D E : ℝ) (slope : s*w 1=w 0)
    (b : Fin 2 →₀ ℕ) (active : coeff b h ≠ 0) :
    ∃ v, coeff v F ≠ 0 ∧
      let x := exponentPoint q v
      let diff := x 0+x 1+x 2-1-(s*(D-x 0)+E)
      (weight w b:ℝ)-(q:ℝ)*((w 0:ℝ)*D+w 1*E)=(q:ℝ)*w 1*diff := by
  obtain ⟨v,hv,first,total⟩ := exceptional_source_exponent q F h pull b active
  refine ⟨v,hv,?_⟩
  dsimp only
  have sm : (v 0:ℝ)+v 1+v 2=q+b 1 := by
    rw [degree_eq_sum,Fin.sum_univ_three] at total
    exact_mod_cast total
  have qp : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  rw [chart_weight_real,← first]
  simp only [exponentPoint]
  field_simp [qp]
  rw [← slope]
  linear_combination - (w 1:ℝ) * sm

end Resolution.ArtinSchreier
