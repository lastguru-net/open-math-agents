import research.Resolution.MixedExceptionalSuccessor
import research.Resolution.ArtinSchreierPolyhedron

/-! A common projected-ordinate comparison for pure and mixed p-covers,
with arbitrary formal linear coefficients beyond the projection center. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp IsLocalRing
variable {k k' : Type*} [Field k] [Field k']

/-- Each first exponent occurring in the new linear term already
occurred in the old one. This needs no assumption on its shape. -/
theorem successor_linear_exponent (p : ℕ) (M F : MvPowerSeries (Fin 3) k)
    (M' F' : MvPowerSeries (Fin 3) k') (q : ℕ) (step : IsMixedPointSuccessor p M F M' F' q)
    (v : Fin 3 →₀ ℕ) (nz : coeff v M' ≠ 0) : ∃ w, coeff w M ≠ 0 ∧ w 0=v 0 := by
  obtain ⟨g,h,P,irr,lin,_,_,c,t,mapped,_⟩ := step
  let d := planeIndex (v 0) (v 1)
  have active : coeff d g ≠ 0 := by
    intro zero
    have entry := congrArg (coeff d) mapped
    change c (coeff d (collectThirdVariable M'))=_ at entry
    rw [coeff_map,coeff_map,zero,map_zero,map_zero] at entry
    have vanish := (map_eq_zero_iff c c.injective).mp entry
    have co := congrArg (PowerSeries.coeff (v 2)) vanish
    change PowerSeries.coeff (v 2) (PowerSeries.mk (fun n => coeff (spaceIndex (v 0) (v 1) n) M'))=PowerSeries.coeff (v 2) (0 : PowerSeries k') at co
    rw [PowerSeries.coeff_mk,map_zero (PowerSeries.coeff (v 2)),show spaceIndex (v 0) (v 1) (v 2)=v from by ext i; fin_cases i <;> rfl] at co
    exact nz co
  obtain ⟨w,hw,first,_⟩ := exceptional_source_exponent (p-1) M g lin d active
  exact ⟨w,hw,first⟩

/-- A globally prepared p-cover satisfies the single-coordinate
preparation used on the first supporting face whenever the linear
coefficient is behind the center. -/
theorem prepared_first_coordinate (p : ℕ) [Fact p.Prime] [CharP k p] (M F : MvPowerSeries (Fin 3) k)
    (D : ℝ) (rear : ∀ u, coeff u M ≠ 0 → D ≤ exponentPoint (p-1) u 0) (prep : IsPolyhedronPrepared p M F) :
    IsPrepared p (single 0 ⌈D⌉₊) F := by
  intro u active
  have inside := prep u active
  let V := {x : Fin 3 → ℝ | D ≤ x 0}
  have cv : Convex ℝ V := by
    intro x hx y hy a b ha hb eq
    change D ≤ a*x 0+b*y 0
    calc D = a*D+b*D := by rw [← add_mul,eq,one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have le : D ≤ (u 0:ℝ) := inside V cv (fun _ _ l hx => hx.trans (l 0)) rear (by simp)
  intro j
  by_cases eq : j=0
  · subst j; simpa using Nat.ceil_le.mpr le
  · simp [single_eq_of_ne eq]

/-- Comparison on the complete exceptional line without requiring a
monomial boundary for the linear term. This includes M=0. -/
theorem general_point_chart_coefficients_and_congruences (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] (M F : MvPowerSeries (Fin 3) k)
    (prep : IsPolyhedronPrepared p M F) (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (D d e : ℝ) (rear : ∀ u, coeff u M ≠ 0 → D ≤ exponentPoint (p-1) u 0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (offset : ∃ h : ℤ, (p:ℝ)*(d+e)=h)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1) (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D) : ∀ e', PointChartComparedWithSeries p M F D d e e'
      (fun {_} _ _ P B β β' Y => HasOrdinateCoefficient p P.natDegree D (D+d+e-1) e e' (B-1) β β'
        (projectedWidth (projectedRegion (polyhedron p M F) D d e))
        (B-sInf (Prod.fst '' projectedRegion (polyhedron p M F) D d e))
        ((∀ x ∈ polyhedron p M F, e ≤ x 2) ∧ ¬ P ∣ Polynomial.X) Y ∧
        UnitOrdinateCongruences p P.natDegree D (D+d+e-1) e e' (B-1) β β') := by
  obtain ⟨N,dn⟩ := integral
  obtain ⟨h,hs⟩ := offset
  obtain ⟨w,v,pw,nz,front,linear,constant,balance⟩ := exists_prepared_supporting_weight p (Fact.out : p.Prime).one_lt M F
    D (d+e) N dn h hs rear (fun x hx => by linarith only [total x hx]) slice
  let b : Fin 3 →₀ ℕ := single 0 ⌈D⌉₊
  have left : D ≤ b 0 := by simpa [b] using Nat.le_ceil D
  have below : v 0<p*b 0 := by
    exact_mod_cast (show (v 0:ℝ)<p*(b 0:ℝ) by linarith only [front,mul_le_mul_of_nonneg_left left (Nat.cast_nonneg p)])
  exact contained_mixed_point_coefficients_and_congruences p M F b (prepared_first_coordinate p M F D rear prep) om of' w pw v nz below linear constant
    D d e ⟨N,dn⟩ front axis total balance

/-- Coefficient order and projection estimates at every closed point. -/
theorem general_point_chart_coefficients (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] (M F : MvPowerSeries (Fin 3) k)
    (prep : IsPolyhedronPrepared p M F) (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (D d e : ℝ) (rear : ∀ u, coeff u M ≠ 0 → D ≤ exponentPoint (p-1) u 0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (offset : ∃ h : ℤ, (p:ℝ)*(d+e)=h)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1) (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D) : ∀ e', PointChartComparedWithSeries p M F D d e e'
      (fun {_} _ _ P B β β' Y => HasOrdinateCoefficient p P.natDegree D (D+d+e-1) e e' (B-1) β β'
        (projectedWidth (projectedRegion (polyhedron p M F) D d e))
        (B-sInf (Prod.fst '' projectedRegion (polyhedron p M F) D d e))
        ((∀ x ∈ polyhedron p M F, e ≤ x 2) ∧ ¬ P ∣ Polynomial.X) Y) := by
  intro e'
  obtain ⟨g,h,lin,con,all⟩ := general_point_chart_coefficients_and_congruences p M F prep om of' D d e rear
    integral offset axis total slice e'
  exact ⟨g,h,lin,con,fun P irr z smaller bounded =>
    let result := all P irr z smaller bounded
    ⟨result.1,result.2.1⟩⟩

theorem general_point_chart_rows (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] (M F : MvPowerSeries (Fin 3) k)
    (prep : IsPolyhedronPrepared p M F) (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (D d e : ℝ) (rear : ∀ u, coeff u M ≠ 0 → D ≤ exponentPoint (p-1) u 0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (offset : ∃ h : ℤ, (p:ℝ)*(d+e)=h)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1) (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D) : ∀ e', PointChartComparedTo p M F D d e e' (ChartRowBound p e e') := by
  intro e'
  obtain ⟨g,h,lin,con,all⟩ := general_point_chart_coefficients p M F prep om of' D d e rear integral offset axis total slice e'
  refine ⟨g,h,lin,con,fun P irr z smaller bounded => ?_⟩
  obtain ⟨left,_,_,l,n,_,_,_,row,_⟩ := all P irr z smaller bounded
  exact ⟨left,l,n,row⟩

/-- The common projected-ordinate comparison in a fixed projection. -/
theorem general_point_chart_beta (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] (M F : MvPowerSeries (Fin 3) k)
    (prep : IsPolyhedronPrepared p M F) (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (D d e : ℝ) (rear : ∀ u, coeff u M ≠ 0 → D ≤ exponentPoint (p-1) u 0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (offset : ∃ h : ℤ, (p:ℝ)*(d+e)=h)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1) (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D) : PointChartBetaComparison p M F D d e := by
  obtain ⟨g,h,lin,con,all⟩ := general_point_chart_rows p M F prep om of' D d e rear integral offset axis total slice e
  refine ⟨g,h,lin,con,fun P irr z smaller bounded => ?_⟩
  obtain ⟨left,row⟩ := all P irr z smaller bounded
  exact ⟨left,row.sameProjection⟩

end Resolution.ArtinSchreier
