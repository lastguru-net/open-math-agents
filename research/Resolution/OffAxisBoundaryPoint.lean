import research.Resolution.OrdinarySignedPointChart
import research.Resolution.PreparedMixedPointGamma

/-! Leaving the three-boundary locus at a closed point of the exceptional line. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp
variable {k k' : Type*} [Field k] [Field k']

/-- Increasing the ordinate of the projection center strictly decreases the
ordinate on the leftmost vertical face. Its abscissa is independent of that height. -/
theorem projected_ordinate_strict_of_height (p : ℕ) (M F : MvPowerSeries (Fin 3) k) (D d a b : ℝ)
    (ab : a<b) (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p M F, D+d+b ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D) :
    let P := fun e => projectedRegion (polyhedron p M F) D d e
    let β := fun e => sInf (faceOrdinates (P e) (sInf (Prod.fst '' P e)))
    β b < β a := by
  intro P β
  have total' (x) (hx : x ∈ polyhedron p M F) : D+d+a ≤ x 0+x 1+x 2 := by linarith only [ab,total x hx]
  obtain ⟨x,hx,front,_,first,least⟩ := projected_vertical_vertex p M F D d a axis total' slice
  obtain ⟨_,_,_,_,_,lower⟩ := projected_vertical_vertex p M F D d b axis total slice
  have equal := first_projection_independent (polyhedron p M F) D d a b
  rw [equal] at first
  have member : (x 2-b)/(D-x 0) ∈ faceOrdinates (P b) (sInf (Prod.fst '' P b)) :=
    ⟨x,hx,front,first.le,le_rfl⟩
  exact (csInf_le ⟨_,lower.2⟩ member).trans_lt ((div_lt_div_of_pos_right (sub_lt_sub_left ab _) (sub_pos.mpr front)).trans_eq least.csInf_eq.symm)

/-- At an off-axis point on the exceptional line the new integer invariant is
bounded by one plus the old polygon's integral width. Over a nontrivial residue
extension the inequality is strict whenever the old width is at least one.
Both conclusions allow a signed projection at the new point. -/
theorem off_axis_boundary_point_estimates (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p]
    (M F : MvPowerSeries (Fin 3) k) (M' F' : MvPowerSeries (Fin 3) k') (q : ℕ)
    (step : IsMixedPointOver p M F M' F' (fun P => P.natDegree=q ∧ ¬ P ∣ Polynomial.X))
    (prep : IsPolyhedronPrepared p M F) (prep' : IsPolyhedronPrepared p M' F')
    (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (D d e e' : ℝ) (height : 0 ≤ e')
    (rear : ∀ u, coeff u M ≠ 0 → D ≤ exponentPoint (p-1) u 0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (offset : ∃ h : ℤ, (p:ℝ)*(d+e)=h)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2)
    (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D)
    (axis' : ∀ x ∈ polyhedron p M' F', D+d+e-1 ≤ x 1)
    (total' : ∀ x ∈ polyhedron p M' F', D+(D+d+e-1)+e' ≤ x 0+x 1+x 2) :
    let Q := projectedRegion (polyhedron p M F) D d e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    let Q' := projectedRegion (polyhedron p M' F') D (D+d+e-1) e'
    let β' := sInf (faceOrdinates Q' (sInf (Prod.fst '' Q')))
    IsLeast (Prod.fst '' Q') (B-1) ∧ pointChartGamma e' β' ≤ 1+⌊projectedWidth Q⌋₊ ∧
      (1 ≤ projectedWidth Q → 1<q → pointChartGamma e' β' < 1+⌊projectedWidth Q⌋₊) ∧
      (e'=0 → β' ≤ 1+(⌊projectedWidth Q/q⌋₊:ℝ)) ∧
      (e'=0 → (∃ n : ℕ, D=n) → projectedWidth Q ≤ 1 → β'<2) ∧
      (e'=1/(p:ℝ) → β' ≤ projectedWidth Q/q) := by
  intro Q B Q' β'
  obtain ⟨N,dn⟩ := integral
  obtain ⟨j,hj⟩ := offset
  obtain ⟨w,v,pw,nz,front,linear,constant,balance⟩ := exists_prepared_supporting_weight p (Fact.out : p.Prime).one_lt M F
    D (d+e) N dn j hj rear (fun x hx => by linarith only [total x hx]) slice
  let b : Fin 3 →₀ ℕ := single 0 ⌈D⌉₊
  have left : D ≤ b 0 := by simpa [b] using Nat.le_ceil D
  have below : v 0<p*b 0 := by
    exact_mod_cast (show (v 0:ℝ)<p*(b 0:ℝ) by linarith only [front,mul_le_mul_of_nonneg_left left (Nat.cast_nonneg p)])
  obtain ⟨g,h,lin,con,all⟩ := contained_mixed_point_gamma_heights p M F b (prepared_first_coordinate p M F D rear prep)
    om of' w pw v nz below linear constant D d e ⟨N,dn⟩ front bounds balance
  obtain ⟨P,irr,⟨rfl,off⟩,z,smaller,actual⟩ := step.realizes_coefficients g h lin con
    (fun t => polyhedron_subset_of_prepared p M' F' t prep')
  have result := all P irr irr.natDegree_pos off z smaller
  dsimp only at actual result
  rw [actual] at result
  let Q₀ := projectedRegion (polyhedron p M' F') D (D+d+e-1) 0
  let β₀ := sInf (faceOrdinates Q₀ (sInf (Prod.fst '' Q₀)))
  obtain ⟨first,nonempty,cap,bound,drop,_,_,integer,shift⟩ := result
  change IsLeast (Prod.fst '' Q₀) (B-1) at first
  rw [← first.csInf_eq] at bound drop cap integer
  have eq := first_projection_independent (polyhedron p M' F') D (D+d+e-1) 0 e'
  have compare : pointChartGamma e' β' ≤ max 1 ⌈β₀⌉₊ := by
    rcases height.eq_or_lt with same|pos
    · simp [← same,pointChartGamma,β',Q',β₀,Q₀]
    · obtain ⟨y,x,hx,lt,_,_⟩ := nonempty
      have strict := projected_ordinate_strict_of_height p M' F' D (D+d+e-1) 0 e' pos axis' total' ⟨x,hx,lt⟩
      simpa only [pointChartGamma,if_neg pos.ne'] using signed_gamma_le_ordinary_of_lt strict
  have minimum : IsLeast (Prod.fst '' Q') (B-1) := eq ▸ first
  refine ⟨minimum,compare.trans bound,fun w hq => compare.trans_lt (drop w hq),?_,?_,?_⟩
  · intro same
    simpa only [β',Q',same] using cap
  · intro same hn width
    simpa only [β',Q',same] using integer hn width
  · intro signed
    obtain ⟨y,hit,le⟩ := shift e'
    have low := section_bddBelow_of_total D (D+d+e-1) e' (B-1) total'
    have upper := csInf_le low (show y ∈ faceOrdinates Q' (B-1) from hit)
    change sInf (faceOrdinates Q' _) ≤ _
    rw [minimum.csInf_eq]
    exact upper.trans (by simpa only [signed,mul_one_div_cancel (show (p:ℝ)≠0 by exact_mod_cast (Fact.out : p.Prime).ne_zero),
      sub_self,zero_div,zero_add] using le)

theorem off_axis_boundary_point_gamma (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p]
    (M F : MvPowerSeries (Fin 3) k) (M' F' : MvPowerSeries (Fin 3) k') (q : ℕ)
    (step : IsMixedPointOver p M F M' F' (fun P => P.natDegree=q ∧ ¬ P ∣ Polynomial.X))
    (prep : IsPolyhedronPrepared p M F) (prep' : IsPolyhedronPrepared p M' F')
    (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (D d e e' : ℝ) (height : 0 ≤ e')
    (rear : ∀ u, coeff u M ≠ 0 → D ≤ exponentPoint (p-1) u 0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (offset : ∃ h : ℤ, (p:ℝ)*(d+e)=h)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2)
    (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D)
    (axis' : ∀ x ∈ polyhedron p M' F', D+d+e-1 ≤ x 1)
    (total' : ∀ x ∈ polyhedron p M' F', D+(D+d+e-1)+e' ≤ x 0+x 1+x 2) :
    let Q := projectedRegion (polyhedron p M F) D d e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    let Q' := projectedRegion (polyhedron p M' F') D (D+d+e-1) e'
    let β' := sInf (faceOrdinates Q' (sInf (Prod.fst '' Q')))
    IsLeast (Prod.fst '' Q') (B-1) ∧ pointChartGamma e' β' ≤ 1+⌊projectedWidth Q⌋₊ ∧
      (1 ≤ projectedWidth Q → 1<q → pointChartGamma e' β' < 1+⌊projectedWidth Q⌋₊) := by
  obtain ⟨a,le,drop,_⟩ := off_axis_boundary_point_estimates p M F M' F' q step prep prep' om of' D d e e' height
    rear integral offset bounds total slice axis' total'
  exact ⟨a,le,drop⟩

end Resolution.ArtinSchreier
