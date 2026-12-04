import research.Resolution.SignedFaceDegree
import research.Resolution.ClosedPointGamma
import research.Resolution.FirstFaceContainment

/-! The ordinate comparisons in Cossart–Piltant Propositions 6.8 and
6.11 for pure covers at closed points of the exceptional affine line. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k : Type*} [Field k]

/-- Changing only the projection height preserves every first coordinate. -/
theorem first_projection_independent (K : Set (Fin 3 → ℝ)) (D d e e' : ℝ) :
    Prod.fst '' projectedRegion K D d e=Prod.fst '' projectedRegion K D d e' := by
  have move (a b : ℝ) : Prod.fst '' projectedRegion K D d a ⊆ Prod.fst '' projectedRegion K D d b := by
    rintro _ ⟨u,⟨x,hx,small,h₁,_⟩,rfl⟩
    exact ⟨(u.1,(x 2-b)/(D-x 0)),⟨x,hx,small,h₁,le_rfl⟩,rfl⟩
  exact Set.Subset.antisymm (move e e') (move e' e)

/-- On a vertical section a total-order lower bound supplies a lower
bound on the ordinate, also with a positive projection height. -/
theorem section_bddBelow_of_total {K : Set (Fin 3 → ℝ)} (D d e A : ℝ)
    (total : ∀ x ∈ K, D+d+e ≤ x 0+x 1+x 2) :
    BddBelow (faceOrdinates (projectedRegion K D d e) A) := by
  refine ⟨1-A,?_⟩
  rintro y ⟨x,hx,small,h₁,h₂⟩
  have bound : 1 ≤ (x 1-d)/(D-x 0)+(x 2-e)/(D-x 0) := by
    rw [← add_div]
    exact (le_div_iff₀ (sub_pos.mpr small)).mpr (by linarith only [total x hx])
  change _ ≤ A at h₁
  change _ ≤ y at h₂
  linarith

/-- In a pure cover one supporting coefficient survives at every closed
point under every completed translation. With the projection height
unchanged its ordinate is at most the old beta, strictly so over a
nontrivial residue extension whenever pe+(pD-i)beta>1. The very same
coefficient controls arbitrarily shifted projections. -/
theorem pure_point_ordinate_descent (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (F : MvPowerSeries (Fin 3) k) (clean : ∀ v, coeff (p • v) F=0) (ord : (p:ℕ∞) ≤ F.order)
    (D d e : ℝ) (axis : ∀ x ∈ polyhedron p 0 F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p 0 F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p 0 F, x 0<D) :
    let Q := projectedRegion (polyhedron p 0 F) D d e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    let β := sInf (faceOrdinates Q (sInf (Prod.fst '' Q)))
    let E := D+d+e-1
    ∃ (g : MvPowerSeries (Fin 2) (Polynomial k)) (i : ℕ), subst exceptionalVariables F=X 1^p*g ∧
      let L := (p:ℝ)*D-i
      0<L ∧ ∀ (P : Polynomial k) (irr : Irreducible P), 0<P.natDegree →
        let I := Ideal.span {P}
        letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
        let R := Localization.AtPrime I
        let S := AdicCompletion (maximalIdeal R) R
        let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
        let K := fun z : MvPowerSeries (Fin 2) S => localCoefficientPolyhedron p (h-z^p)
        let region := fun z t => projectedRegion (K z) D E t
        ∀ z, ∃ n : ℕ, (n:ℝ) ≤ p*e+L*β ∧
          (1<P.natDegree → 1<p*e+L*β → (n:ℝ)<p*e+L*β) ∧
          (∀ t, (B-1,((n:ℝ)-p*t)/L) ∈ region z t) ∧
          (K z ⊆ K 0 → ∀ t, IsLeast (Prod.fst '' region z t) (B-1)) := by
  intro Q B β E
  have pos := (Fact.out : p.Prime).pos
  obtain ⟨g,pull⟩ := exists_exceptional_line_transform p F ord
  obtain ⟨i,m,front,nz,fixed,face,one,top⟩ := pure_supporting_full_degree p pos F g pull ord D d e axis total slice
  let L := (p:ℝ)*D-i
  let H := coeff (planeIndex i m) g
  refine ⟨g,i,pull,front,fun P irr deg => ?_⟩
  intro I R S h K region z
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  have bounded := completed_full_degree p g i m nz
    (fun di dm => exceptional_slice_not_pth_power p F clean g pull i m di dm nz) P irr deg z
  let c := coeff (planeIndex i m) (h-z^p)
  have cn : c ≠ 0 := by
    intro eq
    have high : c ∈ maximalIdeal S^(H.natDegree+1) := eq ▸ Ideal.zero_mem _
    exact (Nat.not_succ_le_self _) (bounded _ high).1
  obtain ⟨n,on⟩ := exists_greatest_local_order_of_bound c 1 H.natDegree (by norm_num) (by
    intro n hn
    rw [div_one]
    exact_mod_cast (bounded n hn).1)
  have bound := bounded n on.1
  have weak : (n:ℝ) ≤ H.natDegree := by exact_mod_cast bound.1
  have cap : (H.natDegree:ℝ) ≤ p*e+L*β := top
  have hit (t : ℝ) : (B-1,((n:ℝ)-p*t)/L) ∈ region z t := by
    have point := local_order_projected_point_shift p pos D E t (h-z^p) i m n front cn on
    rwa [show ((m:ℝ)-p*E)/((p:ℝ)*D-i)=B-1 from fixed] at point
  refine ⟨n,weak.trans cap,?_,hit,?_⟩
  · intro nonrat big
    by_cases large : 1<H.natDegree
    · exact lt_of_lt_of_le (by exact_mod_cast (bound.2 nonrat large)) cap
    · have small : (H.natDegree:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt large
      exact (weak.trans small).trans_lt big
  · intro incl t
    have start : B-1 ∈ lowerBounds (Prod.fst '' region 0 0) := by
      let j := algebraMap (Polynomial k) R
      let l := algebraMap R S
      change B-1 ∈ lowerBounds (Prod.fst '' localProjectedRegion p D E (h-(0:MvPowerSeries (Fin 2) S)^p))
      rw [zero_pow pos.ne',sub_zero,show h=map (l.comp j) g from MvPowerSeries.map_map _ _ _]
      apply local_projected_abscissa_bound p pos D E _ _ (sub_nonneg.mpr one)
      · apply exceptional_exponent_lower_bound _ p pos F g pull E
        intro x hx
        simpa [E] using total x hx
      · exact original_chart_abscissa_bound _ p pos F g pull D d e B face.2
    refine ⟨⟨_,hit t,rfl⟩,?_⟩
    rw [show Prod.fst '' region z t=Prod.fst '' region z 0 from first_projection_independent (K z) D E t 0]
    rintro _ ⟨w,⟨x,hx,small,h₁,h₂⟩,rfl⟩
    exact start (show w.1 ∈ Prod.fst '' region 0 0 from ⟨w,⟨x,incl hx,small,h₁,h₂⟩,rfl⟩)

/-- For a prepared chart with the same projection height, beta cannot
increase. In the signed projection beta falls at every nontrivial residue
extension if positive. In the ordinary projection the strict conclusion
holds for beta greater than one. -/
theorem pure_point_beta_comparison (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (F : MvPowerSeries (Fin 3) k) (clean : ∀ v, coeff (p • v) F=0) (ord : (p:ℕ∞) ≤ F.order)
    (D d e : ℝ) (axis : ∀ x ∈ polyhedron p 0 F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p 0 F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p 0 F, x 0<D) (integral : ∃ N : ℕ, (p:ℝ)*D=N) :
    let Q := projectedRegion (polyhedron p 0 F) D d e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    let β := sInf (faceOrdinates Q (sInf (Prod.fst '' Q)))
    let E := D+d+e-1
    ∃ g : MvPowerSeries (Fin 2) (Polynomial k), subst exceptionalVariables F=X 1^p*g ∧
      ∀ (P : Polynomial k) (irr : Irreducible P), 0<P.natDegree →
        let I := Ideal.span {P}
        letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
        let R := Localization.AtPrime I
        let S := AdicCompletion (maximalIdeal R) R
        let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
        let K := fun z : MvPowerSeries (Fin 2) S => localCoefficientPolyhedron p (h-z^p)
        let region := fun z => projectedRegion (K z) D E e
        ∀ z, K z ⊆ K 0 → BddBelow (faceOrdinates (region z) (B-1)) →
          let β' := sInf (faceOrdinates (region z) (sInf (Prod.fst '' region z)))
          IsLeast (Prod.fst '' region z) (B-1) ∧ β' ≤ β ∧
          (1<P.natDegree → 0 ≤ β → 1<p*e+β → β'<β) := by
  intro Q B β E
  obtain ⟨g,i,pull,front,each⟩ := pure_point_ordinate_descent p F clean ord D d e axis total slice
  let L := (p:ℝ)*D-i
  obtain ⟨N,hn⟩ := integral
  have si : i<N := by exact_mod_cast (show (i:ℝ)<N by rw [← hn]; linarith only [front])
  have one : 1 ≤ L := by
    have le : (i:ℝ)+1 ≤ N := by exact_mod_cast si
    dsimp [L]; linarith only [hn,le]
  refine ⟨g,pull,fun P irr deg => ?_⟩
  intro I R S h K region z smaller low β'
  obtain ⟨n,cap,strict,hit,first⟩ := each P irr deg z
  have left := first smaller e
  have y : ((n:ℝ)-p*e)/L ∈ faceOrdinates (region z) (B-1) := hit e
  have b : β' ≤ ((n:ℝ)-p*e)/L := by
    dsimp only [β']; rw [left.csInf_eq]; exact csInf_le low y
  refine ⟨left,b.trans ((div_le_iff₀ (show 0<L from front)).mpr (by linarith only [cap])),?_⟩
  intro extension nn large
  have max : 1 < p*e+L*β := large.trans_le (by linarith only [le_mul_of_one_le_left nn one])
  have cut := strict extension max
  exact b.trans_lt ((div_lt_iff₀ (show 0<L from front)).mpr (by linarith only [cut]))

end Resolution.ArtinSchreier
