import research.Resolution.ClosedPointGamma

/-! The monomial linear face in the translated Artin–Schreier point chart,
as in Cossart–Piltant (6.23)–(6.24). -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k : Type*} [Field k]

/-- A single term of the linear initial form gives exactly a monomial
coefficient on the exceptional line, even in the presence of higher terms. -/
theorem exceptional_monomial_slice (q : ℕ) (M : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables M = X 1^q*g)
    (i j t : ℕ) (fit : q ≤ i+j+t)
    (isolated : ∀ b s : ℕ, b+s=j+t → s ≠ t → coeff (spaceIndex i b s) M = 0) :
    coeff (planeIndex i (i+j+t-q)) g = Polynomial.C (coeff (spaceIndex i j t) M)*Polynomial.X^t := by
  ext s
  rw [(strict_exceptional_slice q M g pull i _).1 s,Polynomial.coeff_C_mul_X_pow]
  by_cases eq : s=t
  · subst s
    rw [if_pos (by omega),if_pos rfl,show q+(i+j+t-q)-i-t=j by omega]
  · rw [if_neg eq]
    split_ifs with hs
    · exact isolated _ s (by omega) eq
    · rfl

/-- The convex hull of the local exponent polyhedra of both coefficients
of an Artin–Schreier equation over the completed exceptional line. -/
def localEquationPolyhedron {S : Type*} [CommRing S] [IsLocalRing S] (p : ℕ)
    (M F : MvPowerSeries (Fin 2) S) : Set (Fin 3 → ℝ) :=
  convexHull ℝ (localCoefficientPolyhedron (p-1) M ∪ localCoefficientPolyhedron p F)

theorem local_equation_third_nonneg {S : Type*} [CommRing S] [IsLocalRing S] (p : ℕ)
    (M F : MvPowerSeries (Fin 2) S) (x : Fin 3 → ℝ) (hx : x ∈ localEquationPolyhedron p M F) : 0 ≤ x 2 := by
  have cv : Convex ℝ {x : Fin 3 → ℝ | 0 ≤ x 2} := by
    intro x hx y hy a b ha hb _
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have pos (r : ℕ) (w : MvPowerSeries (Fin 2) S) : localCoefficientPolyhedron r w ⊆ {x | 0 ≤ x 2} := by
    intro x hx
    apply hx _ cv (fun a b le ha => ha.trans (le 2))
    intro i m n _ _
    change 0 ≤ (n:ℝ)/r
    positivity
  exact convexHull_min (Set.union_subset (pos _ _) (pos _ _)) cv hx

/-- A common bound for the chart exponents of either nonleading coefficient. -/
private theorem coefficient_chart_support {S : Type*} [CommRing S] [IsLocalRing S]
    (φ : Polynomial k →+* S) (q : ℕ) (hq : 0 < q) (M : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables M = X 1^q*g)
    (K : Set (Fin 3 → ℝ)) (embed : polyhedron q 0 M ⊆ K) (D d e B : ℝ) (one : 1 ≤ B)
    (total : ∀ x ∈ K, D+d+e ≤ x 0+x 1+x 2)
    (lower : B ∈ lowerBounds ((fun u : ℝ × ℝ => u.1+u.2) '' projectedRegion K D d e)) :
    ∀ x ∈ localCoefficientPolyhedron q (map φ g), (B-1)*(D-x 0) ≤ x 1-(D+d+e-1) := by
  apply local_coefficient_support q hq _ _ _ _ (sub_nonneg.mpr one)
  · apply exceptional_exponent_lower_bound _ q hq M g pull
    intro x hx
    simpa using total x (embed hx)
  · apply original_chart_abscissa_bound _ q hq M g pull
    rintro _ ⟨u,⟨x,hx,small,h1,h2⟩,rfl⟩
    exact lower ⟨u,⟨x,embed hx,small,h1,h2⟩,rfl⟩

private theorem convex_supporting_region (A D E : ℝ) :
    Convex ℝ {x : Fin 3 → ℝ | A*(D-x 0) ≤ x 1-E} := by
  intro y hy z hz a b ha hb sum
  change A*(D-(a*y 0+b*z 0)) ≤ a*y 1+b*z 1-E
  change A*(D-y 0) ≤ y 1-E at hy
  change A*(D-z 0) ≤ z 1-E at hz
  linear_combination (norm := ring_nf) a*hy + b*hz - (A*D+E)*sum
  exact le_rfl

private theorem unit_order_zero {S : Type*} [CommRing S] [IsLocalRing S] {c : S} (unit : IsUnit c) :
    IsGreatest {n : ℕ | c ∈ maximalIdeal S^n} 0 := by
  refine ⟨by simp,?_⟩
  intro n mem
  by_contra! pos
  exact ((mem_maximalIdeal _).mp (Ideal.pow_le_self pos.ne' mem)) unit

/-- At a monomial linear face with exponent i<(p−1)D the lowest projected
point is (B−1,0). Its ordinate stays zero under every translation of Z.
The result applies to any local coefficient ring where T is a unit. -/
theorem translated_linear_face (p : ℕ) (hp : 1 < p) (M F : MvPowerSeries (Fin 3) k)
    (g h : MvPowerSeries (Fin 2) (Polynomial k))
    (lin : subst exceptionalVariables M = X 1^(p-1)*g) (con : subst exceptionalVariables F = X 1^p*h)
    (D d e B : ℝ) (one : 1 ≤ B)
    (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (lower : B ∈ lowerBounds ((fun u : ℝ × ℝ => u.1+u.2) '' projectedRegion (polyhedron p M F) D d e))
    (i j t : ℕ) (fit : p-1 ≤ i+j+t) (front : 0 < ((p-1 : ℕ):ℝ)*D-i)
    (face : ((j:ℝ)+t-(p-1 : ℕ)*(d+e))/(((p-1 : ℕ):ℝ)*D-i) = B)
    (nz : coeff (spaceIndex i j t) M ≠ 0)
    (isolated : ∀ b s : ℕ, b+s=j+t → s ≠ t → coeff (spaceIndex i b s) M = 0)
    {S : Type*} [CommRing S] [IsLocalRing S]
    (φ : Polynomial k →+* S) (off : IsUnit (φ Polynomial.X)) :
    let polygon := fun z : MvPowerSeries (Fin 2) S =>
      projectedRegion (localEquationPolyhedron p (map φ g) (map φ h-z^p+map φ g*z)) D (D+d+e-1) 0
    IsLeast (Prod.fst '' polygon 0) (B-1) ∧
      IsGreatest (⋃ z, lowerBounds (Prod.fst '' polygon z)) (B-1) ∧
      ∀ z, IsLeast (faceOrdinates (polygon z) (B-1)) 0 := by
  intro polygon
  let q := p-1
  let m := i+j+t-q
  let E := D+d+e-1
  let A := B-1
  have qp : 0 < q := Nat.sub_pos_of_lt hp
  have fac := exceptional_monomial_slice q M g lin i j t fit isolated
  have unit : IsUnit (coeff (planeIndex i m) (map φ g)) := by
    rw [coeff_map,show coeff (planeIndex i m) g = _ from fac,map_mul,map_pow]
    exact (((isUnit_iff_ne_zero.mpr nz).map (Polynomial.C : k →+* Polynomial k)).map φ).mul (off.pow t)
  have fixed : ((m:ℝ)-q*E)/((q:ℝ)*D-i) = A := by
    have sum : (q+m-i : ℕ) = j+t := by dsimp [q,m]; omega
    have fit' : i ≤ q+m := by dsimp [q,m]; omega
    change _ = B-1
    rw [← face,← abscissa_change_for_slice q i m D d e fit' front,sum,Nat.cast_add]
  have linMem : polyhedron q 0 M ⊆ polyhedron p M F := by
    intro x hx K cv up ml _
    exact hx K cv up (by simp) ml
  have conMem : polyhedron p 0 F ⊆ polyhedron p M F := by
    intro x hx K cv up _ fc
    exact hx K cv up (by simp) fc
  have hL := coefficient_chart_support φ q qp M g lin _ linMem D d e B one total lower
  have hF := coefficient_chart_support φ p (by omega) F h con _ conMem D d e B one total lower
  have start : A ∈ lowerBounds (Prod.fst '' polygon 0) := by
    rintro _ ⟨w,⟨x,hx,lt,h1,_⟩,rfl⟩
    change x ∈ convexHull ℝ (_ ∪ localCoefficientPolyhedron p (map φ h-0^p+map φ g*0)) at hx
    rw [zero_pow (by omega : p ≠ 0),sub_zero,mul_zero,add_zero] at hx
    have bound : A*(D-x 0) ≤ x 1-E := convexHull_min (Set.union_subset hL hF) (convex_supporting_region A D E) hx
    exact ((le_div_iff₀ (sub_pos.mpr lt)).mpr bound).trans h1
  have survives (z : MvPowerSeries (Fin 2) S) : (A,0) ∈ polygon z := by
    have point := local_order_projected_point q qp D E (map φ g) i m 0 front unit.ne_zero (unit_order_zero unit)
    rw [fixed] at point
    simp only [Nat.cast_zero,zero_div] at point
    obtain ⟨x,hx,lt,h1,h2⟩ := point
    exact ⟨x,subset_convexHull ℝ _ (Or.inl hx),lt,h1,h2⟩
  have nonnegative (z : MvPowerSeries (Fin 2) S) {y : ℝ} (mem : (A,y) ∈ polygon z) : 0 ≤ y := by
    obtain ⟨x,hx,lt,_,h2⟩ := mem
    have hx2 := local_equation_third_nonneg _ _ _ x hx
    exact (div_nonneg (by simpa using hx2) (sub_pos.mpr lt).le).trans h2
  refine ⟨⟨⟨_,survives 0,rfl⟩,start⟩,⟨Set.mem_iUnion.mpr ⟨0,start⟩,?_⟩,?_⟩
  · intro a ha
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp ha
    exact hz ⟨_,survives z,rfl⟩
  · intro z
    exact ⟨survives z,fun _ hy => nonnegative z hy⟩

/-- Realization of the monomial linear-face calculation in the completed
chart of every closed exceptional point away from T=0. -/
theorem completed_monomial_linear_face (p : ℕ) [Fact p.Prime] [CharP k p]
    (M F : MvPowerSeries (Fin 3) k) (om : ((p-1 : ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (D d e : ℝ) (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (i j t : ℕ) (fit : p-1 ≤ i+j+t) (front : 0 < ((p-1 : ℕ):ℝ)*D-i)
    (nz : coeff (spaceIndex i j t) M ≠ 0)
    (isolated : ∀ b s : ℕ, b+s=j+t → s ≠ t → coeff (spaceIndex i b s) M = 0)
    (face : IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' projectedRegion (polyhedron p M F) D d e)
      (((j:ℝ)+t-(p-1 : ℕ)*(d+e))/(((p-1 : ℕ):ℝ)*D-i))) :
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' projectedRegion (polyhedron p M F) D d e)
    ∃ g h : MvPowerSeries (Fin 2) (Polynomial k),
      subst exceptionalVariables M = X 1^(p-1)*g ∧ subst exceptionalVariables F = X 1^p*h ∧
      ∀ (P : Polynomial k) (irr : Irreducible P), ¬ P ∣ Polynomial.X →
        let I := Ideal.span {P}
        letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
        let R := Localization.AtPrime I
        let S := AdicCompletion (maximalIdeal R) R
        let φ := (algebraMap R S).comp (algebraMap (Polynomial k) R)
        let polygon := fun z : MvPowerSeries (Fin 2) S =>
          projectedRegion (localEquationPolyhedron p (map φ g) (map φ h-z^p+map φ g*z)) D (D+d+e-1) 0
        IsLeast (Prod.fst '' polygon 0) (B-1) ∧
          IsGreatest (⋃ z, lowerBounds (Prod.fst '' polygon z)) (B-1) ∧
          ∀ z, IsLeast (faceOrdinates (polygon z) (B-1)) 0 := by
  intro B
  obtain ⟨g,lin⟩ := exists_exceptional_line_transform (p-1) M om
  obtain ⟨h,con⟩ := exists_exceptional_line_transform p F of'
  have one : 1 ≤ B := by
    rw [show B = _ from face.csInf_eq]
    obtain ⟨u,⟨x,hx,small,h1,h2⟩,eq⟩ := face.1
    rw [← eq]
    have sum := add_le_add h1 h2
    rw [← add_div] at sum
    refine le_trans ((le_div_iff₀ (sub_pos.mpr small)).mpr ?_) sum
    linarith only [total x hx]
  refine ⟨g,h,lin,con,fun P irr off => ?_⟩
  intro I R S φ polygon
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  have loc : IsUnit ((algebraMap (Polynomial k) R) Polynomial.X) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff R I _).mpr
    change Polynomial.X ∉ Ideal.span {P}
    rwa [Ideal.mem_span_singleton]
  exact translated_linear_face p (Fact.out : p.Prime).one_lt M F g h lin con D d e B one total
    (by rw [show B = _ from face.csInf_eq]; exact face.2) i j t fit front face.csInf_eq.symm nz isolated φ
    (loc.map (algebraMap R S))

end Resolution.ArtinSchreier
