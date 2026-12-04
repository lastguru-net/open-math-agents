import research.Resolution.LocalCoefficientPolygon

/-! The case 2 to case 1 bound for a pure cover in the second point chart,
with gamma and beta calculated on the projected convex Newton polygon. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k : Type*} [Field k]

/-- In the three-boundary to two-boundary transition, the ordinate estimate
gives strict integer descent at every point of degree at least two if C≥1. -/
theorem gamma_of_residue_degree (β C : ℝ) (q : ℕ) (degree : 0 < q) (cap : β ≤ 1+(⌊C/q⌋₊:ℝ)) :
    max 1 ⌈β⌉₊ ≤ 1+⌊C⌋₊ ∧ (1 ≤ C → 1 < q → max 1 ⌈β⌉₊ < 1+⌊C⌋₊) := by
  have pd : (1:ℝ) ≤ q := by exact_mod_cast degree
  have beta : max 1 ⌈β⌉₊ ≤ 1+⌊C/q⌋₊ := max_le (by omega) (Nat.ceil_le.mpr (by simpa using cap))
  constructor
  · have le : ⌊C/q⌋₊ ≤ ⌊C⌋₊ := by
      by_cases cn : 0 ≤ C
      · exact Nat.floor_mono (div_le_self cn pd)
      · rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge cn) (by positivity))]
        exact Nat.zero_le _
    omega
  · intro big extension
    have N : 1 ≤ ⌊C⌋₊ := by exact (Nat.one_le_floor_iff C).mpr big
    have NN : (1:ℝ) ≤ ⌊C⌋₊ := by exact_mod_cast N
    have qq : (2:ℝ) ≤ q := by exact_mod_cast extension
    have lt : C/q < (⌊C⌋₊:ℝ) := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<q)).mpr
      have twice := mul_le_mul_of_nonneg_left qq (Nat.cast_nonneg ⌊C⌋₊ (α := ℝ))
      linarith only [Nat.lt_floor_add_one C,NN,twice]
    have smaller := (Nat.floor_lt (by positivity : (0:ℝ) ≤ C/q)).mpr lt
    omega

/-- A lower bound on total order before the blowup bounds the exceptional
exponents throughout the divided transform, after any coefficient map. -/
theorem exceptional_exponent_lower_bound {S : Type*} [CommRing S] (φ : Polynomial k →+* S)
    (p : ℕ) (hp : 0 < p) (f : MvPowerSeries (Fin 3) k) (g : MvPowerSeries (Fin 2) (Polynomial k))
    (pull : subst exceptionalVariables f = X 1^p*g) (E : ℝ)
    (total : ∀ x ∈ polyhedron p 0 f, E+1 ≤ x 0+x 1+x 2) :
    ∀ i m : ℕ, coeff (planeIndex i m) (map φ g) ≠ 0 → p*E ≤ (m:ℝ) := by
  intro i m active
  let H := coeff (planeIndex i m) g
  have hn : H ≠ 0 := fun z => active (by rw [coeff_map,show coeff (planeIndex i m) g = 0 from z,map_zero])
  let t := H.natDegree
  have ht : H.coeff t ≠ 0 := by
    rw [show H.coeff H.natDegree = H.leadingCoeff from Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hn
  have eq := (strict_exceptional_slice p f g pull i m).1 t
  change H.coeff t = _ at eq
  rw [eq] at ht
  split_ifs at ht with fits
  · let j := p+m-i-t
    let x := exponentPoint p (spaceIndex i j t)
    have hx : x ∈ polyhedron p 0 f := fun _ _ _ _ inc => inc _ ht
    have h := total x hx
    change E+1 ≤ (i:ℝ)/p+j/p+t/p at h
    have sum : (i:ℝ)+j+t = p+m := by exact_mod_cast (show i+j+t=p+m by dsimp [j]; omega)
    rw [← add_div,← add_div,sum] at h
    have pos : 0 < (p:ℝ) := by exact_mod_cast hp
    linarith only [(le_div_iff₀ pos).mp h]
  · contradiction

/-- For every closed point off the boundary, the maximal first supporting
coordinate is B−1. The ordinate beta there is bounded by 1+floor(C/deg P)
and the two-component gamma is bounded by the old three-component gamma.
The estimates hold for every formal ordinate translation on its B−1 section. -/
theorem completed_point_gamma (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (f : MvPowerSeries (Fin 3) k) (clean : ∀ v, coeff (p • v) f = 0) (ord : (p:ℕ∞) ≤ f.order)
    (D d e : ℝ) (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (bounds : ∀ x ∈ polyhedron p 0 f, d ≤ x 1 ∧ e ≤ x 2)
    (total : ∀ x ∈ polyhedron p 0 f, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p 0 f, x 0 < D) :
    let Q := projectedRegion (polyhedron p 0 f) D d e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    let E := D+d+e-1
    ∃ g : MvPowerSeries (Fin 2) (Polynomial k), subst exceptionalVariables f = X 1^p*g ∧
      ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
        let I := Ideal.span {P}
        letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
        let R := Localization.AtPrime I
        let S := AdicCompletion (maximalIdeal R) R
        let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
        let polygon := fun z : MvPowerSeries (Fin 2) S => localProjectedRegion p D E (h-z^p)
        IsLeast (Prod.fst '' polygon 0) (B-1) ∧
        IsGreatest (⋃ z, lowerBounds (Prod.fst '' polygon z)) (B-1) ∧
        ∀ z, let Y := faceOrdinates (polygon z) (B-1)
          Y.Nonempty ∧ 0 ≤ sInf Y ∧ sInf Y ≤ 1+(⌊projectedWidth Q/P.natDegree⌋₊:ℝ) ∧
            max 1 ⌈sInf Y⌉₊ ≤ 1+⌊projectedWidth Q⌋₊ := by
  intro Q B E
  have pos := (Fact.out : p.Prime).pos
  obtain ⟨g,pull,i,m,front,fixed,all⟩ := completed_translated_projection p f clean ord D d e bounds slice
  let L := (p:ℝ)*D-i
  obtain ⟨N,hn⟩ := integral
  have ni : i < N := by exact_mod_cast (show (i:ℝ) < N by rw [← hn]; linarith only [front])
  let l := N-i
  have lpos : 0 < l := Nat.sub_pos_of_lt ni
  have leq : (l:ℝ) = L := by dsimp [l,L]; rw [Nat.cast_sub ni.le,hn]
  obtain ⟨x,hx,xs⟩ := slice
  have qnon : Q.Nonempty := ⟨((x 1-d)/(D-x 0),(x 2-e)/(D-x 0)),x,hx,xs,le_rfl,le_rfl⟩
  have low : 1 ∈ lowerBounds ((fun u : ℝ × ℝ => u.1+u.2) '' Q) := by
    rintro _ ⟨u,⟨v,hv,small,h1,h2⟩,rfl⟩
    have a := add_le_add h1 h2
    rw [← add_div] at a
    refine le_trans ((le_div_iff₀ (sub_pos.mpr small)).mpr ?_) a
    linarith only [total v hv]
  have nonneg : 0 ≤ B-1 := sub_nonneg.mpr (le_csInf (qnon.image _) low)
  have bnd : B ∈ lowerBounds ((fun u : ℝ × ℝ => u.1+u.2) '' Q) := fun _ z => csInf_le ⟨1,low⟩ z
  refine ⟨g,pull,fun P irr deg off => ?_⟩
  intro I R S h polygon
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let j := algebraMap (Polynomial k) R
  let v := algebraMap R S
  have eqh : h = map (v.comp j) g := MvPowerSeries.map_map j v g
  have z0 : h-(0:MvPowerSeries (Fin 2) S)^p = h := by rw [zero_pow pos.ne',sub_zero]
  have left : B-1 ∈ lowerBounds (Prod.fst '' polygon 0) := by
    dsimp only [polygon]
    rw [z0,eqh]
    apply local_projected_abscissa_bound p pos D E (B-1) _ nonneg
    · apply exceptional_exponent_lower_bound _ p pos f g pull E
      intro w hw
      simpa [E] using total w hw
    · exact original_chart_abscissa_bound _ p pos f g pull D d e B bnd
  let C := projectedWidth Q
  have witness (z : MvPowerSeries (Fin 2) S) : ∃ y : ℝ, (B-1,y) ∈ polygon z ∧ y ≤ 1+(⌊C/P.natDegree⌋₊:ℝ) := by
    obtain ⟨nz,estimate⟩ := (all P irr deg off).2 z
    obtain ⟨n,on⟩ := exists_greatest_local_order_of_bound _ L (1/L+C/P.natDegree) front (fun n mem => (estimate n mem).1)
    have mem := local_order_projected_point p pos D E (h-z^p) i m n front nz on
    change (_, (n:ℝ)/L) ∈ polygon z at mem
    rw [show ((m:ℝ)-p*E)/((p:ℝ)*D-i)=B-1 from fixed] at mem
    refine ⟨_,mem,?_⟩
    rw [← leq]
    apply normalized_order_floor_bound n l lpos
    rw [leq]
    exact (estimate n on.1).1
  obtain ⟨y0,on0,_⟩ := witness 0
  have at0 : B-1 ∈ Prod.fst '' polygon 0 := ⟨_,on0,rfl⟩
  refine ⟨⟨at0,left⟩,⟨Set.mem_iUnion.mpr ⟨0,left⟩,?_⟩,?_⟩
  · intro a ha
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp ha
    obtain ⟨y,hy,_⟩ := witness z
    exact hz (show B-1 ∈ Prod.fst '' polygon z from ⟨_,hy,rfl⟩)
  · intro z Y
    obtain ⟨y,hy,cap⟩ := witness z
    have nn : 0 ∈ lowerBounds Y := fun _ hy => local_ordinate_nonneg p D E _ hy
    have ne : Y.Nonempty := ⟨y,hy⟩
    have beta := (csInf_le ⟨0,nn⟩ (show y ∈ Y from hy)).trans cap
    exact ⟨ne,le_csInf ne nn,beta,(gamma_of_residue_degree _ _ _ deg beta).1⟩

end Resolution.ArtinSchreier
