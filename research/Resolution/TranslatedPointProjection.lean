import research.Resolution.CompletedExceptionalOrder
import research.Resolution.ProjectedFaceSlice

/-! The first projected coordinate at a translated point of a pure cover.
This proves the abscissa formula A₂′=B−1 and a width bound for the order
of a surviving coefficient on that face in the completed point chart. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k : Type*} [Field k]

/-- Lower supporting values for the first projected coordinate of the
coefficients of a degree-p pure equation over the exceptional residue ring. -/
def abscissaBounds {S : Type*} [CommRing S] (p : ℕ) (D E : ℝ)
    (h : MvPowerSeries (Fin 2) S) : Set ℝ :=
  {v | ∀ i m : ℕ, 0 < (p:ℝ)*D-i → coeff (planeIndex i m) h ≠ 0 →
    v ≤ ((m:ℝ)-p*E)/((p:ℝ)*D-i)}

theorem abscissa_change_for_slice (p i m : ℕ) (D d e : ℝ) (active : i ≤ p+m) (front : 0 < (p:ℝ)*D-i) :
    ((((p+m-i : ℕ):ℝ)-p*(d+e))/((p:ℝ)*D-i))-1 =
      ((m:ℝ)-p*(D+d+e-1))/((p:ℝ)*D-i) := by
  rw [Nat.cast_sub active,Nat.cast_add]
  field_simp [front.ne']
  ring

/-- Before translating the ordinate, every active slice lies on or above
the first supporting line B−1. This holds after any coefficient map. -/
theorem original_chart_abscissa_bound {S : Type*} [CommRing S] (φ : Polynomial k →+* S)
    (p : ℕ) (hp : 0 < p) (f : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables f = X 1^p*g)
    (D d e B : ℝ) (lower : B ∈ lowerBounds ((fun u : ℝ × ℝ => u.1+u.2) ''
      projectedRegion (polyhedron p 0 f) D d e)) :
    B-1 ∈ abscissaBounds p D (D+d+e-1) (map φ g) := by
  intro i m front active
  let H := coeff (planeIndex i m) g
  have nz : H ≠ 0 := fun z => active (by rw [coeff_map,show coeff (planeIndex i m) g = 0 from z,map_zero])
  let t := H.natDegree
  have hn : H.coeff t ≠ 0 := by
    rw [show H.coeff H.natDegree = H.leadingCoeff from Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr nz
  have val := (strict_exceptional_slice p f g pull i m).1 t
  change H.coeff t = _ at val
  rw [val] at hn
  split_ifs at hn with fits
  · let j := p+m-i-t
    have mem := coefficient_projected_point p hp 0 f D d e i j t front hn
    let L := (p:ℝ)*D-i
    have h := lower (Set.mem_image_of_mem _ mem)
    change B ≤ ((j:ℝ)-p*d)/L+((t:ℝ)-p*e)/L at h
    have eq : (j:ℝ)+t=((p+m-i : ℕ):ℝ) := by
      exact_mod_cast (show j+t=p+m-i by dsimp [j]; omega)
    rw [← add_div] at h
    rw [← abscissa_change_for_slice p i m D d e (by omega) front]
    apply sub_le_sub_right _ 1
    apply h.trans_eq
    congr 1
    linarith
  · contradiction

/-- On the second point chart at any closed point off the boundary, B−1 is
the greatest first-coordinate lower bound obtainable by any completed
ordinate translation. There is a single pair of chart exponents on that
line which survives every translation, with the stated normalized order. -/
theorem completed_translated_projection (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (f : MvPowerSeries (Fin 3) k) (clean : ∀ d, coeff (p • d) f = 0) (ord : (p:ℕ∞) ≤ f.order)
    (D d e : ℝ) (bounds : ∀ x ∈ polyhedron p 0 f, d ≤ x 1 ∧ e ≤ x 2)
    (slice : ∃ x ∈ polyhedron p 0 f, x 0 < D) :
    let Q := projectedRegion (polyhedron p 0 f) D d e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    ∃ g : MvPowerSeries (Fin 2) (Polynomial k), subst exceptionalVariables f = X 1^p*g ∧
      ∃ i m : ℕ, let L := (p:ℝ)*D-i
      0 < L ∧ ((m:ℝ)-p*(D+d+e-1))/L = B-1 ∧
      ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
        let I := Ideal.span {P}
        letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
        let R := Localization.AtPrime I
        let S := AdicCompletion (maximalIdeal R) R
        let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
        IsGreatest (⋃ z : MvPowerSeries (Fin 2) S, abscissaBounds p D (D+d+e-1) (h-z^p)) (B-1) ∧
        ∀ z : MvPowerSeries (Fin 2) S, let c := coeff (planeIndex i m) (h-z^p)
          c ≠ 0 ∧ ∀ n : ℕ, c ∈ maximalIdeal S^n →
            (n:ℝ)/L ≤ 1/L + projectedWidth Q/P.natDegree ∧
            ((¬ p ∣ i ∨ ¬ p ∣ m ∨ p ∣ n) → (n:ℝ)/L ≤ projectedWidth Q/P.natDegree) := by
  intro Q B
  obtain ⟨g,pull⟩ := exists_exceptional_line_transform p f ord
  have pos := (Fact.out : p.Prime).pos
  obtain ⟨i,m,a,G,front,fac,gn,face,size⟩ := exists_lowest_face_slice p pos f g pull D d e bounds slice ord
  let L := (p:ℝ)*D-i
  have nz : coeff (planeIndex i m) g ≠ 0 := fac ▸ mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) gn
  let H := coeff (planeIndex i m) g
  have term : H.coeff H.natDegree ≠ 0 := by
    rw [show H.coeff H.natDegree = H.leadingCoeff from Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr nz
  have eq := (strict_exceptional_slice p f g pull i m).1 H.natDegree
  change H.coeff H.natDegree = _ at eq
  have fits : i ≤ p+m := by
    rw [eq] at term
    split_ifs at term with yes
    · omega
    · contradiction
  have fixed : ((m:ℝ)-p*(D+d+e-1))/L = B-1 := by
    rw [show B = _ from face.csInf_eq]
    exact (abscissa_change_for_slice p i m D d e fits front).symm
  refine ⟨g,pull,i,m,front,fixed,fun P irr deg off => ?_⟩
  intro I R S h
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let j := algebraMap (Polynomial k) R
  let v := algebraMap R S
  have bounded (z : MvPowerSeries (Fin 2) S) (n : ℕ) :
      coeff (planeIndex i m) (h-z^p) ∈ maximalIdeal S^n →
        n ≤ 1+G.natDegree/P.natDegree ∧ ((¬ p ∣ i ∨ ¬ p ∣ m ∨ p ∣ n) → n ≤ G.natDegree/P.natDegree) := by
    intro vanish
    obtain ⟨weak,sharp,_⟩ := completed_point_chart_order p f clean g pull i m a G fac gn P irr deg (Or.inr off) z n vanish
    exact ⟨weak,sharp⟩
  have survives (z : MvPowerSeries (Fin 2) S) : coeff (planeIndex i m) (h-z^p) ≠ 0 := by
    intro zero
    have large := (bounded z (2+G.natDegree/P.natDegree) (zero ▸ Ideal.zero_mem _)).1
    omega
  constructor
  · constructor
    · apply Set.mem_iUnion.mpr
      refine ⟨0,?_⟩
      rw [zero_pow pos.ne',sub_zero,show h = map (v.comp j) g from MvPowerSeries.map_map j v g]
      exact original_chart_abscissa_bound _ p pos f g pull D d e B (by rw [show B = _ from face.csInf_eq]; exact face.2)
    · intro w hw
      obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hw
      exact (hz i m front (survives z)).trans fixed.le
  · intro z c
    refine ⟨survives z,fun n hn => ?_⟩
    obtain ⟨weak,sharp⟩ := bounded z n hn
    have pd : (0:ℝ) < P.natDegree := by exact_mod_cast deg
    have ratio : ((G.natDegree/P.natDegree : ℕ):ℝ) ≤ L*projectedWidth Q/P.natDegree := by
      apply (le_div_iff₀ pd).mpr
      apply le_trans _ size
      exact_mod_cast Nat.div_mul_le_self G.natDegree P.natDegree
    have lpos : 0 < L := front
    constructor
    · have hn' : (n:ℝ) ≤ 1+((G.natDegree/P.natDegree : ℕ):ℝ) := by exact_mod_cast weak
      apply (div_le_iff₀ lpos).mpr
      change (n:ℝ) ≤ (1/L+projectedWidth Q/P.natDegree)*L
      have eq' : (1/L+projectedWidth Q/P.natDegree)*L = 1+L*projectedWidth Q/P.natDegree := by
        field_simp [lpos.ne',pd.ne']
      rw [eq']
      exact hn'.trans (add_le_add_right ratio 1)
    · intro test
      have hn' : (n:ℝ) ≤ ((G.natDegree/P.natDegree : ℕ):ℝ) := by exact_mod_cast sharp test
      apply (div_le_iff₀ lpos).mpr
      rw [div_mul_eq_mul_div,mul_comm (projectedWidth Q)]
      exact hn'.trans ratio

end Resolution.ArtinSchreier
