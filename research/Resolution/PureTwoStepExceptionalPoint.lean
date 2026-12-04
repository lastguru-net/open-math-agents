import research.Resolution.TwoStepExceptionalFace
import research.Resolution.UnitWidthExceptionalFace
import research.Resolution.ClosedPointGamma

/-! The unit-index alternative of Cossart–Piltant Lemma 6.15 for a pure
cover. The degree-one residue field case is included. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable IsLocalRing
variable {k : Type*} [Field k]

/-- A pure unit-index face with no order-two residue after translation
determines the least projected abscissa. The ordinate is at most one in
the ordinary projection and at most zero after shifting the center by 1/p. -/
theorem pure_unit_index_completed_point_both (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (F₁ : MvPowerSeries (Fin 3) k) (g : MvPowerSeries (Fin 2) (Polynomial k))
    (second : subst exceptionalVariables F₁=X 1^p*g) (D d E s : ℝ) (positive : 0 ≤ s)
    (i m a : ℕ) (G : Polynomial k) (unitRow : (p:ℝ)*D-i=1)
    (fixed : ((m:ℝ)-p*(D+d+E-1))/((p:ℝ)*D-i)=s)
    (total : ∀ x ∈ polyhedron p 0 F₁, D+d+E ≤ x 0+x 1+x 2)
    (face : s+1 ∈ lowerBounds ((fun u : ℝ × ℝ => u.1+u.2) '' projectedRegion (polyhedron p 0 F₁) D d E))
    (fac : coeff (planeIndex i m) g=Polynomial.X^a*G) (nz : G ≠ 0) (width : G.natDegree ≤ 1)
    (row : G.natDegree=1 → m=2*a) (clean₁ : ∀ v, coeff (p • v) F₁=0) :
    let E' := D+d+E-1
    ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
          let I := Ideal.span {P}
          letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
          let R := Localization.AtPrime I
          let S := AdicCompletion (maximalIdeal R) R
          let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
          let polygon := fun z : MvPowerSeries (Fin 2) S => localProjectedRegion p D E' (h-z^p)
          IsLeast (Prod.fst '' polygon 0) s ∧
          IsGreatest (⋃ z, lowerBounds (Prod.fst '' polygon z)) s ∧
          ∀ z, let Y := faceOrdinates (polygon z) s
            Y.Nonempty ∧ 0 ≤ sInf Y ∧ sInf Y ≤ 1 ∧ max 1 ⌈sInf Y⌉₊=1 ∧
            (s,0) ∈ projectedRegion (localCoefficientPolyhedron p (h-z^p)) D E' (1/p) := by
  intro E' P irr deg off
  have pos := (Fact.out : p.Prime).pos
  have front : 0 < (p:ℝ)*D-i := by rw [unitRow]; norm_num
  have hn : coeff (planeIndex i m) g ≠ 0 := by rw [fac]; exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) nz
  intro I R S h polygon
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  have small := completed_unit_linear_face p g i m a G fac nz width row
    (fun di dm => exceptional_slice_not_pth_power p F₁ clean₁ g second i m di dm hn) P irr deg off
  have hit (z : MvPowerSeries (Fin 2) S) : ∃ y : ℝ, (s,y) ∈ polygon z ∧ y ≤ 1 ∧
      (s,0) ∈ projectedRegion (localCoefficientPolyhedron p (h-z^p)) D E' (1/p) := by
    let c := coeff (planeIndex i m) (h-z^p)
    have cap (n : ℕ) (mem : c ∈ maximalIdeal S^n) : n ≤ 1 := by
      by_contra! gt
      exact small z (Ideal.pow_le_pow_right (by omega : 2 ≤ n) mem)
    have cn : c ≠ 0 := fun zero => small z (show c ∈ maximalIdeal S^2 by rw [zero]; exact Ideal.zero_mem _)
    obtain ⟨n,on⟩ := exists_greatest_local_order_of_bound c 1 1 (by norm_num) (by
      intro n mem
      rw [div_one]; exact_mod_cast cap n mem)
    have w := local_order_projected_point p pos D E' (h-z^p) i m n front cn on
    change (((m:ℝ)-p*E')/((p:ℝ)*D-i),(n:ℝ)/((p:ℝ)*D-i)) ∈ polygon z at w
    change ((m:ℝ)-p*E')/((p:ℝ)*D-i)=s at fixed
    rw [fixed,unitRow,div_one] at w
    have pp : 0 < (p:ℝ) := by exact_mod_cast pos
    have shifted := local_order_projected_point_shift p pos D E' (1/p) (h-z^p) i m n front cn on
    rw [fixed,unitRow,div_one,mul_one_div_cancel pp.ne'] at shifted
    obtain ⟨v,hv,small,h₁,h₂⟩ := shifted
    have largest : (n:ℝ) ≤ 1 := by exact_mod_cast cap n on.1
    exact ⟨n,w,largest,v,hv,small,h₁,h₂.trans (by linarith only [largest])⟩
  have zero : h-(0:MvPowerSeries (Fin 2) S)^p=h := by rw [zero_pow pos.ne',sub_zero]
  have left : s ∈ lowerBounds (Prod.fst '' polygon 0) := by
    dsimp only [polygon]
    rw [zero,show h = map ((algebraMap R S).comp (algebraMap (Polynomial k) R)) g from MvPowerSeries.map_map _ _ _]
    apply local_projected_abscissa_bound p pos D E' s _ positive
    · apply exceptional_exponent_lower_bound _ p pos F₁ g second E'
      intro x hx
      simpa [E'] using total x hx
    · simpa only [add_sub_cancel_right] using
        original_chart_abscissa_bound ((algebraMap R S).comp (algebraMap (Polynomial k) R)) p pos F₁ g second D d E (s+1) face
  obtain ⟨y₀,hy₀,_⟩ := hit 0
  refine ⟨⟨⟨_,hy₀,rfl⟩,left⟩,⟨Set.mem_iUnion.mpr ⟨0,left⟩,?_⟩,?_⟩
  · intro b hb
    obtain ⟨z,bound⟩ := Set.mem_iUnion.mp hb
    obtain ⟨y,hy,_⟩ := hit z
    exact bound (show s ∈ Prod.fst '' polygon z from ⟨_,hy,rfl⟩)
  · intro z Y
    obtain ⟨y,hy,cap,shifted⟩ := hit z
    have ne : Y.Nonempty := ⟨y,hy⟩
    have low : 0 ∈ lowerBounds Y := fun _ hv => local_ordinate_nonneg p D E' _ hv
    have limit := (csInf_le ⟨0,low⟩ (show y ∈ Y from hy)).trans cap
    have rounded : ⌈sInf Y⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using limit)
    exact ⟨ne,le_csInf ne low,limit,max_eq_left rounded,shifted⟩

/-- Gamma one with the ordinary projection at the new closed point. -/
theorem pure_unit_index_completed_point (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (F₁ : MvPowerSeries (Fin 3) k) (g : MvPowerSeries (Fin 2) (Polynomial k))
    (second : subst exceptionalVariables F₁=X 1^p*g) (D d E s : ℝ) (positive : 0 ≤ s)
    (i m a : ℕ) (G : Polynomial k) (unitRow : (p:ℝ)*D-i=1)
    (fixed : ((m:ℝ)-p*(D+d+E-1))/((p:ℝ)*D-i)=s)
    (total : ∀ x ∈ polyhedron p 0 F₁, D+d+E ≤ x 0+x 1+x 2)
    (face : s+1 ∈ lowerBounds ((fun u : ℝ × ℝ => u.1+u.2) '' projectedRegion (polyhedron p 0 F₁) D d E))
    (fac : coeff (planeIndex i m) g=Polynomial.X^a*G) (nz : G ≠ 0) (width : G.natDegree ≤ 1)
    (row : G.natDegree=1 → m=2*a) (clean₁ : ∀ v, coeff (p • v) F₁=0) :
    let E' := D+d+E-1
    ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
          let I := Ideal.span {P}
          letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
          let R := Localization.AtPrime I
          let S := AdicCompletion (maximalIdeal R) R
          let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
          let polygon := fun z : MvPowerSeries (Fin 2) S => localProjectedRegion p D E' (h-z^p)
          IsLeast (Prod.fst '' polygon 0) s ∧
          IsGreatest (⋃ z, lowerBounds (Prod.fst '' polygon z)) s ∧
          ∀ z, let Y := faceOrdinates (polygon z) s
            Y.Nonempty ∧ 0 ≤ sInf Y ∧ sInf Y ≤ 1 ∧ max 1 ⌈sInf Y⌉₊=1 := by
  intro E' P irr deg off
  obtain ⟨left,greatest,all⟩ := pure_unit_index_completed_point_both p F₁ g second D d E s positive i m a G unitRow fixed total face fac nz width row clean₁ P irr deg off
  refine ⟨left,greatest,fun z => ?_⟩
  obtain ⟨ne,low,cap,one,_⟩ := all z
  exact ⟨ne,low,cap,one⟩

/-- If an original coefficient at (i,j,2) realizes the old vertical face
with pD-i=1, equality of the two successive gamma values at two forces
gamma one at the next off-axis closed point in the pure case. The claimed
bounds in the ordinary and signed projections hold for every translation
in the completed local ring. -/
theorem pure_two_step_point_projections (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (F F₁ : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (first : subst (chartVariable {0,1} 2) F=X 2^p*F₁)
    (ord : (p:ℕ∞) ≤ F.order) (ord₁ : (p:ℕ∞) ≤ F₁.order) (clean : ∀ v, coeff (p • v) F=0)
    (bounds : ∀ x ∈ polyhedron p 0 F, d ≤ x 1 ∧ 0 ≤ x 2 ∧ D+d+0 ≤ x 0+x 1+x 2)
    (i j : ℕ) (unitRow : (p:ℝ)*D-i=1) (active : coeff (spaceIndex i j 2) F ≠ 0) :
    let E := D+d+0-1
    let E' := D+d+E-1
    let P₀ := projectedRegion (polyhedron p 0 F) D d 0
    let Q := projectedRegion (polyhedron p 0 F₁) D d E
    let A := sInf (Prod.fst '' P₀)
    (j:ℝ)-p*d=A → max 1 ⌈sInf (faceOrdinates P₀ A)⌉₊=2 → 1+⌊projectedWidth Q⌋₊=2 →
      ∃ g : MvPowerSeries (Fin 2) (Polynomial k), subst exceptionalVariables F₁=X 1^p*g ∧
        ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
          let I := Ideal.span {P}
          letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
          let R := Localization.AtPrime I
          let S := AdicCompletion (maximalIdeal R) R
          let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
          let polygon := fun z : MvPowerSeries (Fin 2) S => localProjectedRegion p D E' (h-z^p)
          IsLeast (Prod.fst '' polygon 0) (2*A) ∧
          IsGreatest (⋃ z, lowerBounds (Prod.fst '' polygon z)) (2*A) ∧
          ∀ z, let Y := faceOrdinates (polygon z) (2*A)
            Y.Nonempty ∧ 0 ≤ sInf Y ∧ sInf Y ≤ 1 ∧ max 1 ⌈sInf Y⌉₊=1 ∧
            (2*A,0) ∈ projectedRegion (localCoefficientPolyhedron p (h-z^p)) D E' (1/p) := by
  intro E E' P₀ Q A abscissa g₀ g₁
  have hp := (Fact.out : p.Prime).one_lt
  have pos := (Fact.out : p.Prime).pos
  have front : 0 < (p:ℝ)*D-i := by rw [unitRow]; norm_num
  obtain ⟨g,second⟩ := exists_exceptional_line_transform p F₁ ord₁
  let t := i+j+2-p
  let m := i+j+t-p
  obtain ⟨fixed,face,next,a,G,fac,nz,width,row⟩ := two_step_exceptional_face p hp 0 F 0 F₁ g D d
    (by rw [← substAlgHom_apply (R := k) (chart_hasSubst {0,1} 2),map_zero,mul_zero]) first second ord ord₁ bounds i j unitRow active abscissa g₀ g₁
  have positive : 0 ≤ 2*A := by
    have u := coefficient_projected_point p pos 0 F D d 0 i j 2 front active
    have nn := (projectedRegion_nonnegative (fun x hx => ⟨(bounds x hx).1,(bounds x hx).2.1⟩) u).1
    change 0 ≤ ((j:ℝ)-p*d)/((p:ℝ)*D-i) at nn
    rw [unitRow,div_one,abscissa] at nn
    linarith
  have clean₁ := third_chart_pure_clean p F F₁ first clean
  exact ⟨g,second,pure_unit_index_completed_point_both p F₁ g second D d E (2*A) positive i m a G unitRow fixed
    (fun x hx => (next x hx).2.2) face.2 fac nz width (fun h => by omega) clean₁⟩

/-- Integer descent with the ordinary projection at the second point. -/
theorem pure_two_step_point_gamma_one (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (F F₁ : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (first : subst (chartVariable {0,1} 2) F=X 2^p*F₁)
    (ord : (p:ℕ∞) ≤ F.order) (ord₁ : (p:ℕ∞) ≤ F₁.order) (clean : ∀ v, coeff (p • v) F=0)
    (bounds : ∀ x ∈ polyhedron p 0 F, d ≤ x 1 ∧ 0 ≤ x 2 ∧ D+d+0 ≤ x 0+x 1+x 2)
    (i j : ℕ) (unitRow : (p:ℝ)*D-i=1) (active : coeff (spaceIndex i j 2) F ≠ 0) :
    let E := D+d+0-1
    let E' := D+d+E-1
    let P₀ := projectedRegion (polyhedron p 0 F) D d 0
    let Q := projectedRegion (polyhedron p 0 F₁) D d E
    let A := sInf (Prod.fst '' P₀)
    (j:ℝ)-p*d=A → max 1 ⌈sInf (faceOrdinates P₀ A)⌉₊=2 → 1+⌊projectedWidth Q⌋₊=2 →
      ∃ g : MvPowerSeries (Fin 2) (Polynomial k), subst exceptionalVariables F₁=X 1^p*g ∧
        ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
          let I := Ideal.span {P}
          letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
          let R := Localization.AtPrime I
          let S := AdicCompletion (maximalIdeal R) R
          let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
          let polygon := fun z : MvPowerSeries (Fin 2) S => localProjectedRegion p D E' (h-z^p)
          IsLeast (Prod.fst '' polygon 0) (2*A) ∧
          IsGreatest (⋃ z, lowerBounds (Prod.fst '' polygon z)) (2*A) ∧
          ∀ z, let Y := faceOrdinates (polygon z) (2*A)
            Y.Nonempty ∧ 0 ≤ sInf Y ∧ sInf Y ≤ 1 ∧ max 1 ⌈sInf Y⌉₊=1 := by
  intro E E' P₀ Q A abscissa g₀ g₁
  obtain ⟨g,second,all⟩ := pure_two_step_point_projections p F F₁ D d first ord ord₁ clean bounds i j unitRow active abscissa g₀ g₁
  refine ⟨g,second,fun P irr deg off => ?_⟩
  obtain ⟨left,greatest,each⟩ := all P irr deg off
  refine ⟨left,greatest,fun z => ?_⟩
  obtain ⟨ne,low,cap,one,_⟩ := each z
  exact ⟨ne,low,cap,one⟩

end Resolution.ArtinSchreier
