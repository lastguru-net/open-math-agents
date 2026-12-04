import research.Resolution.SourceFaceProjection
import research.Resolution.ExceptionalLinearFace

/-! The point-chart ordinate bound from the original prepared Artin–Schreier
equation in the remaining linear-face configuration of Proposition 6.8. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp IsLocalRing
variable {k : Type*} [Field k]

/-- Starting with a prepared equation and a constant-term vertex whose
first exponent lies below the preparation orthant, construct the chart
and control all its complete ordinate translations. A translation which
preserves the first face has a point on the B−1 line with ordinate at most
1+floor(C/deg P). The unshifted equation always preserves the first face. -/
theorem prepared_mixed_point_projection_row (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : MvPowerSeries (Fin 3) k) (boundary : Fin 3 →₀ ℕ) (prep : IsPrepared p boundary F)
    (om : ((p-1 : ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (w : Fin 2 → ℕ) (pw : 0 < w 1) (v : Fin 3 →₀ ℕ) (nz : coeff v F ≠ 0)
    (below : v 0 < p*boundary 0)
    (linear : ∀ u, coeff u M ≠ 0 → (p-1)*sourcePointWeight w v ≤ p*sourcePointWeight w u ∧
      ((p-1)*sourcePointWeight w v = p*sourcePointWeight w u → (p-1)*v 0 < p*u 0))
    (constant : ∀ u, coeff u F ≠ 0 → sourcePointWeight w v ≤ sourcePointWeight w u ∧
      (sourcePointWeight w v = sourcePointWeight w u → v 0 ≤ u 0))
    (D d e : ℝ) (integral : ∃ N : ℕ, (p:ℝ)*D=N) (front : 0 < (p:ℝ)*D-v 0)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2)
    (balance : ((w 0:ℝ)+w 1)*D+w 1*(d+e) = (sourcePointWeight w v:ℝ)/p) :
    let Q := projectedRegion (polyhedron p M F) D d e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    let b := planeIndex (v 0) (v.degree-p)
    ∃ g h : MvPowerSeries (Fin 2) (Polynomial k),
      subst exceptionalVariables M = X 1^(p-1)*g ∧ subst exceptionalVariables F = X 1^p*h ∧
      ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
        let I := Ideal.span {P}
        letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
        let R := Localization.AtPrime I
        let S := AdicCompletion (maximalIdeal R) R
        let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
        let T := fun z : MvPowerSeries (Fin 2) S => φ h-z^p+φ g*z
        let prior := fun z => ∃ c, earlierFaceExponent w c b ∧ coeff c (T z) ≠ 0
        ¬ prior 0 ∧ ∀ z, prior z ∨ ∃ y : ℝ, (B-1,y) ∈
          projectedRegion (localEquationPolyhedron p (φ g) (T z)) D (D+d+e-1) 0 ∧
          y ≤ 1+(⌊projectedWidth Q/P.natDegree⌋₊:ℝ) ∧
          y ≤ 1/((p:ℝ)*D-v 0)+projectedWidth Q/P.natDegree ∧
          ((¬ p ∣ v 0 ∨ ¬ p ∣ v.degree-p) → y ≤ projectedWidth Q/P.natDegree) ∧
          ∀ e', (B-1,y-(p:ℝ)*e'/((p:ℝ)*D-v 0)) ∈
            projectedRegion (localEquationPolyhedron p (φ g) (T z)) D (D+d+e-1) e' := by
  intro Q B b
  have fit : p ≤ v.degree := Nat.cast_le.mp (of'.trans (order_le nz))
  have pos := (Fact.out : p.Prime).pos
  let i := v 0
  let m := v.degree-p
  let L := (p:ℝ)*D-i
  have sum : v.degree=v 0+v 1+v 2 := by rw [degree_eq_sum,Fin.sum_univ_three]
  have arith : (p+m-i : ℕ) = v 1+v 2 := by dsimp [m,i]; omega
  have oldFace := projected_face_of_source_weights p (Fact.out : p.Prime).one_lt w pw M F v nz
    (fun u hu => (linear u hu).1) (fun u hu => (constant u hu).1) D d e front balance
  have face : IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' Q) ((((p+m-i : ℕ):ℝ)-p*(d+e))/L) := by
    rw [arith,Nat.cast_add]
    exact oldFace
  have fixed : ((m:ℝ)-p*(D+d+e-1))/L=B-1 := by
    rw [show B = _ from face.csInf_eq]
    exact (abscissa_change_for_slice p i m D d e (by dsimp [m,i]; omega) front).symm
  obtain ⟨g,lin⟩ := exists_exceptional_line_transform (p-1) M om
  obtain ⟨h,con⟩ := exists_exceptional_line_transform p F of'
  have active := source_exceptional_coefficient_ne_zero p F h con v nz fit
  let a := (coeff b h).natTrailingDegree
  obtain ⟨G,fac,gn,size⟩ := face_slice_degree_le_width p pos M F h con D d e i m front active bounds face
  obtain ⟨lcoef,fcoef⟩ := chart_support_of_source_weights p M F g h lin con w v fit linear constant
  have clean := fun di dm => exceptional_slice_not_pth_power_of_prepared p boundary F prep h con i m below di dm active
  obtain ⟨N,hn⟩ := integral
  have ni : i < N := by exact_mod_cast (show (i:ℝ) < N by rw [← hn]; linarith only [front])
  let l := N-i
  have lp : 0 < l := Nat.sub_pos_of_lt ni
  have leq : (l:ℝ)=L := by dsimp [l,L]; rw [Nat.cast_sub ni.le,hn]
  refine ⟨g,h,lin,con,fun P irr deg off => ?_⟩
  intro I R S φ T prior
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  obtain ⟨at0,each⟩ := completed_mixed_face_order p g h w i m a G fac gn clean lcoef fcoef P irr deg (Or.inr off)
  refine ⟨at0,fun z => ?_⟩
  rcases each z with early | ⟨cn,cap⟩
  · exact Or.inl early
  right
  let c := coeff b (T z)
  have pd : (0:ℝ) < P.natDegree := by exact_mod_cast deg
  have ratio : ((G.natDegree/P.natDegree : ℕ):ℝ) ≤ L*projectedWidth Q/P.natDegree := by
    apply (le_div_iff₀ pd).mpr
    apply le_trans _ size
    exact_mod_cast Nat.div_mul_le_self G.natDegree P.natDegree
  have limit (n : ℕ) (mem : c ∈ maximalIdeal S^n) : (n:ℝ)/L ≤ 1/L+projectedWidth Q/P.natDegree := by
    have weak : (n:ℝ) ≤ 1+((G.natDegree/P.natDegree : ℕ):ℝ) := by exact_mod_cast (cap n mem).1
    apply (div_le_iff₀ (show 0 < L from front)).mpr
    rw [show (1/L+projectedWidth Q/P.natDegree)*L = 1+L*projectedWidth Q/P.natDegree by
      field_simp [(show 0 < L from front).ne',pd.ne']]
    exact weak.trans (add_le_add_right ratio 1)
  obtain ⟨n,ord⟩ := exists_greatest_local_order_of_bound c L _ front limit
  have point := local_order_projected_point p pos D (D+d+e-1) (T z) i m n front cn ord
  rw [show ((m:ℝ)-p*(D+d+e-1))/((p:ℝ)*D-i)=B-1 from fixed] at point
  obtain ⟨x,hx,small,h1,h2⟩ := point
  refine ⟨(n:ℝ)/L,⟨x,subset_convexHull ℝ _ (Or.inr hx),small,h1,h2⟩,?_,limit n ord.1,?_,?_⟩
  · rw [← leq]
    apply normalized_order_floor_bound n l lp
    rw [leq]
    exact limit n ord.1
  · intro nondiv
    have sharp := (cap n ord.1).2.1 (nondiv.imp_right Or.inl)
    have cut : (n:ℝ) ≤ (G.natDegree/P.natDegree : ℕ) := by exact_mod_cast sharp
    apply (div_le_iff₀ (show 0 < L from front)).mpr
    calc (n:ℝ) ≤ L*projectedWidth Q/P.natDegree := cut.trans ratio
         _ = projectedWidth Q/P.natDegree*L := by ring

  · intro e'
    have hit := local_order_projected_point_shift p pos D (D+d+e-1) e' (T z) i m n front cn ord
    rw [show ((m:ℝ)-p*(D+d+e-1))/((p:ℝ)*D-i)=B-1 from fixed,sub_div] at hit
    obtain ⟨x,hx,small,h₁,h₂⟩ := hit
    exact ⟨x,subset_convexHull ℝ _ (Or.inr hx),small,h₁,h₂⟩

theorem prepared_mixed_point_projection_sharp (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : MvPowerSeries (Fin 3) k) (boundary : Fin 3 →₀ ℕ) (prep : IsPrepared p boundary F)
    (om : ((p-1 : ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (w : Fin 2 → ℕ) (pw : 0 < w 1) (v : Fin 3 →₀ ℕ) (nz : coeff v F ≠ 0)
    (below : v 0 < p*boundary 0)
    (linear : ∀ u, coeff u M ≠ 0 → (p-1)*sourcePointWeight w v ≤ p*sourcePointWeight w u ∧
      ((p-1)*sourcePointWeight w v = p*sourcePointWeight w u → (p-1)*v 0 < p*u 0))
    (constant : ∀ u, coeff u F ≠ 0 → sourcePointWeight w v ≤ sourcePointWeight w u ∧
      (sourcePointWeight w v = sourcePointWeight w u → v 0 ≤ u 0))
    (D d e : ℝ) (integral : ∃ N : ℕ, (p:ℝ)*D=N) (front : 0 < (p:ℝ)*D-v 0)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2)
    (balance : ((w 0:ℝ)+w 1)*D+w 1*(d+e) = (sourcePointWeight w v:ℝ)/p) :
    let Q := projectedRegion (polyhedron p M F) D d e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    let b := planeIndex (v 0) (v.degree-p)
    ∃ g h : MvPowerSeries (Fin 2) (Polynomial k),
      subst exceptionalVariables M = X 1^(p-1)*g ∧ subst exceptionalVariables F = X 1^p*h ∧
      ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
        let I := Ideal.span {P}
        letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
        let R := Localization.AtPrime I
        let S := AdicCompletion (maximalIdeal R) R
        let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
        let T := fun z : MvPowerSeries (Fin 2) S => φ h-z^p+φ g*z
        let prior := fun z => ∃ c, earlierFaceExponent w c b ∧ coeff c (T z) ≠ 0
        ¬ prior 0 ∧ ∀ z, prior z ∨ ∃ y : ℝ, (B-1,y) ∈
          projectedRegion (localEquationPolyhedron p (φ g) (T z)) D (D+d+e-1) 0 ∧
          y ≤ 1+(⌊projectedWidth Q/P.natDegree⌋₊:ℝ) ∧
          y ≤ 1/((p:ℝ)*D-v 0)+projectedWidth Q/P.natDegree ∧
          ((¬ p ∣ v 0 ∨ ¬ p ∣ v.degree-p) → y ≤ projectedWidth Q/P.natDegree) := by
  intro Q B b
  obtain ⟨g,h,lin,con,all⟩ := prepared_mixed_point_projection_row p M F boundary prep om of' w pw v nz below
    linear constant D d e integral front bounds balance
  refine ⟨g,h,lin,con,fun P irr deg off => ?_⟩
  obtain ⟨zero,each⟩ := all P irr deg off
  refine ⟨zero,fun z => ?_⟩
  rcases each z with early | ⟨y,hit,cap,fine,sharp,_⟩
  · exact Or.inl early
  · exact Or.inr ⟨y,hit,cap,fine,sharp⟩

/-- The floored ordinate bound, in the form used by the integer gamma. -/
theorem prepared_mixed_point_projection (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : MvPowerSeries (Fin 3) k) (boundary : Fin 3 →₀ ℕ) (prep : IsPrepared p boundary F)
    (om : ((p-1 : ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (w : Fin 2 → ℕ) (pw : 0 < w 1) (v : Fin 3 →₀ ℕ) (nz : coeff v F ≠ 0)
    (below : v 0 < p*boundary 0)
    (linear : ∀ u, coeff u M ≠ 0 → (p-1)*sourcePointWeight w v ≤ p*sourcePointWeight w u ∧
      ((p-1)*sourcePointWeight w v = p*sourcePointWeight w u → (p-1)*v 0 < p*u 0))
    (constant : ∀ u, coeff u F ≠ 0 → sourcePointWeight w v ≤ sourcePointWeight w u ∧
      (sourcePointWeight w v = sourcePointWeight w u → v 0 ≤ u 0))
    (D d e : ℝ) (integral : ∃ N : ℕ, (p:ℝ)*D=N) (front : 0 < (p:ℝ)*D-v 0)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2)
    (balance : ((w 0:ℝ)+w 1)*D+w 1*(d+e) = (sourcePointWeight w v:ℝ)/p) :
    let Q := projectedRegion (polyhedron p M F) D d e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    let b := planeIndex (v 0) (v.degree-p)
    ∃ g h : MvPowerSeries (Fin 2) (Polynomial k),
      subst exceptionalVariables M = X 1^(p-1)*g ∧ subst exceptionalVariables F = X 1^p*h ∧
      ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
        let I := Ideal.span {P}
        letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
        let R := Localization.AtPrime I
        let S := AdicCompletion (maximalIdeal R) R
        let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
        let T := fun z : MvPowerSeries (Fin 2) S => φ h-z^p+φ g*z
        let prior := fun z => ∃ c, earlierFaceExponent w c b ∧ coeff c (T z) ≠ 0
        ¬ prior 0 ∧ ∀ z, prior z ∨ ∃ y : ℝ, (B-1,y) ∈
          projectedRegion (localEquationPolyhedron p (φ g) (T z)) D (D+d+e-1) 0 ∧
          y ≤ 1+(⌊projectedWidth Q/P.natDegree⌋₊:ℝ) := by
  intro Q B b
  obtain ⟨g,h,lin,con,all⟩ := prepared_mixed_point_projection_sharp p M F boundary prep om of' w pw v nz below
    linear constant D d e integral front bounds balance
  refine ⟨g,h,lin,con,fun P irr deg off => ?_⟩
  obtain ⟨zero,each⟩ := all P irr deg off
  refine ⟨zero,fun z => ?_⟩
  rcases each z with early | ⟨y,hit,cap,_,_⟩
  · exact Or.inl early
  · exact Or.inr ⟨y,hit,cap⟩

end Resolution.ArtinSchreier
