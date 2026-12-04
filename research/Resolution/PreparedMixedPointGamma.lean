import research.Resolution.FirstFaceContainment
import research.Resolution.PreparedMixedPointProjection

/-! The integer invariant for the mixed point chart. Preparation by
polyhedron inclusion preserves the first face automatically. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp IsLocalRing
variable {k : Type*} [Field k]

/-- In the prepared mixed case, every ordinate change shrinking the Newton
polyhedron has first coordinate B−1 and beta at most 1+floor(C/deg P).
The case-1 integer gamma cannot increase. It drops strictly at nonrational
points whenever the old case-2 gamma is at least two. -/
theorem contained_mixed_point_gamma_heights (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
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
    ∃ g h : MvPowerSeries (Fin 2) (Polynomial k),
      subst exceptionalVariables M = X 1^(p-1)*g ∧ subst exceptionalVariables F = X 1^p*h ∧
      ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
        let I := Ideal.span {P}
        letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
        let R := Localization.AtPrime I
        let S := AdicCompletion (maximalIdeal R) R
        let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
        let T := fun z : MvPowerSeries (Fin 2) S => φ h-z^p+φ g*z
        let K := fun z => localEquationPolyhedron p (φ g) (T z)
        let polygon := fun z => projectedRegion (K z) D (D+d+e-1) 0
        ∀ z, K z ⊆ K 0 →
          IsLeast (Prod.fst '' polygon z) (B-1) ∧
          let Y := faceOrdinates (polygon z) (B-1)
          Y.Nonempty ∧ sInf Y ≤ 1+(⌊projectedWidth Q/P.natDegree⌋₊:ℝ) ∧
          max 1 ⌈sInf Y⌉₊ ≤ 1+⌊projectedWidth Q⌋₊ ∧
          (1 ≤ projectedWidth Q → 1 < P.natDegree → max 1 ⌈sInf Y⌉₊ < 1+⌊projectedWidth Q⌋₊) ∧
          sInf Y ≤ 1/((p:ℝ)*D-v 0)+projectedWidth Q/P.natDegree ∧
          ((¬ p ∣ v 0 ∨ ¬ p ∣ v.degree-p) → sInf Y ≤ projectedWidth Q/P.natDegree) ∧
          ((∃ N : ℕ, D=N) → projectedWidth Q ≤ 1 → sInf Y < 2) ∧
          ∀ e', ∃ y, (B-1,y) ∈ projectedRegion (K z) D (D+d+e-1) e' ∧
            y ≤ (1-(p:ℝ)*e')/((p:ℝ)*D-v 0)+projectedWidth Q/P.natDegree := by
  intro Q B
  let b := planeIndex (v 0) (v.degree-p)
  let E := D+d+e-1
  have hp := (Fact.out : p.Prime).one_lt
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have sp : (0:ℝ)<w 1 := by exact_mod_cast pw
  have fit : p ≤ v.degree := Nat.cast_le.mp (of'.trans (order_le nz))
  have face := projected_face_of_source_weights p hp w pw M F v nz (fun u hu => (linear u hu).1)
    (fun u hu => (constant u hu).1) D d e front balance
  have slope : (B-1)*(w 1:ℝ)=w 0 := by
    rw [show B = _ from face.csInf_eq,balanced_source_slope p (by omega) w pw v D d e front balance,
      sub_mul,div_mul_cancel₀ _ sp.ne',one_mul,add_sub_cancel_right]
  have origin := source_weight_eq w p v b rfl (by change v.degree=p+(v.degree-p); omega)
  have normalized : (weight w b:ℝ)/p = (w 0:ℝ)*D+w 1*E := by
    rw [origin,Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_left₀ _ pp.ne'] at balance
    dsimp [E]
    linarith only [balance]
  obtain ⟨g,h,lin,con,all⟩ := prepared_mixed_point_projection_row p M F boundary prep om of' w pw v nz below
    linear constant D d e integral front bounds balance
  obtain ⟨ml,fc⟩ := chart_support_of_source_weights p M F g h lin con w v fit linear constant
  refine ⟨g,h,lin,con,fun P irr deg off => ?_⟩
  intro I R S φ T K polygon z smaller
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let : IsNoetherianRing S := Resolution.Lipman.isNoetherianRing_adicCompletion (maximalIdeal R)
  have source (f : MvPowerSeries (Fin 2) (Polynomial k)) (a : Fin 2 →₀ ℕ) (active : coeff a (φ f) ≠ 0) :
      coeff a f ≠ 0 := fun zero => active (by simp [φ,coeff_map,zero])
  have zeroShift : T 0 = φ h := by simp [T,zero_pow (Fact.out : p.Prime).ne_zero]
  have incl : K z ⊆ localEquationPolyhedron p (φ g) (φ h) := by
    simpa only [K,zeroShift] using smaller
  have old (a) (active : coeff a (φ h) ≠ 0) : weight w b ≤ weight w a ∧ (weight w b = weight w a → b 0 ≤ a 0) := by
    have clean : ¬ earlierFaceExponent w a b := fun earlier => source h a active (fc a earlier)
    unfold earlierFaceExponent at clean
    omega
  have lin' (a) (active : coeff a (φ g) ≠ 0) := ml a (source g a active)
  have retained := first_face_of_polyhedron_subset p hp w b (φ g) (φ h) (T z) lin' old incl
  have good := (all P irr deg off).2 z
  obtain early | ⟨y,point,cap,fine,sharp,shift⟩ := good
  · obtain ⟨a,before,active⟩ := early
    have keep := retained a active
    change earlierFaceExponent w a b at before
    unfold earlierFaceExponent at before
    omega
  have low : B-1 ∈ lowerBounds (Prod.fst '' polygon z) := by
    rintro _ ⟨u,⟨x,hx,small,h1,_⟩,rfl⟩
    have bound := local_equation_weight_bound p hp w _ (φ g) (φ h) (fun a ha => (lin' a ha).1)
      (fun a ha => (old a ha).1) x (incl hx)
    rw [normalized] at bound
    refine ((le_div_iff₀ (sub_pos.mpr small)).mpr ?_).trans h1
    apply le_of_mul_le_mul_right _ sp
    calc (B-1)*(D-x 0)*w 1 = (w 0:ℝ)*(D-x 0) := by rw [mul_right_comm,slope]
         _ ≤ _ := by change _ ≤ (x 1-E)*w 1; linarith only [bound]
  let Y := faceOrdinates (polygon z) (B-1)
  have nn : 0 ∈ lowerBounds Y := by
    rintro y ⟨x,hx,small,_,h2⟩
    have hx2 := local_equation_third_nonneg _ _ _ x hx
    exact (div_nonneg (by simpa using hx2) (sub_pos.mpr small).le).trans h2
  have atPoint := csInf_le ⟨0,nn⟩ (show y ∈ Y from point)
  have beta := atPoint.trans cap
  obtain ⟨gamma,descent⟩ := gamma_of_residue_degree _ _ _ deg beta
  refine ⟨⟨⟨_,point,rfl⟩,low⟩,⟨_,point⟩,beta,gamma,descent,atPoint.trans fine,fun h => atPoint.trans (sharp h),?_,?_⟩
  swap
  · intro e'
    refine ⟨_,shift e',?_⟩
    rw [sub_div]
    linarith only [fine]
  rintro ⟨N,rfl⟩ width
  have pd : (1:ℝ) ≤ P.natDegree := by exact_mod_cast deg
  have ratio : projectedWidth Q/P.natDegree ≤ 1 :=
    (div_le_iff₀ (show (0:ℝ)<P.natDegree by exact_mod_cast deg)).mpr (by simpa using width.trans pd)
  by_cases di : p ∣ v 0
  · let l := p*N-v 0
    have lt : v 0 < p*N := by exact_mod_cast (show (v 0:ℝ) < p*N by linarith only [front])
    have lp : 0 < l := Nat.sub_pos_of_lt lt
    have pl : p ∣ l := Nat.dvd_sub (dvd_mul_right _ _) di
    have upper : 1 < l := lt_of_lt_of_le hp (Nat.le_of_dvd lp pl)
    have val : (l:ℝ) = p*N-v 0 := by dsimp [l]; rw [Nat.cast_sub lt.le,Nat.cast_mul]
    have cut : 1/((p:ℝ)*N-v 0) < 1 := by
      rw [← val]
      exact (div_lt_one (show (0:ℝ)<l by exact_mod_cast lp)).mpr (by exact_mod_cast upper)
    exact atPoint.trans_lt (lt_of_le_of_lt fine (by linarith only [cut,ratio]))
  · exact (atPoint.trans ((sharp (Or.inl di)).trans ratio)).trans_lt (by norm_num)

theorem contained_mixed_point_gamma_sharp (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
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
    ∃ g h : MvPowerSeries (Fin 2) (Polynomial k),
      subst exceptionalVariables M = X 1^(p-1)*g ∧ subst exceptionalVariables F = X 1^p*h ∧
      ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
        let I := Ideal.span {P}
        letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
        let R := Localization.AtPrime I
        let S := AdicCompletion (maximalIdeal R) R
        let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
        let T := fun z : MvPowerSeries (Fin 2) S => φ h-z^p+φ g*z
        let K := fun z => localEquationPolyhedron p (φ g) (T z)
        let polygon := fun z => projectedRegion (K z) D (D+d+e-1) 0
        ∀ z, K z ⊆ K 0 →
          IsLeast (Prod.fst '' polygon z) (B-1) ∧
          let Y := faceOrdinates (polygon z) (B-1)
          Y.Nonempty ∧ sInf Y ≤ 1+(⌊projectedWidth Q/P.natDegree⌋₊:ℝ) ∧
          max 1 ⌈sInf Y⌉₊ ≤ 1+⌊projectedWidth Q⌋₊ ∧
          (1 ≤ projectedWidth Q → 1 < P.natDegree → max 1 ⌈sInf Y⌉₊ < 1+⌊projectedWidth Q⌋₊) ∧
          sInf Y ≤ 1/((p:ℝ)*D-v 0)+projectedWidth Q/P.natDegree ∧
          ((¬ p ∣ v 0 ∨ ¬ p ∣ v.degree-p) → sInf Y ≤ projectedWidth Q/P.natDegree) ∧
          ((∃ N : ℕ, D=N) → projectedWidth Q ≤ 1 → sInf Y < 2) := by
  intro Q B
  obtain ⟨g,h,lin,con,all⟩ := contained_mixed_point_gamma_heights p M F boundary prep om of' w pw v nz below
    linear constant D d e integral front bounds balance
  refine ⟨g,h,lin,con,fun P irr deg off z smaller => ?_⟩
  obtain ⟨a,ne,cap,gamma,drop,fine,sharp,integer,_⟩ := all P irr deg off z smaller
  exact ⟨a,ne,cap,gamma,drop,fine,sharp,integer⟩

/-- The integer-gamma estimates for the prepared mixed point chart. -/
theorem contained_mixed_point_gamma (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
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
    ∃ g h : MvPowerSeries (Fin 2) (Polynomial k),
      subst exceptionalVariables M = X 1^(p-1)*g ∧ subst exceptionalVariables F = X 1^p*h ∧
      ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
        let I := Ideal.span {P}
        letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
        let R := Localization.AtPrime I
        let S := AdicCompletion (maximalIdeal R) R
        let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
        let T := fun z : MvPowerSeries (Fin 2) S => φ h-z^p+φ g*z
        let K := fun z => localEquationPolyhedron p (φ g) (T z)
        let polygon := fun z => projectedRegion (K z) D (D+d+e-1) 0
        ∀ z, K z ⊆ K 0 →
          IsLeast (Prod.fst '' polygon z) (B-1) ∧
          let Y := faceOrdinates (polygon z) (B-1)
          Y.Nonempty ∧ sInf Y ≤ 1+(⌊projectedWidth Q/P.natDegree⌋₊:ℝ) ∧
          max 1 ⌈sInf Y⌉₊ ≤ 1+⌊projectedWidth Q⌋₊ ∧
          (1 ≤ projectedWidth Q → 1 < P.natDegree → max 1 ⌈sInf Y⌉₊ < 1+⌊projectedWidth Q⌋₊) := by
  intro Q B
  obtain ⟨g,h,lin,con,all⟩ := contained_mixed_point_gamma_sharp p M F boundary prep om of' w pw v nz below
    linear constant D d e integral front bounds balance
  refine ⟨g,h,lin,con,fun P irr deg off z incl => ?_⟩
  obtain ⟨left,ne,cap,gamma,descent,_⟩ := all P irr deg off z incl
  exact ⟨left,ne,cap,gamma,descent⟩

end Resolution.ArtinSchreier
