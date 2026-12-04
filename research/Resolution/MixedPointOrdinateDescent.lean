import research.Resolution.PurePointOrdinateDescent
import research.Resolution.PreparedMixedPointGamma

/-! The ordinate in a mixed Artin–Schreier chart at the closed points of
the full exceptional line, including the signed projection. -/
noncomputable section
namespace Resolution.ArtinSchreier
universe u
open MvPowerSeries Finsupp IsLocalRing
variable {k : Type*} [Field k]

/-- The two divided coefficients admit a comparison at every closed point
of the exceptional affine line, after any translation shrinking the polyhedron. -/
def PointChartComparedWithSeries {k : Type u} [Field k] (p : ℕ) (M F : MvPowerSeries (Fin 3) k) (D d e e' : ℝ) (rel : ∀ {S : Type u} [CommRing S] [IsLocalRing S], Polynomial k → ℝ → ℝ → ℝ → MvPowerSeries (Fin 2) S → Prop) : Prop :=
    let Q := projectedRegion (polyhedron p M F) D d e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    let β := sInf (faceOrdinates Q (sInf (Prod.fst '' Q)))
    ∃ g h : MvPowerSeries (Fin 2) (Polynomial k),
      subst exceptionalVariables M=X 1^(p-1)*g ∧ subst exceptionalVariables F=X 1^p*h ∧
      ∀ (P : Polynomial k) (irr : Irreducible P),
        let I := Ideal.span {P}
        letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
        let R := Localization.AtPrime I
        let S := AdicCompletion (maximalIdeal R) R
        let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
        let T := fun z : MvPowerSeries (Fin 2) S => φ h-z^p+φ g*z
        let K := fun z => localEquationPolyhedron p (φ g) (T z)
        let polygon := fun z => projectedRegion (K z) D (D+d+e-1) e'
        ∀ z, K z ⊆ K 0 → BddBelow (faceOrdinates (polygon z) (B-1)) →
          let β' := sInf (faceOrdinates (polygon z) (sInf (Prod.fst '' polygon z)))
          IsLeast (Prod.fst '' polygon z) (B-1) ∧ rel P B β β' (T z)

def PointChartComparedTo (p : ℕ) (M F : MvPowerSeries (Fin 3) k) (D d e e' : ℝ) (rel : ℕ → ℝ → ℝ → Prop) : Prop :=
  PointChartComparedWithSeries p M F D d e e' (fun {_} _ _ P _ β β' _ => rel P.natDegree β β')

/-- Comparison with the same projection convention at both points. -/
def PointChartBetaComparison (p : ℕ) (M F : MvPowerSeries (Fin 3) k) (D d e : ℝ) : Prop :=
  PointChartComparedTo p M F D d e e (fun q β β' => β' ≤ β ∧ (1<q → 0 ≤ β → 1<p*e+β → β'<β))

/-- The order on the surviving row and its integral denominator control
both projection conventions at the target. -/
def ChartRowEstimate (p : ℕ) (e e' : ℝ) (q : ℕ) (β β' : ℝ) (l n : ℕ) : Prop :=
  0<l ∧ β' ≤ ((n:ℝ)-p*e')/l ∧ (n:ℝ) ≤ p*e+l*β ∧ (0<n → ((q*(n-1)+1:ℕ):ℝ) ≤ p*e+l*β) ∧
    (1<q → 0 ≤ β → 1<p*e+β → (n:ℝ) < p*e+l*β)

def ChartRowBound (p : ℕ) (e e' : ℝ) (q : ℕ) (β β' : ℝ) : Prop :=
  ∃ l n : ℕ, ChartRowEstimate p e e' q β β' l n

/-- An actual first-face coefficient in the completed equation, together
with its exceptional order and the integral index used to normalize it. -/
def HasOrdinateCoefficient {S : Type*} [CommRing S] [IsLocalRing S] (p q : ℕ)
    (D E e e' A β β' W C : ℝ) (off : Prop) (Y : MvPowerSeries (Fin 2) S) : Prop :=
  ∃ i m l n : ℕ, IsGreatest {r : ℕ | coeff (planeIndex i m) Y ∈ maximalIdeal S^r} n ∧
    (l:ℝ)=(p:ℝ)*D-i ∧ ((m:ℝ)-p*E)/l=A ∧ ChartRowEstimate p e e' q β β' l n ∧
      (off → (n:ℝ) ≤ 1+l*W/q) ∧ (n:ℝ) ≤ p*e+l*C ∧ C ≤ β

/-- A nonrational closed point with ordinary ordinate one at both ends
can occur only when pD and the transverse numerator have these residues. -/
def UnitOrdinateCongruences (p q : ℕ) (D E e e' A β β' : ℝ) : Prop :=
  1<q → e=0 → e'=0 → β=1 → β'=1 →
    ∃ a b : ℕ, (p:ℝ)*D=p*a+1 ∧ A+p*E=p*b

private theorem unit_ordinate_indices {p q l n : ℕ} (ext : 1<q) (row : ChartRowEstimate p 0 0 q 1 1 l n) :
    l=1 ∧ n=1 := by
  obtain ⟨lp,top,weak,decay,_⟩ := row
  have pos : (0:ℝ)<l := by exact_mod_cast lp
  simp only [mul_zero,sub_zero,zero_add,mul_one] at top weak decay
  have ge : l ≤ n := by exact_mod_cast (show (l:ℝ) ≤ n by simpa using (le_div_iff₀ pos).mp top)
  have le : n ≤ l := by exact_mod_cast weak
  have eq : n=l := le_antisymm le ge
  subst n
  have cap : q*(l-1)+1 ≤ l := by exact_mod_cast decay lp
  have lower := Nat.mul_le_mul_right (l-1) (show 2 ≤ q by omega)
  constructor <;> omega

theorem ChartRowBound.sameProjection {p q : ℕ} {e β β' : ℝ} (h : ChartRowBound p e e q β β') :
    β' ≤ β ∧ (1<q → 0 ≤ β → 1<p*e+β → β'<β) := by
  obtain ⟨l,n,lp,cap,weak,_,strict⟩ := h
  have pos : (0:ℝ)<l := by exact_mod_cast lp
  exact ⟨cap.trans ((div_le_iff₀ pos).mpr (by rw [mul_comm]; linarith only [weak])),
    fun ext nn large => cap.trans_lt ((div_lt_iff₀ pos).mpr (by rw [mul_comm]; linarith only [strict ext nn large]))⟩

/-- If the first supporting exponent comes from the prepared constant term,
the mixed transform does not increase beta. Every nontrivial residue
extension strictly lowers it above the pure-case threshold. -/
theorem contained_mixed_point_coefficients_and_congruences (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : MvPowerSeries (Fin 3) k) (boundary : Fin 3 →₀ ℕ) (prep : IsPrepared p boundary F)
    (om : ((p-1 : ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (w : Fin 2 → ℕ) (pw : 0 < w 1) (v : Fin 3 →₀ ℕ) (nz : coeff v F ≠ 0)
    (below : v 0 < p*boundary 0)
    (linear : ∀ u, coeff u M ≠ 0 → (p-1)*sourcePointWeight w v ≤ p*sourcePointWeight w u ∧
      ((p-1)*sourcePointWeight w v = p*sourcePointWeight w u → (p-1)*v 0 < p*u 0))
    (constant : ∀ u, coeff u F ≠ 0 → sourcePointWeight w v ≤ sourcePointWeight w u ∧
      (sourcePointWeight w v = sourcePointWeight w u → v 0 ≤ u 0))
    (D d e : ℝ) (integral : ∃ N : ℕ, (p:ℝ)*D=N) (front : 0 < (p:ℝ)*D-v 0)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (balance : ((w 0:ℝ)+w 1)*D+w 1*(d+e) = (sourcePointWeight w v:ℝ)/p) :
    ∀ e', PointChartComparedWithSeries p M F D d e e'
      (fun {_} _ _ P B β β' Y => HasOrdinateCoefficient p P.natDegree D (D+d+e-1) e e' (B-1) β β'
        (projectedWidth (projectedRegion (polyhedron p M F) D d e))
        (B-sInf (Prod.fst '' projectedRegion (polyhedron p M F) D d e))
        ((∀ x ∈ polyhedron p M F, e ≤ x 2) ∧ ¬ P ∣ Polynomial.X) Y ∧
        UnitOrdinateCongruences p P.natDegree D (D+d+e-1) e e' (B-1) β β') := by
  intro e'
  unfold PointChartComparedWithSeries
  intro Q B β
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
  let i := v 0
  let m := v.degree-p
  let L := (p:ℝ)*D-i
  have sum : v.degree=v 0+v 1+v 2 := by rw [degree_eq_sum,Fin.sum_univ_three]
  have arith : p+m-i=v 1+v 2 := by dsimp [m,i]; omega
  have face' : IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' Q) ((((p+m-i:ℕ):ℝ)-p*(d+e))/L) := by
    rw [arith,Nat.cast_add]; exact face
  have fixed : ((m:ℝ)-p*E)/L=B-1 := by
    rw [show B=_ from face'.csInf_eq]
    exact (abscissa_change_for_slice p i m D d e (by dsimp [m,i]; omega) front).symm
  have slice : ∃ x ∈ polyhedron p M F, x 0<D := by
    refine ⟨exponentPoint p v,fun _ _ _ _ gen => gen v nz,?_⟩
    change (v 0:ℝ)/p < D
    apply (div_lt_iff₀ pp).mpr
    linarith only [front]
  obtain ⟨N,hn⟩ := integral
  have si : i<N := by exact_mod_cast (show (i:ℝ)<N by rw [← hn]; linarith only [front])
  have one : 1 ≤ L := by
    have le : (i:ℝ)+1 ≤ N := by exact_mod_cast si
    dsimp [L]; linarith only [hn,le]
  obtain ⟨g,lin⟩ := exists_exceptional_line_transform (p-1) M om
  obtain ⟨h,con⟩ := exists_exceptional_line_transform p F of'
  have active := source_exceptional_coefficient_ne_zero p F h con v nz fit
  obtain ⟨sum,full⟩ := full_face_degree_le_sum_gap p (by omega) M F h con D d e i m front active axis total slice face'
  rw [← face'.csInf_eq] at sum full
  have gap : B-sInf (Prod.fst '' Q) ≤ β := by linarith only [sum]
  obtain ⟨ml,fc⟩ := chart_support_of_source_weights p M F g h lin con w v fit linear constant
  refine ⟨g,h,lin,con,fun P irr => ?_⟩
  intro I R S φ T K polygon z smaller bounded β'
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let : IsNoetherianRing S := Resolution.Lipman.isNoetherianRing_adicCompletion (maximalIdeal R)
  let : IsRegularLocalRing S := (Resolution.Lipman.FormalPointChart.regular_completion_iff R).mpr inferInstance
  let : IsDomain S := Singularity.Algebra.isDomain_of_isRegularLocalRing S
  let base : k →+* S := (algebraMap R S).comp ((algebraMap (Polynomial k) R).comp Polynomial.C)
  let : CharP S p := charP_of_injective_ringHom base.injective p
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
  have eq := translation_on_first_face p w b (φ g) (φ h) z lin' old retained
  let H := coeff b h
  have clean := fun di dm => exceptional_slice_not_pth_power_of_prepared p boundary F prep h con i m below di dm active
  have cap := completed_full_degree p h i m active clean P irr irr.natDegree_pos z
  have cn : coeff b (T z) ≠ 0 := by
    rw [show coeff b (T z)=_ from eq]
    intro zero
    have too := (cap (H.natDegree+1) (zero ▸ Ideal.zero_mem _)).1
    exact (Nat.not_succ_le_self _) too
  obtain ⟨n,on⟩ := finite_local_coefficient_order cn
  have bound := cap n (eq ▸ on.1)
  have degree : (n:ℝ) ≤ H.natDegree := by exact_mod_cast bound.1
  have upper : (H.natDegree:ℝ) ≤ p*e+L*β := full.trans (add_le_add_right (mul_le_mul_of_nonneg_left gap front.le) _)
  have hit := local_order_projected_point_shift p (by omega) D E e' (T z) i m n front cn on
  rw [show ((m:ℝ)-p*E)/((p:ℝ)*D-i)=B-1 from fixed] at hit
  obtain ⟨x,hx,small,h1,h2⟩ := hit
  have point : (B-1,((n:ℝ)-p*e')/L) ∈ polygon z := ⟨x,subset_convexHull ℝ _ (Or.inr hx),small,h1,h2⟩
  have low : B-1 ∈ lowerBounds (Prod.fst '' polygon z) := by
    rintro _ ⟨u,⟨x,hx,small,h1,_⟩,rfl⟩
    have bound := local_equation_weight_bound p hp w _ (φ g) (φ h) (fun a ha => (lin' a ha).1)
      (fun a ha => (old a ha).1) x (incl hx)
    rw [normalized] at bound
    refine ((le_div_iff₀ (sub_pos.mpr small)).mpr ?_).trans h1
    apply le_of_mul_le_mul_right _ sp
    calc (B-1)*(D-x 0)*w 1 = (w 0:ℝ)*(D-x 0) := by rw [mul_right_comm,slope]
         _ ≤ _ := by change _ ≤ (x 1-E)*w 1; linarith only [bound]
  have left : IsLeast (Prod.fst '' polygon z) (B-1) := ⟨⟨_,point,rfl⟩,low⟩
  have beta : β' ≤ ((n:ℝ)-p*e')/L := by
    dsimp only [β']; rw [left.csInf_eq]; exact csInf_le bounded point
  have leq : ((N-i:ℕ):ℝ)=L := by dsimp [L]; rw [Nat.cast_sub si.le,hn]
  have decay (pos : 0<n) : ((P.natDegree*(n-1)+1:ℕ):ℝ) ≤ p*e+L*β := by
    have sharp := completed_degree_product_lt p h i m active clean P irr irr.natDegree_pos z n pos (eq ▸ on.1)
    exact (show ((P.natDegree*(n-1)+1:ℕ):ℝ) ≤ H.natDegree by exact_mod_cast sharp).trans upper
  have offAxis (hyp : (∀ x ∈ polyhedron p M F, e ≤ x 2) ∧ ¬ P ∣ Polynomial.X) :
      (n:ℝ) ≤ 1+(N-i:ℕ)*projectedWidth Q/P.natDegree := by
    obtain ⟨G,fac,gn,width⟩ := face_slice_degree_le_width p (Fact.out : p.Prime).pos M F h con D d e i m front active
      (fun x hx => ⟨axis x hx,hyp.1 x hx⟩) face'
    have restriction := completed_slice_order_bound p h i m _ G fac gn clean P irr irr.natDegree_pos (Or.inr hyp.2) z n (eq ▸ on.1)
    have pd : 0 < (P.natDegree:ℝ) := by exact_mod_cast irr.natDegree_pos
    have cap : (n:ℝ) ≤ 1+((G.natDegree/P.natDegree:ℕ):ℝ) := by exact_mod_cast restriction.1
    apply cap.trans (add_le_add_right _ 1)
    apply (le_div_iff₀ pd).mpr
    rw [leq]
    exact (show ((G.natDegree/P.natDegree:ℕ):ℝ)*P.natDegree ≤ G.natDegree by exact_mod_cast Nat.div_mul_le_self G.natDegree P.natDegree).trans width
  have row : ChartRowEstimate p e e' P.natDegree β β' (N-i) n := by
    refine ⟨Nat.sub_pos_of_lt si,leq.symm ▸ beta,leq.symm ▸ degree.trans upper,leq.symm ▸ decay,?_⟩
    rw [leq]
    intro ext nn large
    have large' : 1 < p*e+L*β := large.trans_le (by linarith only [le_mul_of_one_le_left nn one])
    have strict : (n:ℝ) < p*e+L*β := by
      by_cases big : 1 < H.natDegree
      · exact lt_of_lt_of_le (by exact_mod_cast bound.2 ext big) upper
      · have small : (H.natDegree:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt big
        exact (degree.trans small).trans_lt large'
    exact strict
  refine ⟨left,⟨i,m,N-i,n,on,leq,leq.symm ▸ fixed,row,offAxis,leq.symm ▸ degree.trans full,gap⟩,?_⟩
  intro ext e₀ e'₀ b₁ b'₁
  rw [e₀,e'₀,b₁,b'₁] at row
  obtain ⟨l₁,n₁⟩ := unit_ordinate_indices ext row
  have unit : L=1 := by simpa only [l₁,Nat.cast_one] using leq.symm
  have capH : H.natDegree ≤ 1 := by
    rw [e₀,unit,b₁] at upper
    exact_mod_cast (show (H.natDegree:ℝ) ≤ 1 by linarith only [upper])
  have fac : coeff (planeIndex i m) h=Polynomial.X^0*H := by simp [H,b,i,m]
  have restrict := (completed_slice_order_bound p h i m 0 H fac active clean P irr irr.natDegree_pos
    (Or.inl rfl) z n (eq ▸ on.1)).2.1
  have cannot (bad : ¬ p ∣ i ∨ ¬ p ∣ m) : False := by
    have div := restrict (bad.elim Or.inl (fun h => Or.inr (Or.inl h)))
    rw [Nat.div_eq_of_lt (by omega : H.natDegree<P.natDegree),n₁] at div
    omega
  have divides : p ∣ i ∧ p ∣ m := ⟨by_contra (fun bad => cannot (Or.inl bad)),by_contra (fun bad => cannot (Or.inr bad))⟩
  obtain ⟨⟨a,ia⟩,⟨b₁,mb⟩⟩ := divides
  refine ⟨a,b₁,?_,?_⟩
  · change (p:ℝ)*D-i=1 at unit
    rw [ia,Nat.cast_mul] at unit
    linarith only [unit]
  · rw [unit,div_one,mb,Nat.cast_mul] at fixed
    change B-1+p*E=p*b₁
    linarith only [fixed]

/-- The order bounds of the supporting coefficient. -/
theorem contained_mixed_point_coefficients (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : MvPowerSeries (Fin 3) k) (boundary : Fin 3 →₀ ℕ) (prep : IsPrepared p boundary F)
    (om : ((p-1 : ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (w : Fin 2 → ℕ) (pw : 0 < w 1) (v : Fin 3 →₀ ℕ) (nz : coeff v F ≠ 0)
    (below : v 0 < p*boundary 0)
    (linear : ∀ u, coeff u M ≠ 0 → (p-1)*sourcePointWeight w v ≤ p*sourcePointWeight w u ∧
      ((p-1)*sourcePointWeight w v = p*sourcePointWeight w u → (p-1)*v 0 < p*u 0))
    (constant : ∀ u, coeff u F ≠ 0 → sourcePointWeight w v ≤ sourcePointWeight w u ∧
      (sourcePointWeight w v = sourcePointWeight w u → v 0 ≤ u 0))
    (D d e : ℝ) (integral : ∃ N : ℕ, (p:ℝ)*D=N) (front : 0 < (p:ℝ)*D-v 0)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (balance : ((w 0:ℝ)+w 1)*D+w 1*(d+e) = (sourcePointWeight w v:ℝ)/p) :
    ∀ e', PointChartComparedWithSeries p M F D d e e'
      (fun {_} _ _ P B β β' Y => HasOrdinateCoefficient p P.natDegree D (D+d+e-1) e e' (B-1) β β'
        (projectedWidth (projectedRegion (polyhedron p M F) D d e))
        (B-sInf (Prod.fst '' projectedRegion (polyhedron p M F) D d e))
        ((∀ x ∈ polyhedron p M F, e ≤ x 2) ∧ ¬ P ∣ Polynomial.X) Y) := by
  intro e'
  obtain ⟨g,h,lin,con,all⟩ := contained_mixed_point_coefficients_and_congruences p M F boundary prep om of' w pw v nz
    below linear constant D d e integral front axis total balance e'
  exact ⟨g,h,lin,con,fun P irr z smaller bounded =>
    let result := all P irr z smaller bounded
    ⟨result.1,result.2.1⟩⟩

theorem contained_mixed_point_rows (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : MvPowerSeries (Fin 3) k) (boundary : Fin 3 →₀ ℕ) (prep : IsPrepared p boundary F)
    (om : ((p-1 : ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (w : Fin 2 → ℕ) (pw : 0 < w 1) (v : Fin 3 →₀ ℕ) (nz : coeff v F ≠ 0)
    (below : v 0 < p*boundary 0)
    (linear : ∀ u, coeff u M ≠ 0 → (p-1)*sourcePointWeight w v ≤ p*sourcePointWeight w u ∧
      ((p-1)*sourcePointWeight w v = p*sourcePointWeight w u → (p-1)*v 0 < p*u 0))
    (constant : ∀ u, coeff u F ≠ 0 → sourcePointWeight w v ≤ sourcePointWeight w u ∧
      (sourcePointWeight w v = sourcePointWeight w u → v 0 ≤ u 0))
    (D d e : ℝ) (integral : ∃ N : ℕ, (p:ℝ)*D=N) (front : 0 < (p:ℝ)*D-v 0)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (balance : ((w 0:ℝ)+w 1)*D+w 1*(d+e) = (sourcePointWeight w v:ℝ)/p) :
    ∀ e', PointChartComparedTo p M F D d e e' (ChartRowBound p e e') := by
  intro e'
  obtain ⟨g,h,lin,con,all⟩ := contained_mixed_point_coefficients p M F boundary prep om of' w pw v nz below
    linear constant D d e integral front axis total balance e'
  refine ⟨g,h,lin,con,fun P irr z smaller bounded => ?_⟩
  obtain ⟨left,_,_,l,n,_,_,_,row,_⟩ := all P irr z smaller bounded
  exact ⟨left,l,n,row⟩

/-- In a fixed projection the row bounds give a weak drop, strict after a
nontrivial residue extension above the ordinary or signed threshold. -/
theorem contained_mixed_point_beta (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : MvPowerSeries (Fin 3) k) (boundary : Fin 3 →₀ ℕ) (prep : IsPrepared p boundary F)
    (om : ((p-1 : ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (w : Fin 2 → ℕ) (pw : 0 < w 1) (v : Fin 3 →₀ ℕ) (nz : coeff v F ≠ 0)
    (below : v 0 < p*boundary 0)
    (linear : ∀ u, coeff u M ≠ 0 → (p-1)*sourcePointWeight w v ≤ p*sourcePointWeight w u ∧
      ((p-1)*sourcePointWeight w v = p*sourcePointWeight w u → (p-1)*v 0 < p*u 0))
    (constant : ∀ u, coeff u F ≠ 0 → sourcePointWeight w v ≤ sourcePointWeight w u ∧
      (sourcePointWeight w v = sourcePointWeight w u → v 0 ≤ u 0))
    (D d e : ℝ) (integral : ∃ N : ℕ, (p:ℝ)*D=N) (front : 0 < (p:ℝ)*D-v 0)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (balance : ((w 0:ℝ)+w 1)*D+w 1*(d+e) = (sourcePointWeight w v:ℝ)/p) :
    PointChartBetaComparison p M F D d e := by
  obtain ⟨g,h,lin,con,all⟩ := contained_mixed_point_rows p M F boundary prep om of' w pw v nz below linear constant D d e integral front axis total balance e
  refine ⟨g,h,lin,con,fun P irr z smaller bounded => ?_⟩
  obtain ⟨left,row⟩ := all P irr z smaller bounded
  exact ⟨left,row.sameProjection⟩

end Resolution.ArtinSchreier
