import research.Resolution.ThirdChartTwoBoundary

/-! Cossart–Piltant Proposition 6.13(3). The ordinate before the third
chart may be negative because the projection center has height 1/p. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable
variable {k : Type*} [Field k]

/-- At the minimum projected sum a coefficient can be chosen with old
ordinate at least -1. The integrality test on minimal linear exponents
includes a pure equation and a unit times a (p-1)st monomial power. -/
theorem signed_sum_coefficient_of_front (p : ℕ) (hp : 1 < p) (M F : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (linear : ∀ a, Minimal (fun u => coeff u M ≠ 0) a → exponentPoint (p-1) a 0<D → p-1 ∣ a 0)
    (total : ∀ x ∈ polyhedron p M F, D+d+1/p ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let P := projectedRegion (polyhedron p M F) D d (1/p)
    ∃ x ∈ polyhedron p M F, x 0 < D ∧
      ((∃ a, coeff a M ≠ 0 ∧ x=exponentPoint (p-1) a) ∨ (∃ a, coeff a F ≠ 0 ∧ x=exponentPoint p a)) ∧
      1/p ≤ D-x 0 ∧ 0 ≤ x 2 ∧
      let v := ((x 1-d)/(D-x 0),(x 2-1/p)/(D-x 0))
      v ∈ P ∧ (∀ u ∈ P, v.1+v.2 ≤ u.1+u.2) ∧ -1 ≤ v.2 := by
  intro P
  have pp : (0:ℝ)<p := by exact_mod_cast (show 0 < p by omega)
  have pq : (0:ℝ)<(p-1:ℕ) := by exact_mod_cast (show 0 < p-1 by omega)
  have lower (x) (hx : x ∈ polyhedron p M F) : 1*(D-x 0)+(d+1/p) ≤ x 1+1*x 2 := by
    linarith only [total x hx]
  obtain ⟨x,hx,small,actual,least,support⟩ := weighted_projected_slope_attained_above p M F D (d+1/p) 1 zero_le_one 1 zero_le_one lower slice
  let u := fun x : Fin 3 → ℝ => ((x 1-d)/(D-x 0),(x 2-1/p)/(D-x 0))
  let B := weightedProjectedSlope D (d+1/p) 1 x
  have eval (y : Fin 3 → ℝ) : weightedProjectedSlope D (d+1/p) 1 y = (u y).1+(u y).2 := by
    dsimp [weightedProjectedSlope,u]; rw [← add_div]; ring
  have pos : 0 < B := lt_of_lt_of_le zero_lt_one ((le_div_iff₀ (sub_pos.mpr small)).mpr (by linarith only [lower x hx]))
  have eq : B*(D-x 0)=x 1+1*x 2-(d+1/p) := div_mul_cancel₀ _ (sub_pos.mpr small).ne'
  have grid : (∃ n : ℕ, (p:ℝ)*x 0=n) ∧ 0 ≤ x 2 := by
    rcases actual with ⟨a,active,eqx⟩ | ⟨a,_,eqx⟩
    · obtain ⟨b,le,minimal⟩ := exists_minimal_le_of_wellFoundedLT (fun z => coeff z M ≠ 0) a active
      let y := exponentPoint (p-1) b
      have ym : y ∈ polyhedron p M F := fun _ _ _ inc _ => inc b minimal.prop
      have low (j : Fin 3) : y j ≤ x j := by
        rw [eqx]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le j)) pq.le
      have ly := support.1.2 y ym
      change B*D+(d+1/p) ≤ B*y 0+y 1+1*y 2 at ly
      have same : x 0=y 0 := le_antisymm (le_of_mul_le_mul_left (show B*x 0 ≤ B*y 0 by linarith only [eq,ly,low 1,low 2]) pos) (low 0)
      obtain ⟨j,div⟩ := linear b minimal ((low 0).trans_lt small)
      have val : y 0=j := by change (b 0:ℝ)/(p-1:ℕ)=j; rw [div,Nat.cast_mul,mul_div_cancel_left₀ _ pq.ne']
      refine ⟨⟨p*j,by rw [same,val,Nat.cast_mul]⟩,?_⟩
      rw [eqx]; exact div_nonneg (Nat.cast_nonneg _) pq.le
    · rw [eqx]
      exact ⟨⟨a 0,mul_div_cancel₀ _ pp.ne'⟩,div_nonneg (Nat.cast_nonneg _) pp.le⟩
  obtain ⟨⟨n,ngrid⟩,top⟩ := grid
  obtain ⟨N,cap⟩ := integral
  have lt : n < N := by exact_mod_cast (show (n:ℝ)<N by rw [← ngrid,← cap]; exact mul_lt_mul_of_pos_left small pp)
  have gap : 1/p ≤ D-x 0 := (div_le_iff₀ pp).mpr (by
    have dist : (n:ℝ)+1 ≤ N := by exact_mod_cast lt
    linarith only [dist,cap,ngrid])
  refine ⟨x,hx,small,actual,gap,top,⟨x,hx,small,le_rfl,le_rfl⟩,?_,(le_div_iff₀ (sub_pos.mpr small)).mpr (by linarith only [gap,top])⟩
  rintro v ⟨y,hy,sy,h₁,h₂⟩
  have min := least.2 (show weightedProjectedSlope D (d+1/p) 1 y ∈ _ from ⟨y,hy,sy,rfl⟩)
  rw [eval,eval] at min
  exact min.trans (add_le_add h₁ h₂)

theorem signed_sum_coefficient (p : ℕ) (hp : 1 < p) (M F : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (linear : ∀ a, Minimal (fun u => coeff u M ≠ 0) a → p-1 ∣ a 0)
    (total : ∀ x ∈ polyhedron p M F, D+d+1/p ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let P := projectedRegion (polyhedron p M F) D d (1/p)
    ∃ x ∈ polyhedron p M F, x 0 < D ∧
      ((∃ a, coeff a M ≠ 0 ∧ x=exponentPoint (p-1) a) ∨ (∃ a, coeff a F ≠ 0 ∧ x=exponentPoint p a)) ∧
      1/p ≤ D-x 0 ∧ 0 ≤ x 2 ∧
      let v := ((x 1-d)/(D-x 0),(x 2-1/p)/(D-x 0))
      v ∈ P ∧ (∀ u ∈ P, v.1+v.2 ≤ u.1+u.2) ∧ -1 ≤ v.2 :=
  signed_sum_coefficient_of_front p hp M F D d integral (fun a h _ => linear a h) total slice

/-- The projected supporting coefficient yields a polygon point. -/
theorem signed_sum_witness_of_front (p : ℕ) (hp : 1 < p) (M F : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (linear : ∀ a, Minimal (fun u => coeff u M ≠ 0) a → exponentPoint (p-1) a 0<D → p-1 ∣ a 0)
    (total : ∀ x ∈ polyhedron p M F, D+d+1/p ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let P := projectedRegion (polyhedron p M F) D d (1/p)
    ∃ v ∈ P, (∀ u ∈ P, v.1+v.2 ≤ u.1+u.2) ∧ -1 ≤ v.2 := by
  intro P
  obtain ⟨x,_,_,_,_,_,hit,min,ord⟩  := signed_sum_coefficient_of_front p hp M F D d integral linear total slice
  exact ⟨_,hit,min,ord⟩

/-- The projected supporting coefficient yields a polygon point. -/
theorem signed_sum_witness (p : ℕ) (hp : 1 < p) (M F : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (linear : ∀ a, Minimal (fun u => coeff u M ≠ 0) a → p-1 ∣ a 0)
    (total : ∀ x ∈ polyhedron p M F, D+d+1/p ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let P := projectedRegion (polyhedron p M F) D d (1/p)
    ∃ v ∈ P, (∀ u ∈ P, v.1+v.2 ≤ u.1+u.2) ∧ -1 ≤ v.2 :=
  signed_sum_witness_of_front p hp M F D d integral (fun a h _ => linear a h) total slice

private theorem signed_gamma_bound (C β W : ℝ) (nn : 0 ≤ W) (left : W ≤ C+1) (right : W ≤ β-C) :
    1+⌊W⌋₊ ≤ 1+⌊β⌋₊ ∧
      (2 ≤ 1+⌊β⌋₊ → 1+⌊β⌋₊ ≤ 1+⌊W⌋₊ → 1+⌊β⌋₊=2 ∧ 1 ≤ β ∧ β < 2 ∧ 1 ≤ β-C ∧
        (β=1 → C=0 ∧ W=1)) := by
  have low := Nat.floor_le nn
  have hi := Nat.lt_floor_add_one β
  have twice : 2*(⌊W⌋₊:ℝ) ≤ β+1 := by linarith
  have less : 2*⌊W⌋₊ < ⌊β⌋₊+2 := by exact_mod_cast (show 2*(⌊W⌋₊:ℝ) < (⌊β⌋₊:ℝ)+2 by linarith)
  constructor
  · omega
  · intro old keep
    have old1 : ⌊β⌋₊=1 := by omega
    have w1 : ⌊W⌋₊=1 := by omega
    have bn := (Nat.one_le_floor_iff β).mp old1.ge
    rw [old1,Nat.cast_one] at hi
    rw [w1,Nat.cast_one] at low
    exact ⟨by omega,bn,by linarith,by linarith,fun he => ⟨by linarith,by linarith⟩⟩

/-- For the signed projection the third-chart gamma falls strictly when
the old gamma exceeds two. Equality at gamma two and beta one forces
signed C=0 and transformed width one, as in Lemma 6.15(2). -/
theorem signed_two_boundary_third_chart_of_front (p : ℕ) (hp : 1 < p) (M F M' F' : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (lin : subst (chartVariable {0,1} 2) M=X 2^(p-1)*M') (con : subst (chartVariable {0,1} 2) F=X 2^p*F')
    (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (linear : ∀ a, Minimal (fun u => coeff u M ≠ 0) a → exponentPoint (p-1) a 0<D → p-1 ∣ a 0)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ D+d+1/p ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let P := projectedRegion (polyhedron p M F) D d (1/p)
    let Q := projectedRegion (polyhedron p M' F') D d (D+d+1/p-1)
    let A := sInf (Prod.fst '' P)
    let C := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' P)-A
    let β := sInf (faceOrdinates P A)
    sInf (Prod.fst '' Q)=A ∧ sInf (Prod.snd '' Q)=A+C-1 ∧ sInf (faceOrdinates Q A)=A+β-1 ∧
      0 ≤ projectedWidth Q ∧ projectedWidth Q ≤ min (C+1) (β-C) ∧ 1+⌊projectedWidth Q⌋₊ ≤ 1+⌊β⌋₊ ∧
      (2 ≤ 1+⌊β⌋₊ → 1+⌊β⌋₊ ≤ 1+⌊projectedWidth Q⌋₊ → 1+⌊β⌋₊=2 ∧ 1 ≤ β ∧ β < 2 ∧ 1 ≤ β-C ∧
        (β=1 → C=0 ∧ projectedWidth Q=1)) := by
  intro P Q A C β
  have axis (x) (hx : x ∈ polyhedron p M F) := (bounds x hx).1
  have total (x) (hx : x ∈ polyhedron p M F) := (bounds x hx).2
  obtain ⟨v,hv,min,ord⟩ := signed_sum_witness_of_front p hp M F D d integral linear total slice
  have action := projected_region_point_transform p hp M F M' F' D d (1/p) lin con axis total
  have sect := first_ordinate_section_nonempty p M F D d (1/p) axis slice
  have low (u : ℝ × ℝ) (hu : u ∈ P) : 0 ≤ u.1 := by
    obtain ⟨x,hx,small,h₁,_⟩ := hu
    exact (div_nonneg (sub_nonneg.mpr (axis x hx)) (sub_pos.mpr small).le).trans h₁
  obtain ⟨a,b,vert,nn,cap⟩ := signed_third_chart_image action low v hv min sect
  have least : IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' P) (v.1+v.2) :=
    ⟨⟨_,hv,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact min u hu⟩
  have result : sInf (Prod.snd '' Q)=A+C-1 := by dsimp only [C]; rw [least.csInf_eq,b]; ring
  have left : projectedWidth Q ≤ C+1 := (cap.trans (min_le_left _ _)).trans (by linarith only [ord])
  have right : projectedWidth Q ≤ β-C := cap.trans (min_le_right _ _)
  exact ⟨a,result,vert,nn,le_min left right,signed_gamma_bound C β _ nn left right⟩

/-- For the signed projection the third-chart gamma falls strictly when
the old gamma exceeds two. Equality at gamma two and beta one forces
signed C=0 and transformed width one, as in Lemma 6.15(2). -/
theorem signed_two_boundary_third_chart (p : ℕ) (hp : 1 < p) (M F M' F' : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (lin : subst (chartVariable {0,1} 2) M=X 2^(p-1)*M') (con : subst (chartVariable {0,1} 2) F=X 2^p*F')
    (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (linear : ∀ a, Minimal (fun u => coeff u M ≠ 0) a → p-1 ∣ a 0)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ D+d+1/p ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let P := projectedRegion (polyhedron p M F) D d (1/p)
    let Q := projectedRegion (polyhedron p M' F') D d (D+d+1/p-1)
    let A := sInf (Prod.fst '' P)
    let C := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' P)-A
    let β := sInf (faceOrdinates P A)
    sInf (Prod.fst '' Q)=A ∧ sInf (Prod.snd '' Q)=A+C-1 ∧ sInf (faceOrdinates Q A)=A+β-1 ∧
      0 ≤ projectedWidth Q ∧ projectedWidth Q ≤ min (C+1) (β-C) ∧ 1+⌊projectedWidth Q⌋₊ ≤ 1+⌊β⌋₊ ∧
      (2 ≤ 1+⌊β⌋₊ → 1+⌊β⌋₊ ≤ 1+⌊projectedWidth Q⌋₊ → 1+⌊β⌋₊=2 ∧ 1 ≤ β ∧ β < 2 ∧ 1 ≤ β-C ∧
        (β=1 → C=0 ∧ projectedWidth Q=1)) :=
  signed_two_boundary_third_chart_of_front p hp M F M' F' D d lin con integral (fun a h _ => linear a h) bounds slice

/-- In the signed equality case with beta one, an actual coefficient
attaining the minimum must have third exponent zero and lie precisely a
distance 1/p in front of D. This produces the unit-index term, or the
alternative contributed by the linear coefficient, without assuming it. -/
theorem signed_gamma_two_source_of_front (p : ℕ) (hp : 1 < p) (M F M' F' : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (lin : subst (chartVariable {0,1} 2) M=X 2^(p-1)*M') (con : subst (chartVariable {0,1} 2) F=X 2^p*F')
    (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (linear : ∀ a, Minimal (fun u => coeff u M ≠ 0) a → exponentPoint (p-1) a 0<D → p-1 ∣ a 0)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ D+d+1/p ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let P := projectedRegion (polyhedron p M F) D d (1/p)
    let Q := projectedRegion (polyhedron p M' F') D d (D+d+1/p-1)
    let A := sInf (Prod.fst '' P)
    sInf (faceOrdinates P A)=1 → 1+⌊projectedWidth Q⌋₊=2 →
      sInf (Prod.fst '' Q)=A ∧ sInf (Prod.snd '' Q)=A-1 ∧ projectedWidth Q=1 ∧
      sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)=2*A ∧
      ∃ x ∈ polyhedron p M F, D-x 0=1/p ∧ x 2=0 ∧ (x 1-d)/(D-x 0)=A+1 ∧
        ((∃ a, coeff a M ≠ 0 ∧ x=exponentPoint (p-1) a) ∨ (∃ a, coeff a F ≠ 0 ∧ x=exponentPoint p a)) := by
  intro P Q A beta gamma
  let C := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' P)-A
  have axis (x) (hx : x ∈ polyhedron p M F) := (bounds x hx).1
  have total (x) (hx : x ∈ polyhedron p M F) := (bounds x hx).2
  obtain ⟨x,hx,small,active,gap,top,hit,min,lower⟩ := signed_sum_coefficient_of_front p hp M F D d integral linear total slice
  let v := ((x 1-d)/(D-x 0),(x 2-1/p)/(D-x 0))
  have action := projected_region_point_transform p hp M F M' F' D d (1/p) lin con axis total
  have nonempty := first_ordinate_section_nonempty p M F D d (1/p) axis slice
  have low (u : ℝ × ℝ) (hu : u ∈ P) : 0 ≤ u.1 := by
    obtain ⟨t,ht,lt,h,_⟩ := hu
    exact (div_nonneg (sub_nonneg.mpr (axis t ht)) (sub_pos.mpr lt).le).trans h
  have res := signed_third_chart_image action low v hit min nonempty
  obtain ⟨a,b,_,nn,cap⟩ := res
  have left : projectedWidth Q ≤ C-v.2 := cap.trans (min_le_left _ _)
  have right : projectedWidth Q ≤ sInf (faceOrdinates P A)-C := cap.trans (min_le_right _ _)
  rw [beta] at right
  have floor : ⌊projectedWidth Q⌋₊=1 := by omega
  have atLeast := Nat.floor_le nn
  change (⌊projectedWidth Q⌋₊:ℝ) ≤ projectedWidth Q at atLeast
  rw [floor,Nat.cast_one] at atLeast
  change -1 ≤ v.2 at lower
  have ord : v.2= -1 := by linarith
  have first : C=0 := by linarith
  have width : projectedWidth Q=1 := by linarith
  have least : IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' P) (v.1+v.2) :=
    ⟨⟨_,hit,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact min u hu⟩
  dsimp only [C] at first
  rw [least.csInf_eq] at first
  change (x 2-1/p)/(D-x 0)= -1 at ord
  have eq := (div_eq_iff (sub_pos.mpr small).ne').mp ord
  have depth : D-x 0=1/p := by linarith only [gap,top,eq]
  have height : x 2=0 := by linarith only [depth,eq]
  change sInf (Prod.fst '' Q)=A at a
  change sInf (Prod.snd '' Q)=v.1+v.2-1 at b
  have y : sInf (Prod.snd '' Q)=A-1 := by linarith only [first,b]
  have sum : sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)=2*A := by
    unfold projectedWidth at width
    rw [a,y] at width
    linarith
  change v.2= -1 at ord
  exact ⟨a,y,width,sum,x,hx,depth,height,by change v.1=A+1; linarith only [first,ord],active⟩

theorem signed_gamma_two_source (p : ℕ) (hp : 1 < p) (M F M' F' : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (lin : subst (chartVariable {0,1} 2) M=X 2^(p-1)*M') (con : subst (chartVariable {0,1} 2) F=X 2^p*F')
    (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (linear : ∀ a, Minimal (fun u => coeff u M ≠ 0) a → p-1 ∣ a 0)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ D+d+1/p ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let P := projectedRegion (polyhedron p M F) D d (1/p)
    let Q := projectedRegion (polyhedron p M' F') D d (D+d+1/p-1)
    let A := sInf (Prod.fst '' P)
    sInf (faceOrdinates P A)=1 → 1+⌊projectedWidth Q⌋₊=2 →
      sInf (Prod.fst '' Q)=A ∧ sInf (Prod.snd '' Q)=A-1 ∧ projectedWidth Q=1 ∧
      sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)=2*A ∧
      ∃ x ∈ polyhedron p M F, D-x 0=1/p ∧ x 2=0 ∧ (x 1-d)/(D-x 0)=A+1 ∧
        ((∃ a, coeff a M ≠ 0 ∧ x=exponentPoint (p-1) a) ∨ (∃ a, coeff a F ≠ 0 ∧ x=exponentPoint p a)) :=
  signed_gamma_two_source_of_front p hp M F M' F' D d lin con integral (fun a h _ => linear a h) bounds slice

end Resolution.ArtinSchreier
