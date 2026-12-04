import research.Resolution.MixedPointOrdinateDescent

/-! Extracting the first supporting exponent and an integral supporting
weight from a prepared projection whose linear terms lie beyond its center. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp
variable {k : Type*} [Field k]

private theorem weighted_exponent (w : Fin 2 → ℕ) (u : Fin 3 →₀ ℕ) (q : ℕ) :
    ((w 0:ℝ)+w 1)*(exponentPoint q u) 0 +
      w 1*((exponentPoint q u) 1+(exponentPoint q u) 2)=(sourcePointWeight w u:ℝ)/q := by
  simp only [sourcePointWeight,degree_eq_sum,Fin.sum_univ_three,exponentPoint,Nat.cast_add,Nat.cast_mul]
  ring

/-- No face, weight or exponent is given as input. The first exponent
of a minimum-sum face comes from the constant coefficient if every
linear exponent lies beyond the projection center. The integer weight
still supports the entire linear coefficient, including its far side. -/
theorem exists_prepared_supporting_weight (p : ℕ) (hp : 1<p) (M F : MvPowerSeries (Fin 3) k)
    (D s : ℝ) (N : ℕ) (dn : (p:ℝ)*D=N) (h : ℤ) (hs : (p:ℝ)*s=h)
    (behind : ∀ a, coeff a M ≠ 0 → D ≤ exponentPoint (p-1) a 0)
    (total : ∀ x ∈ polyhedron p M F, D+s ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D) :
    ∃ (w : Fin 2 → ℕ) (v : Fin 3 →₀ ℕ), 0<w 1 ∧ coeff v F ≠ 0 ∧ 0 < (p:ℝ)*D-v 0 ∧
      (∀ a, coeff a M ≠ 0 → (p-1)*sourcePointWeight w v ≤ p*sourcePointWeight w a ∧
        ((p-1)*sourcePointWeight w v=p*sourcePointWeight w a → (p-1)*v 0<p*a 0)) ∧
      (∀ a, coeff a F ≠ 0 → sourcePointWeight w v ≤ sourcePointWeight w a ∧
        (sourcePointWeight w v=sourcePointWeight w a → v 0 ≤ a 0)) ∧
      ((w 0:ℝ)+w 1)*D+w 1*s = (sourcePointWeight w v:ℝ)/p := by
  classical
  have pp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have qp : (0:ℝ)<(p-1:ℕ) := by exact_mod_cast (show 0<p-1 by omega)
  obtain ⟨x,hx,small,source,_,support⟩ := weighted_projected_slope_attained_above p M F D s 1 zero_le_one
    1 zero_le_one (fun y hy => by linarith only [total y hy]) slice
  rcases source with ⟨a,ma,rfl⟩ | ⟨a,fa,rfl⟩
  · exact False.elim (small.not_ge (behind a ma))
  let x := exponentPoint p a
  let B := weightedProjectedSlope D s 1 x
  have norm : B*(D-x 0)=x 1+x 2-s := by
    dsimp only [B,weightedProjectedSlope]; rw [one_mul,div_mul_cancel₀ _ (sub_pos.mpr small).ne']
  have support' (z) (hz : z ∈ polyhedron p M F) : B*D+s ≤ B*z 0+z 1+z 2 := by simpa only [one_mul] using support.1.2 z hz
  have first : a 0<N := by
    have le := (div_lt_iff₀ pp).mp (show (a 0:ℝ)/p<D from small)
    exact_mod_cast (show (a 0:ℝ)<N by linarith only [dn,le])
  let A : ℤ := a.degree-h-N
  have sum : a.degree=a 0+a 1+a 2 := by rw [degree_eq_sum,Fin.sum_univ_three]
  have ca : (A:ℝ)=(a 0:ℝ)+a 1+a 2-p*s-p*D := by dsimp [A]; push_cast; rw [← hs,← dn,sum]; push_cast; ring
  have nonneg : 0 ≤ A := by
    have t := total x hx
    dsimp [x,exponentPoint] at t
    have t' := mul_le_mul_of_nonneg_right t pp.le
    simp only [add_mul,div_mul_cancel₀ _ pp.ne'] at t'
    exact_mod_cast (show (0:ℝ)≤A by rw [ca]; linarith only [t'])
  let w : Fin 2 → ℕ := ![A.toNat,N-a 0]
  have sp : 0 < w 1 := Nat.sub_pos_of_lt first
  have w0 : (w 0:ℝ)=A := by exact_mod_cast Int.toNat_of_nonneg nonneg
  have w1 : (w 1:ℝ)=p*D-a 0 := by change ((N-a 0:ℕ):ℝ)=_; rw [Nat.cast_sub first.le,dn]
  have slope : B*(w 1:ℝ)=(w 0:ℝ)+w 1 := by
    have eq := congrArg (fun r : ℝ => r*p) norm
    change B*(D-(a 0:ℝ)/p)*p=((a 1:ℝ)/p+(a 2:ℝ)/p-s)*p at eq
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ pp.ne',sub_mul,add_mul,div_mul_cancel₀ _ pp.ne',div_mul_cancel₀ _ pp.ne'] at eq
    rw [w0,w1,ca]
    linarith only [eq]
  let H := ((w 0:ℝ)+w 1)*D+w 1*s
  have relation (y : Fin 3 → ℝ) :
      ((w 0:ℝ)+w 1)*y 0+w 1*(y 1+y 2)-H =
        (w 1:ℝ)*(B*y 0+y 1+y 2-(B*D+s)) := by dsimp [H]; rw [← slope]; ring
  have lower (y) (hy : y ∈ polyhedron p M F) : H ≤ ((w 0:ℝ)+w 1)*y 0+w 1*(y 1+y 2) :=
    sub_nonneg.mp ((relation y).symm ▸ mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (support' y hy)))
  have eq : H=(sourcePointWeight w a:ℝ)/p := by
    rw [← weighted_exponent]
    symm
    apply eq_of_sub_eq_zero
    change ((w 0:ℝ)+w 1)*x 0+w 1*(x 1+x 2)-H=0
    rw [relation,mul_eq_zero]; exact Or.inr (by linarith only [norm])
  let good (i : ℕ) := ∃ v, coeff v F ≠ 0 ∧ v 0=i ∧ sourcePointWeight w v=sourcePointWeight w a
  have seen : ∃ i, good i := ⟨a 0,a,fa,rfl,rfl⟩
  obtain ⟨v,fv,id,same⟩ := Nat.find_spec seen
  have least (u) (fu : coeff u F ≠ 0) (tie : sourcePointWeight w u=sourcePointWeight w a) :
      v 0 ≤ u 0 := id ▸ Nat.find_min' seen ⟨u,fu,rfl,tie⟩
  have vf : 0<(p:ℝ)*D-v 0 := by
    rw [dn]; exact sub_pos.mpr (by exact_mod_cast lt_of_le_of_lt (least a fa rfl) first)
  refine ⟨w,v,sp,fv,vf,?_,?_,by rw [same]; exact eq⟩
  · intro u mu
    have hy : exponentPoint (p-1) u ∈ polyhedron p M F := fun _ _ _ l _ => l u mu
    have lb := lower _ hy
    rw [weighted_exponent,eq,← same] at lb
    have weak := (div_le_div_iff₀ pp qp).mp lb
    refine ⟨by exact_mod_cast (show ((p-1:ℕ):ℝ)*(sourcePointWeight w v:ℝ) ≤ p*(sourcePointWeight w u:ℝ) by linarith only [weak]),fun _ => ?_⟩
    have less : (v 0:ℝ)/p < (u 0:ℝ)/(p-1:ℕ) :=
      ((div_lt_iff₀ pp).mpr (by linarith only [vf])).trans_le (behind u mu)
    have cut := (div_lt_div_iff₀ pp qp).mp less
    exact_mod_cast (show ((p-1:ℕ):ℝ)*(v 0:ℝ)<p*(u 0:ℝ) by linarith only [cut])
  · intro u fu
    have hy : exponentPoint p u ∈ polyhedron p M F := fun _ _ _ _ l => l u fu
    have lb := lower _ hy
    rw [weighted_exponent,eq,← same] at lb
    exact ⟨by exact_mod_cast (div_le_div_iff_of_pos_right pp).mp lb,fun tie => least u fu (tie.symm.trans same)⟩

/-- For a prepared mixed equation with its ramification monomial on or
beyond D, both support conditions and the supporting weight follow from
the source geometry. The comparison covers every closed point. -/
theorem prepared_mixed_point_beta (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : MvPowerSeries (Fin 3) k) (b : Fin 3 →₀ ℕ)
    (bound : ∀ a, coeff a M ≠ 0 → (p-1) • b ≤ a) (prep : IsPrepared p b F)
    (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (D d e : ℝ) (rear : D ≤ b 0) (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (offset : ∃ h : ℤ, (p:ℝ)*(d+e)=h) (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D) :
    PointChartBetaComparison p M F D d e := by
  obtain ⟨N,dn⟩ := integral
  obtain ⟨h,hs⟩ := offset
  have hp := (Fact.out : p.Prime).one_lt
  have qp : (0:ℝ)<(p-1:ℕ) := by exact_mod_cast (show 0<p-1 by omega)
  have behind (a) (nz : coeff a M ≠ 0) : D ≤ exponentPoint (p-1) a 0 := by
    refine rear.trans ((le_div_iff₀ qp).mpr ?_)
    have le : (p-1)*b 0 ≤ a 0 := (bound a nz) 0
    rw [mul_comm]; exact_mod_cast le
  obtain ⟨w,v,pw,nz,front,linear,constant,balance⟩ := exists_prepared_supporting_weight p hp M F D (d+e)
    N dn h hs behind (fun x hx => by linarith only [total x hx]) slice
  have pp : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have below : v 0 < p*b 0 := by
    exact_mod_cast (show (v 0:ℝ)<p*(b 0:ℝ) by linarith only [front,mul_le_mul_of_nonneg_left rear pp])
  exact contained_mixed_point_beta p M F b prep om of' w pw v nz below linear constant D d e
    ⟨N,dn⟩ front axis total balance

end Resolution.ArtinSchreier
