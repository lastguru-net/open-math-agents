import research.Resolution.SectionFrames

/-! Coordinate changes between the two relative curve charts, with slopes
in the ring of formal functions along their common axis. -/
noncomputable section
namespace Resolution.PointTransform.SectionFrame
open MvPowerSeries Resolution.Inseparable
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k
local notation:max "Base" i:arg => MvPowerSeries {l : σ // l≠i} k

private theorem fixed_chart_remainder (i j : σ) (ij : i≠j) (b : Base i) (f : S) :
    ∃ r : S, sectionPull i j b f=axisInclude i j (axisRestrict i j f)+X j*r := by
  apply chart_axis_remainder i j ij _ (sectionChart_hasSubst i j b)
  · rw [sectionChart_apply,if_pos rfl]; exact dvd_mul_right _ _
  · rw [sectionChart_apply,if_neg ij.symm]
  · intro l li _; exact if_neg li

/-- Select a section on the fixed chart so that the transformed short
coordinate has the specified intercept along the exceptional divisor. -/
private theorem choose_intercept (q : SectionFrame σ k) (i j : σ) (ij : i≠j) (t : AxisScalars i j k) :
    let K := axisInclude (k := k) i j
    let π := axisRestrict (k := k) i j
    ∃ (b : Base i) (U D : S),
      sectionPull i j b (q.long j)=X j*(K (π (q.exceptional:S))+X j*U) ∧
      sectionPull i j b (q.short i j)=X j*(X i*K (π (q.transverse:S))+K t+X j*D) ∧
      IsUnit (K (π (q.exceptional:S))+X j*U) := by
  intro K π
  let V := Units.map π.toMonoidHom q.transverse
  let c := (t-π q.shear)*(↑V⁻¹ : AxisScalars i j k)
  have scalar : c*π (q.transverse:S)+π q.shear=t := by
    change ((t-π q.shear)*(↑V⁻¹:_))*(V:_)+π q.shear=t
    rw [mul_assoc,V.inv_mul,mul_one,sub_add_cancel]
  have ks : K c*K (π (q.transverse:S))+K (π q.shear)=K t := by rw [← map_mul,← map_add,scalar]
  obtain ⟨b,hb⟩ := axis_as_section i j c
  let f := sectionPull i j b
  have xi : f (X i)=X j*(X i+K c) := by
    unfold f sectionPull; rw [substAlgHom_X,sectionChart_apply,if_pos rfl,hb]
  have xj : f (X j)=X j := by unfold f sectionPull; rw [substAlgHom_X,sectionChart_apply,if_neg ij.symm]
  obtain ⟨U,hu⟩ := fixed_chart_remainder i j ij b (q.exceptional:S)
  obtain ⟨V',hv⟩ := fixed_chart_remainder i j ij b (q.transverse:S)
  obtain ⟨W,hw⟩ := fixed_chart_remainder i j ij b q.shear
  refine ⟨b,U,(X i+K c)*V'+W,?_,?_,hu ▸ q.exceptional.isUnit.map f⟩
  · change f (X j*(q.exceptional:S))=_
    rw [map_mul,xj,hu]
  · change f (X i*(q.transverse:S)+X j*q.shear)=_
    rw [map_add,map_mul,map_mul,xi,xj,hv,hw]
    change X j*(X i+K c)*(K (π (q.transverse:S))+X j*V')+X j*(K (π q.shear)+X j*W)=_
    linear_combination X j*ks

theorem advance_same (q : SectionFrame σ k) (i j u v : σ) (ij : i≠j) (axes : AxisOrder i j u v)
    (a : Base u) :
    ∃ (b : Base i) (r : SectionFrame σ k),
      sectionPull i j b (q.long j)=r.long j ∧
      sectionPull i j b (q.short i j)=r.long j*(r.short i j+r.toMap i j u v (transverseBase u a)) := by
  let K := axisInclude (k := k) i j
  let π := axisRestrict (k := k) i j
  let t := π (transverseBase u a)
  let A := K (π (q.exceptional:S))
  let V := K (π (q.transverse:S))
  obtain ⟨b,U,D,hL,hB,unit⟩ := choose_intercept q i j ij (t*π (q.exceptional:S))
  let L := A+X j*U
  let B := X i*V+K (t*π (q.exceptional:S))+X j*D
  obtain ⟨h,hh⟩ := slope_remainder i j u v ij axes a L
  have diff : B-slopeValue j u v a L*L=X i*V+X j*(D-K t*U-h*L) := by
    change slopeValue j u v a L=K t+X j*h at hh
    rw [hh]; dsimp only [B,L,A]; rw [map_mul]; ring
  obtain ⟨r,long,short⟩ := next_of_difference i j u v a L B V unit
    ((q.transverse.isUnit.map π).map K) ⟨_,diff⟩
  exact ⟨b,r,hL.trans long.symm,hB.trans (by rw [long,mul_assoc,short])⟩

theorem advance_swap (q : SectionFrame σ k) (i j u v : σ) (ij : i≠j) (axes : AxisOrder i j u v)
    (a : Base u) (overlap : IsUnit a) :
    ∃ (b : Base i) (r : SectionFrame σ k),
      sectionPull i j b (q.short i j)=r.long j ∧
      sectionPull i j b (q.long j)=r.long j*(r.short i j+r.toMap i j u v (transverseBase u a)) := by
  let K := axisInclude (k := k) i j
  let π := axisRestrict (k := k) i j
  let t := π (transverseBase u a)
  have tu : IsUnit t := (overlap.map (transverseBase u)).map π
  let T := tu.unit
  let U := Units.map π.toMonoidHom q.exceptional
  let A := K ((U:_)*(↑T⁻¹:AxisScalars i j k))
  let V := K (π (q.transverse:S))
  have ta : K t*A=K (π (q.exceptional:S)) := by
    change K (T:_)*K ((U:_)*(↑T⁻¹:_))=K (U:_)
    rw [← map_mul,show (T:_)*((U:_)*(↑T⁻¹:AxisScalars i j k))=(U:_) by
      rw [mul_left_comm,T.mul_inv,mul_one]]
  obtain ⟨b,B',D,hB,hL,_⟩ := choose_intercept q i j ij ((U:_)*(↑T⁻¹:_))
  let L := X i*V+A+X j*D
  let B := K (π (q.exceptional:S))+X j*B'
  have unit : IsUnit L := by
    apply isUnit_iff_constantCoeff.mpr
    change IsUnit (constantCoeff (X i*V+A+X j*D))
    simp only [map_add,map_mul,constantCoeff_X,zero_mul,zero_add,add_zero]
    exact ((U.isUnit.mul T⁻¹.isUnit).map K).map constantCoeff
  obtain ⟨h,hh⟩ := slope_remainder i j u v ij axes a L
  have diff : B-slopeValue j u v a L*L=X i*(-(K t)*V)+X j*(B'-K t*D-h*L) := by
    change slopeValue j u v a L=K t+X j*h at hh
    rw [hh]; dsimp only [B,L]; linear_combination -ta
  obtain ⟨r,long,short⟩ := next_of_difference i j u v a L B (-(K t)*V) unit
    ((tu.map K).neg.mul ((q.transverse.isUnit.map π).map K)) ⟨_,diff⟩
  exact ⟨b,r,hL.trans long.symm,hB.trans (by rw [long,mul_assoc,short])⟩

theorem exists_square (q : SectionFrame σ k) (i j u v t e : σ) (ij : i≠j) (te : t≠e)
    (axes : AxisOrder i j t e) (a : Base t)
    (move : (u=t ∧ v=e) ∨ (u=e ∧ v=t ∧ IsUnit a)) :
    ∃ (b : Base i) (r : SectionFrame σ k), ∀ f : S,
      sectionPull i j b (q.toMap i j u v f)=r.toMap i j t e (sectionPull t e a f) := by
  have out (s : σ) (st : s≠t) (se : s≠e) : s≠i := by
    rcases axes with h|h
    · rwa [← h.1]
    · rwa [← h.2]
  rcases move with ⟨rfl,rfl⟩|⟨rfl,rfl,unit⟩
  · obtain ⟨b,r,hv,hu⟩ := q.advance_same i j _ _ ij axes a
    refine ⟨b,r,square_on_pair i j _ _ _ _ te q r a b ?_ ?_ (fun s st se => ⟨st,se,out s st se⟩)⟩
    · rwa [map_transverse]
    · rwa [map_exceptional _ _ _ _ _ te]
  · obtain ⟨b,r,hv,hu⟩ := q.advance_swap i j _ _ ij axes a unit
    refine ⟨b,r,square_on_pair i j _ _ _ _ te q r a b ?_ ?_ (fun s st se => ⟨se,st,out s st se⟩)⟩
    · rwa [map_exceptional _ _ _ _ _ te.symm]
    · rwa [map_transverse]

end Resolution.PointTransform.SectionFrame
