import research.Resolution.RelativeChartAxes

/-! Triangular coordinates for a changing curve chart. Restricting the
slope of a formal section to the common axis determines the chart
transition modulo the exceptional parameter. -/
noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k
local notation:max "Base" i:arg => MvPowerSeries {l : σ // l≠i} k

def AxisOrder (i j u v : σ) : Prop := (u=i ∧ v=j) ∨ (u=j ∧ v=i)

omit [Fintype σ] [DecidableEq σ] in
theorem AxisOrder.flip {i j u v : σ} (h : AxisOrder i j u v) : AxisOrder i j v u := by
  rcases h with h|h
  · exact Or.inr h.symm
  · exact Or.inl h.symm

private def pairVars (u v : σ) (s l : S) (z : σ) : S := if z=u then s else if z=v then l else X z
private theorem pair_ok (u v : σ) (s l : S) (hs : constantCoeff s=0) (hl : constantCoeff l=0) :
    HasSubst (pairVars u v s l) := hasSubst_of_constantCoeff_zero (by
  intro z; unfold pairVars; split_ifs <;> simp [hs,hl])
private def pairMap (u v : σ) (s l : S) (hs : constantCoeff s=0) (hl : constantCoeff l=0) : S →ₐ[k] S :=
  substAlgHom (R := k) (pair_ok u v s l hs hl)

structure SectionFrame (σ k : Type*) [Field k] where
  exceptional : (MvPowerSeries σ k)ˣ
  transverse : (MvPowerSeries σ k)ˣ
  shear : MvPowerSeries σ k

namespace SectionFrame
def long (q : SectionFrame σ k) (j : σ) := X j*(q.exceptional:S)
def short (q : SectionFrame σ k) (i j : σ) := X i*(q.transverse:S)+X j*q.shear
def identity (σ k : Type*) [Field k] : SectionFrame σ k := ⟨1,1,0⟩
def toMap (q : SectionFrame σ k) (i j u v : σ) : S →ₐ[k] S :=
  pairMap u v (q.short i j) (q.long j) (by simp [short]) (by simp [long])

theorem map_transverse (q : SectionFrame σ k) (i j u v : σ) :
    q.toMap i j u v (X u)=q.short i j := by
  unfold toMap pairMap; rw [substAlgHom_X]; exact if_pos rfl
theorem map_exceptional (q : SectionFrame σ k) (i j u v : σ) (uv : u≠v) :
    q.toMap i j u v (X v)=q.long j := by
  unfold toMap pairMap; rw [substAlgHom_X]; simp [pairVars,uv.symm]
theorem map_other (q : SectionFrame σ k) (i j u v l : σ) (hu : l≠u) (hv : l≠v) :
    q.toMap i j u v (X l)=X l := by
  unfold toMap pairMap; rw [substAlgHom_X]; simp [pairVars,hu,hv]

theorem map_identity (i j : σ) (f : S) : (identity σ k).toMap i j i j f=f := by
  unfold toMap pairMap
  rw [substAlgHom_apply]
  have eq : pairVars i j ((identity σ k).short i j) ((identity σ k).long j)=X := by
    funext l; unfold pairVars; split_ifs with h g <;> simp_all [short,long,identity]
  rw [eq,subst_self]; rfl

/-- Evaluate a moving section after the new exceptional coordinate has
been chosen. This value is independent of the new transverse coordinate. -/
def slopeValue (j u v : σ) (a : Base u) (L : S) :=
  pairMap u v 0 (X j*L) (by simp) (by simp) (transverseBase u a)

theorem slope_eq (q : SectionFrame σ k) (i j u v : σ) (a : Base u) :
    q.toMap i j u v (transverseBase u a)=slopeValue j u v a (q.exceptional:S) := by
  unfold toMap slopeValue pairMap
  rw [substAlgHom_apply,substAlgHom_apply]
  apply transverseBase_congr u _ _ (pair_ok u v (q.short i j) (q.long j) (by simp [short]) (by simp [long])) (pair_ok u v 0 (X j*(q.exceptional:S)) (by simp) (by simp))
  intro l ne
  simp only [pairVars,if_neg ne,long]

theorem slope_remainder (i j u v : σ) (ij : i≠j) (axes : AxisOrder i j u v) (a : Base u) (L : S) :
    ∃ t : S, slopeValue j u v a L=axisInclude i j (axisRestrict i j (transverseBase u a))+X j*t := by
  let z := pairVars u v (0:S) (X j*L)
  have both (s : σ) (h : s=u ∨ s=v) : X j ∣ z s := by
    by_cases su : s=u
    · simp [z,pairVars,su]
    · rw [show z s=X j*L from (if_neg su).trans (if_pos (h.resolve_left su))]; exact dvd_mul_right _ _
  apply chart_axis_remainder i j ij z
  · apply both
    rcases axes with h|h
    · exact Or.inl h.1.symm
    · exact Or.inr h.2.symm
  · apply both
    rcases axes with h|h
    · exact Or.inr h.2.symm
    · exact Or.inl h.1.symm
  · intro l li lj
    rcases axes with h|h <;> simp [z,pairVars,h.1,h.2,li,lj]

/-- Divide a transformed coordinate by its exceptional unit and remove
the prescribed section. The remaining coordinate again has an invertible
transverse linear term. -/
theorem next_of_difference (i j u v : σ) (a : Base u) (L B V : S)
    (lu : IsUnit L) (vu : IsUnit V)
    (diff : ∃ w : S, B-slopeValue j u v a L*L=X i*V+X j*w) :
    ∃ r : SectionFrame σ k, r.long j=X j*L ∧ L*(r.short i j+r.toMap i j u v (transverseBase u a))=B := by
  obtain ⟨d,rfl⟩ := lu
  obtain ⟨v',rfl⟩ := vu
  obtain ⟨w,hw⟩ := diff
  let r : SectionFrame σ k := ⟨d,v'*d⁻¹,w*(↑d⁻¹:S)⟩
  refine ⟨r,rfl,?_⟩
  rw [slope_eq]
  let C := slopeValue j u v a (d:S)
  have eq : r.short i j=(X i*(v':S)+X j*w)*(↑d⁻¹:S) := by
    dsimp only [r,short,Units.val_mul]; ring
  change (d:S)*(r.short i j+C)=B
  rw [eq,← hw]
  calc
    _ = (B-C*(d:S))*((d:S)*(↑d⁻¹:S))+C*(d:S) := by ring
    _ = B := by rw [d.mul_inv,mul_one,sub_add_cancel]

/-- A square between relative curve charts can be checked on the two
transverse coordinates, since the maps fix all remaining coordinates. -/
theorem square_on_pair (i j u v t e : σ) (te : t≠e) (q r : SectionFrame σ k)
    (a : Base t) (b : Base i)
    (left : sectionPull i j b (q.toMap i j u v (X t))=
      r.long j*(r.short i j+r.toMap i j t e (transverseBase t a)))
    (right : sectionPull i j b (q.toMap i j u v (X e))=r.long j)
    (others : ∀ s, s≠t → s≠e → s≠u ∧ s≠v ∧ s≠i) (f : S) :
    sectionPull i j b (q.toMap i j u v f)=r.toMap i j t e (sectionPull t e a f) := by
  have cmp (s : σ) : sectionPull i j b (q.toMap i j u v (X s))=r.toMap i j t e (sectionPull t e a (X s)) := by
    have form : sectionPull t e a (X s)=sectionChart t e a s := substAlgHom_X _ _
    rw [form,sectionChart_apply]
    by_cases st : s=t
    · subst s; rw [if_pos rfl,map_mul,map_add,map_transverse,map_exceptional _ _ _ _ _ te,left]
    · rw [if_neg st]
      by_cases se : s=e
      · subst s; rw [right,map_exceptional _ _ _ _ _ te]
      · obtain ⟨su,sv,si⟩ := others s st se
        rw [map_other _ _ _ _ _ _ su sv,map_other _ _ _ _ _ _ st se]
        exact (substAlgHom_X (sectionChart_hasSubst i j b) s).trans (if_neg si)
  have vals (s : σ) : subst (sectionChart i j b) (pairVars u v (q.short i j) (q.long j) s)=
      subst (pairVars t e (r.short i j) (r.long j)) (sectionChart t e a s) := by
    have h := cmp s
    unfold toMap pairMap sectionPull at h
    rw [substAlgHom_X,substAlgHom_X] at h
    simpa only [substAlgHom_apply] using h
  unfold toMap pairMap sectionPull
  simp only [substAlgHom_apply]
  rw [subst_comp_subst_apply (pair_ok u v (q.short i j) (q.long j) (by simp [short]) (by simp [long]))
      (sectionChart_hasSubst i j b),
    subst_comp_subst_apply (sectionChart_hasSubst t e a)
      (pair_ok t e (r.short i j) (r.long j) (by simp [short]) (by simp [long])),funext vals]

end SectionFrame
end Resolution.PointTransform
