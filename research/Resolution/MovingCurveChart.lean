import research.Resolution.BinaryCurveChartChange

/-! Lift the two-variable coordinate calculation to formal charts with
arbitrary additional variables, which stay fixed throughout. -/
noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k
local notation "B" => MvPowerSeries Bool k

def curvePull (i j : σ) (a : k) : S →ₐ[k] S :=
  substAlgHom (R := k) (curve_hasSubst i j (fun _ => a))

theorem curvePull_X (i j s : σ) (a : k) :
    curvePull i j a (X s)=centerVariable {i} j (fun _ => a) s := substAlgHom_X _ _

private def planeVariables (i j : σ) (b : Bool) : S := if b then X j else X i

omit [DecidableEq σ] [Fintype σ] in
private theorem plane_subst (i j : σ) : HasSubst (planeVariables (k := k) i j) :=
  hasSubst_of_constantCoeff_zero (by intro b; cases b <;> simp [planeVariables])

def curvePlane (i j : σ) : B →ₐ[k] S := substAlgHom (R := k) (plane_subst i j)

omit [Fintype σ] [DecidableEq σ] in
private theorem plane_x (i j : σ) : curvePlane (k := k) i j (X false)=X i := by
  rw [curvePlane,substAlgHom_X]; rfl

omit [Fintype σ] [DecidableEq σ] in
private theorem plane_y (i j : σ) : curvePlane (k := k) i j (X true)=X j := by
  rw [curvePlane,substAlgHom_X]; rfl

private theorem composition_eq {α β γ δ : Type*} {A : α → MvPowerSeries β k}
    {B' : β → MvPowerSeries δ k} {D : α → MvPowerSeries γ k} {E : γ → MvPowerSeries δ k}
    (hA : HasSubst A) (hB : HasSubst B') (hD : HasSubst D) (hE : HasSubst E)
    (vars : ∀ s, substAlgHom (R := k) hB (A s)=substAlgHom (R := k) hE (D s)) (f : MvPowerSeries α k) :
    substAlgHom hB (substAlgHom (R := k) hA f)=substAlgHom hE (substAlgHom (R := k) hD f) := by
  simp only [substAlgHom_apply] at vars ⊢
  rw [subst_comp_subst_apply hA hB,subst_comp_subst_apply hD hE,funext vars]

theorem curvePull_plane (i j : σ) (ij : i≠j) (c : k) (f : B) :
    curvePull i j c (curvePlane i j f)=curvePlane i j (binaryChart c f) := by
  apply composition_eq
  intro b
  change curvePull i j c (planeVariables i j b)=curvePlane i j (centerVariable {false} true (fun _ => c) b)
  cases b
  · change curvePull i j c (X i)=_
    simp only [curvePull_X,centerVariable,Finset.mem_singleton_self,if_true,map_mul,map_add,plane_x,plane_y]
    rw [show curvePlane i j (C c)=C c from (curvePlane i j).commutes c]
  · change curvePull i j c (X j)=_
    simp [curvePull_X,centerVariable,ij.symm,plane_y]

private def frameVariable (i j u v : σ) (q : CurveFrame k) (s : σ) : S :=
  if s=u then curvePlane i j q.short else if s=v then curvePlane i j q.long else X s

private theorem frame_subst (i j u v : σ) (q : CurveFrame k) :
    HasSubst (frameVariable i j u v q) := by
  apply hasSubst_of_constantCoeff_zero
  intro s
  simp only [frameVariable]
  split_ifs <;> simp [CurveFrame.short,CurveFrame.long,plane_x,plane_y]

def frameMap (i j u v : σ) (q : CurveFrame k) : S →ₐ[k] S :=
  substAlgHom (R := k) (frame_subst i j u v q)

theorem frameMap_transverse (i j u v : σ) (q : CurveFrame k) :
    frameMap i j u v q (X u)=curvePlane i j q.short := by
  rw [frameMap,substAlgHom_X]; simp [frameVariable]

theorem frameMap_exceptional (i j u v : σ) (uv : u≠v) (q : CurveFrame k) :
    frameMap i j u v q (X v)=curvePlane i j q.long := by
  rw [frameMap,substAlgHom_X]; simp [frameVariable,uv.symm]

theorem frameMap_fixed (i j u v s : σ) (su : s≠u) (sv : s≠v) (q : CurveFrame k) :
    frameMap i j u v q (X s)=X s := by
  rw [frameMap,substAlgHom_X]; simp [frameVariable,su,sv]

theorem frameMap_identity (i j : σ) (ij : i≠j) (f : S) :
    frameMap i j i j (CurveFrame.identity k) f=f := by
  have vars : frameVariable i j i j (CurveFrame.identity k)=X := by
    funext s
    by_cases si : s=i
    · subst s; simp [frameVariable,CurveFrame.identity,CurveFrame.short,plane_x]
    by_cases sj : s=j
    · subst s; simp [frameVariable,ij.symm,CurveFrame.identity,CurveFrame.long,plane_y]
    · simp [frameVariable,si,sj]
  rw [frameMap,substAlgHom_apply,vars,subst_self]; rfl

private theorem frame_square (i j u v t e : σ) (te : t≠e) (q r : CurveFrame k) (a c : k)
    (left : curvePull i j c (frameVariable i j u v q t)=curvePlane i j (r.long*(r.short+C a)))
    (right : curvePull i j c (frameVariable i j u v q e)=curvePlane i j r.long)
    (outside : ∀ s, s≠t → s≠e → s≠u ∧ s≠v ∧ s≠i)
    (f : S) :
    curvePull i j c (frameMap i j u v q f)=frameMap i j t e r (curvePull t e a f) := by
  apply composition_eq
  intro s
  change curvePull i j c (frameVariable i j u v q s)=frameMap i j t e r (centerVariable {t} e (fun _ => a) s)
  by_cases st : s=t
  · subst s
    rw [left]
    simp only [centerVariable,Finset.mem_singleton_self,if_true,map_mul,map_add,frameMap_transverse,
      frameMap_exceptional i j t e te,show frameMap i j t e r (C a)=C a from (frameMap i j t e r).commutes a,
      show curvePlane i j (C a)=C a from (curvePlane i j).commutes a]
    exact mul_comm _ _
  by_cases se : s=e
  · subst s
    simpa [centerVariable,te.symm,frameMap_exceptional i j t e te] using right
  · obtain ⟨su,sv,si⟩ := outside s st se
    simp [frameVariable,su,sv,curvePull_X,centerVariable,si,st,frameMap_fixed i j t e s st se]

/-- Lift a step, possibly in the opposite chart, to the fixed chart.
The only restriction on switching is that the chosen point lies in the
overlap. The fixed-coordinate slope and the next frame are constructed. -/
theorem exists_frame_square (i j u v : σ) (ij : i≠j) (uv : u≠v)
    (axes : i=u ∨ i=v) (q : CurveFrame k) (swap : Bool) (a : k) (overlap : swap=true → a≠0) :
    ∃ (c : k) (r : CurveFrame k), let t := if swap then v else u
      let e := if swap then u else v
      ∀ f : S, curvePull i j c (frameMap i j u v q f)=frameMap i j t e r (curvePull t e a f) := by
  obtain ⟨c,r,hE,hT⟩ := q.advance swap a overlap
  refine ⟨c,r,?_⟩
  have out (s : σ) (su : s≠u) (sv : s≠v) : s≠i := by rcases axes with rfl|rfl <;> assumption
  cases swap
  · apply frame_square i j u v u v uv
    · rw [frameVariable,if_pos rfl,curvePull_plane i j ij]
      exact congrArg (curvePlane i j) hT
    · rw [frameVariable,if_neg uv.symm,if_pos rfl,curvePull_plane i j ij]
      exact congrArg (curvePlane i j) hE
    · exact fun s su sv => ⟨su,sv,out s su sv⟩
  · apply frame_square i j u v v u uv.symm
    · rw [frameVariable,if_neg uv.symm,if_pos rfl,curvePull_plane i j ij]
      exact congrArg (curvePlane i j) hT
    · rw [frameVariable,if_pos rfl,curvePull_plane i j ij]
      exact congrArg (curvePlane i j) hE
    · exact fun s sv su => ⟨su,sv,out s su sv⟩

theorem frameMap_exceptional_factor (i j u v : σ) (uv : u≠v) (q : CurveFrame k) :
    frameMap i j u v q (X v)=X j*curvePlane i j (q.exceptional:B) := by
  rw [frameMap_exceptional i j u v uv,CurveFrame.long,map_mul,plane_y]

end Resolution.PointTransform
