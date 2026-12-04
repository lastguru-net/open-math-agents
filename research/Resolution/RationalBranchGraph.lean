import research.Resolution.RationalMixedCurveCenter

/-! The parameter on the formal curve selected by an infinite sequence
of point blowups recovers its rational slopes as consecutive coefficients. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable Resolution.PointTransform
variable {k : Type*} [Field k]
local notation "S" => PowerSeries k
local notation "Series" => MvPowerSeries (Fin 3) k

/-- The selected plane graph at the nth point. -/
def lineGraph (a : ℕ → k) (n : ℕ) : S := PowerSeries.X*directionTail a n

@[simp] theorem lineGraph_constant (a : ℕ → k) (n : ℕ) : PowerSeries.constantCoeff (lineGraph a n)=0 := by
  simp [lineGraph]

theorem lineGraph_step (a : ℕ → k) (n : ℕ) :
    lineGraph a n=PowerSeries.X*(lineGraph a (n+1)+PowerSeries.C (a n)) := by
  rw [lineGraph,directionTail_step]; simp only [lineGraph,add_comm]

private def axis (i : Fin 3) : S := if i=1 then PowerSeries.X else 0
private theorem axis_subst : HasSubst (axis (k := k)) :=
  hasSubst_of_constantCoeff_zero (fun i => by by_cases h : i=1 <;> simp [axis,h,PowerSeries.X])

private def projectAxis : Series →+* S := (substAlgHom (R := k) axis_subst).toRingHom
private theorem project_apply (v : Series) : projectAxis v=subst (axis (k := k)) v :=
  substAlgHom_apply axis_subst _
private theorem project_X (i : Fin 3) : projectAxis (X i : Series)=axis i := (project_apply _).trans (subst_X axis_subst i)
/-- The generic point of the coordinate axis contains both transverse
variables and misses the longitudinal parameter. -/
theorem exists_transverse_axis_prime :
    ∃ (J : Ideal Series) (_ : J.IsPrime), X (0:Fin 3) ∈ J ∧ X 2 ∈ J ∧ X 1 ∉ J := by
  let : IsDomain (PowerSeries k) := NoZeroDivisors.to_isDomain _
  refine ⟨RingHom.ker (projectAxis (k := k)),RingHom.ker_isPrime _,?_,?_,?_⟩
  · change projectAxis (X 0 : Series)=0
    rw [project_X]; rfl
  · change projectAxis (X 2 : Series)=0
    rw [project_X]; rfl
  · change projectAxis (X 1 : Series)≠0
    rw [project_X]
    exact PowerSeries.X_ne_zero

private theorem project_axisSeries (v : S) : projectAxis (axisSeries (1:Fin 3) v)=v := by
  rw [project_apply]; unfold axisSeries
  have hx : HasSubst (fun _ : Unit => (X (1:Fin 3) : Series)) := hasSubst_of_constantCoeff_zero (by simp)
  rw [subst_comp_subst_apply hx axis_subst]
  simp only [subst_X axis_subst,axis]
  exact congrFun (subst_self (R := k) (σ := Unit)) v

/-- Restrict to the chosen formal branch in the original coordinates. -/
def branchGraphMap (a : ℕ → k) : Series →+* S :=
  projectAxis.comp (branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _)
    (tails (fun r => lineDirection (a r)) 0)).toRingHom

theorem branchGraph_C (a : ℕ → k) (r : k) : branchGraphMap a (C r)=PowerSeries.C r := by
  let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun n => lineDirection (a n)) 0)
  change projectAxis (e (C r))=_
  rw [show e (C r)=C r from e.commutes r]
  rw [project_apply]
  rw [subst_C]; rfl

theorem branchGraph_X (a : ℕ → k) (i : Fin 3) :
    branchGraphMap a (X i)=![0,PowerSeries.X,lineGraph a 0] i := by
  let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) 0)
  change projectAxis (e (X i))=_
  fin_cases i
  · change projectAxis (e (X 0))=0
    rw [show e (X 0)=X 0 from rational_line_fixes_zero a 0,project_X]; rfl
  · change projectAxis (e (X 1))=PowerSeries.X
    rw [branchEquiv_apply,subst_X (branch_hasSubst _ _ _),branchVariable,if_neg (by decide),project_X]; rfl
  · change projectAxis (e (X 2))=lineGraph a 0
    rw [branchEquiv_apply,subst_X (branch_hasSubst _ _ _),branchVariable,if_pos (by decide),map_add,map_mul,
      project_X,project_X,project_axisSeries]
    change 0+PowerSeries.X*_=_
    rw [zero_add]
    congr 1

/-- Pulling the coordinate axis ideal back to the original coordinates
gives equations that vanish identically on the graph. -/
theorem rectified_curve_vanishes (a : ℕ → k) :
    let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) 0)
    (Ideal.span {X (0:Fin 3),X 2}).map e.symm.toRingHom ≤ RingHom.ker (branchGraphMap a) := by
  intro e
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  have back (i : Fin 3) : branchGraphMap a (e.symm (X i))=axis i := by
    change projectAxis (e (e.symm (X i)))=_
    rw [e.apply_symm_apply,project_X]
  rintro _ (rfl|rfl)
  · exact (back 0).trans rfl
  · exact (back 2).trans rfl

end Resolution.ArtinSchreier
