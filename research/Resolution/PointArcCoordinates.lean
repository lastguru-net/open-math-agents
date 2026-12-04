import research.Resolution.CurveArcPreparation

/-! Simultaneous translations of the transverse coordinates by power
series in one distinguished parameter. These rectify a sequence of
rational point blowups in one exceptional chart. -/

noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

def branchVariable (S : Finset σ) (j : σ) (v : σ → PowerSeries k) (l : σ) : MvPowerSeries σ k :=
  if l ∈ S then X l+X j*axisSeries j (v l) else X l

theorem branch_hasSubst (S : Finset σ) (j : σ) (v : σ → PowerSeries k) : HasSubst (branchVariable S j v) :=
  hasSubst_of_constantCoeff_zero fun l => by by_cases hl : l ∈ S <;> simp [branchVariable,hl]

/-- This triangular substitution is the composition of the individual
curve-branch translations, so its effect on preparation can be computed
one coordinate at a time. -/
theorem branch_insert (S : Finset σ) (j l : σ) (lj : l ≠ j) (out : l ∉ S) (v : σ → PowerSeries k)
    (f : MvPowerSeries σ k) :
    subst (branchVariable (insert l S) j v) f =
      subst (arcVariable l j (v l)) (subst (branchVariable S j v) f) := by
  have ha := arc_hasSubst l j (v l)
  have fixed : arcVariable l j (v l) j = X j := by simp [arcVariable,lj.symm]
  rw [subst_comp_subst_apply (branch_hasSubst S j v) ha]
  congr 1
  funext s
  by_cases sl : s = l
  · subst s
    simp [branchVariable,out,subst_X ha,arcVariable]
  · by_cases hs : s ∈ S
    · simp [branchVariable,hs,subst_add ha,subst_mul ha,subst_X ha,axisSeries_fixed ha j fixed,arcVariable,sl,lj.symm]
    · simp [branchVariable,hs,sl,subst_X ha,arcVariable]

theorem branch_order (S : Finset σ) (j : σ) (hj : j ∉ S) (v : σ → PowerSeries k) (f : MvPowerSeries σ k) :
    (subst (branchVariable S j v) f).order = f.order := by
  induction S using Finset.induction_on with
  | empty =>
    have zero : branchVariable ∅ j v = X := by funext l; simp [branchVariable]
    rw [zero,subst_self]
    rfl
  | insert l S out ih =>
    have ne : l ≠ j := fun eq => hj (eq ▸ Finset.mem_insert_self _ _)
    have no : j ∉ S := fun mem => hj (Finset.mem_insert_of_mem mem)
    rw [branch_insert S j l ne out,order_arc l j ne,ih no]

theorem branch_inverse (S : Finset σ) (j : σ) (hj : j ∉ S) (v : σ → PowerSeries k) (f : MvPowerSeries σ k) :
    subst (branchVariable S j (-v)) (subst (branchVariable S j v) f) = f := by
  have hb := branch_hasSubst S j (-v)
  have fixed : branchVariable S j (-v) j = X j := by simp [branchVariable,hj]
  have vars : (fun s => subst (branchVariable S j (-v)) (branchVariable S j v s)) = X := by
    funext s
    by_cases hs : s ∈ S
    · rw [branchVariable,if_pos hs,subst_add hb,subst_mul hb,subst_X hb,subst_X hb,fixed,
        axisSeries_fixed hb j fixed,branchVariable,if_pos hs,Pi.neg_apply]
      have neg : axisSeries j (-v s) = -axisSeries j (v s) := by
        unfold axisSeries
        simp only [← substAlgHom_apply (R := k) (hasSubst_of_constantCoeff_zero (a := fun _ : Unit => X (R := k) j) (by simp)),map_neg]
      rw [neg]
      ring
    · simp [branchVariable,hs,subst_X hb]
  rw [subst_comp_subst_apply (branch_hasSubst S j v) hb,vars,subst_self]
  rfl

def branchEquiv (S : Finset σ) (j : σ) (hj : j ∉ S) (v : σ → PowerSeries k) :
    MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k :=
  AlgEquiv.ofAlgHom (substAlgHom (R := k) (branch_hasSubst S j v)) (substAlgHom (R := k) (branch_hasSubst S j (-v)))
    (AlgHom.ext fun f => by simpa only [AlgHom.comp_apply,AlgHom.id_apply,substAlgHom_apply,neg_neg] using branch_inverse S j hj (-v) f)
    (AlgHom.ext fun f => by simpa only [AlgHom.comp_apply,AlgHom.id_apply,substAlgHom_apply] using branch_inverse S j hj v f)

theorem branchEquiv_apply (S : Finset σ) (j : σ) (hj : j ∉ S) (v : σ → PowerSeries k) (f : MvPowerSeries σ k) :
    branchEquiv S j hj v f = subst (branchVariable S j v) f := substAlgHom_apply (branch_hasSubst S j v) f

def tails (a : ℕ → σ → k) (n : ℕ) (l : σ) := directionTail (fun r => a r l) n

/-- At every rational direction, conjugating the point chart by the
successive branch tails gives the origin chart. -/
theorem branch_chart (j : σ) (a : ℕ → σ → k) (n : ℕ) (f : MvPowerSeries σ k) :
    subst (chartVariable (other j) j) (subst (branchVariable (other j) j (tails a n)) f) =
      subst (branchVariable (other j) j (tails a (n+1))) (subst (pointVariable j (a n)) f) := by
  have hb := chart_hasSubst (k := k) (other j) j
  have hc := branch_hasSubst (other j) j (tails a (n+1))
  have fixed : chartVariable (k := k) (other j) j j = X j := by simp [chartVariable]
  rw [subst_comp_subst_apply (branch_hasSubst _ _ _) hb,subst_comp_subst_apply (point_hasSubst j (a n)) hc]
  congr 1
  funext s
  by_cases sj : s = j
  · subst s
    simp [branchVariable,pointVariable,chartVariable,subst_X hb,subst_X hc]
  · have hs : s ∈ other j := Finset.mem_erase.mpr ⟨sj,Finset.mem_univ _⟩
    have tail : axisSeries j (tails a n s) = C (a n s)+X j*axisSeries j (tails a (n+1) s) := by
      unfold axisSeries tails
      have hx : HasSubst (fun _ : Unit => X (R := k) j) := hasSubst_of_constantCoeff_zero (by simp)
      rw [directionTail_step (fun r => a r s) n,subst_add hx,subst_mul hx,PowerSeries.C_apply,
        PowerSeries.X_apply,subst_C,subst_X hx]
    rw [branchVariable,if_pos hs,subst_add hb,subst_mul hb,subst_X hb,subst_X hb,fixed,axisSeries_fixed hb j fixed,tail,
      pointVariable,if_neg sj,subst_mul hc,subst_add hc,subst_X hc,subst_X hc,subst_C]
    simp only [chartVariable,hs,if_true,branchVariable,Finset.notMem_erase,if_false]
    ring

end Resolution.PointTransform
