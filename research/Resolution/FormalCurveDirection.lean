import research.Resolution.RationalCoordinateCenter
import Mathlib.RingTheory.PowerSeries.Basic

/-! A sequence of rational directions in a fixed curve chart gives the
coefficients of a formal branch. Translation by its successive tails
simultaneously sends all the chosen points to chart origins. -/

noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem axis_hasSubst (j : σ) : HasSubst (fun _ : Unit => X (R := k) j) :=
  hasSubst_of_constantCoeff_zero (by simp)

def axisSeries (j : σ) (q : PowerSeries k) : MvPowerSeries σ k :=
  subst (fun _ : Unit => X j) q

omit [Fintype σ] [DecidableEq σ] in
theorem axisSeries_fixed {v : σ → MvPowerSeries σ k} (hv : HasSubst v) (j : σ) (eq : v j = X j)
    (q : PowerSeries k) : subst v (axisSeries j q) = axisSeries j q := by
  unfold axisSeries
  rw [subst_comp_subst_apply (axis_hasSubst j) hv]
  simp only [subst_X hv,eq]

/-- The nth formal tail has coefficients a_n, a_{n+1}, ... . -/
def directionTail (a : ℕ → k) (n : ℕ) : PowerSeries k := PowerSeries.mk fun r => a (n+r)

theorem directionTail_step (a : ℕ → k) (n : ℕ) :
    directionTail a n = PowerSeries.C (a n) + PowerSeries.X * directionTail a (n+1) := by
  apply PowerSeries.ext
  intro r
  cases r with
  | zero => simp [directionTail]
  | succ r => simp [directionTail,Nat.add_comm,Nat.add_left_comm]

def arcVariable (i j : σ) (q : PowerSeries k) (s : σ) : MvPowerSeries σ k :=
  if s = i then X i+X j*axisSeries j q else X s

theorem arc_hasSubst (i j : σ) (q : PowerSeries k) : HasSubst (arcVariable i j q) :=
  hasSubst_of_constantCoeff_zero fun s => by by_cases eq : s = i <;> simp [arcVariable,eq]

theorem arc_inverse (i j : σ) (ij : i ≠ j) (q : PowerSeries k) (f : MvPowerSeries σ k) :
    subst (arcVariable i j (-q)) (subst (arcVariable i j q) f) = f := by
  have hv := arc_hasSubst i j (-q)
  rw [subst_comp_subst_apply (arc_hasSubst i j q) hv]
  have fixed : arcVariable i j (-q) j = X j := by simp [arcVariable,ij.symm]
  have vars : (fun s => subst (arcVariable i j (-q)) (arcVariable i j q s)) = X := by
    funext s
    by_cases eq : s = i
    · subst s
      rw [arcVariable,if_pos rfl,subst_add hv,subst_mul hv,subst_X hv,subst_X hv,fixed,
        axisSeries_fixed hv j fixed,arcVariable,if_pos rfl]
      have neg : axisSeries j (-q) = -axisSeries j q :=
        by simpa only [axisSeries,← substAlgHom_apply (axis_hasSubst j)] using
          map_neg (substAlgHom (R := k) (axis_hasSubst j)) q
      rw [neg]
      ring
    · simp [arcVariable,eq,subst_X hv]
  rw [vars,subst_self]
  rfl

theorem order_arc (i j : σ) (ij : i ≠ j) (q : PowerSeries k) (f : MvPowerSeries σ k) :
    (subst (arcVariable i j q) f).order = f.order := by
  have le (h : PowerSeries k) (g : MvPowerSeries σ k) : g.order ≤ (subst (arcVariable i j h) g).order := by
    have one : 1 ≤ ⨅ s, (arcVariable i j h s).order := le_iInf fun s =>
      one_le_order_iff_constCoeff_eq_zero.mpr (by by_cases eq : s = i <;> simp [arcVariable,eq])
    exact (le_mul_of_one_le_left' one).trans (le_order_subst (arc_hasSubst i j h) g)
  have back := le (-q) (subst (arcVariable i j q) f)
  rw [arc_inverse i j ij] at back
  exact le_antisymm back (le q f)

theorem curve_hasSubst (i j : σ) (a : σ → k) : HasSubst (centerVariable {i} j a) :=
  hasSubst_of_constantCoeff_zero fun s => by by_cases si : s = i <;> simp [centerVariable,si]

/-- Translating by the tail before an origin blowup is exactly the
rational-point blowup followed by translation by the next tail. -/
theorem arc_chart (i j : σ) (ij : i ≠ j) (a : ℕ → k) (n : ℕ) (f : MvPowerSeries σ k) :
    subst (chartVariable {i} j) (subst (arcVariable i j (directionTail a n)) f) =
      subst (arcVariable i j (directionTail a (n+1))) (subst (centerVariable {i} j (fun _ => a n)) f) := by
  let q := directionTail a (n+1)
  have hb := chart_hasSubst (k := k) {i} j
  have hc := arc_hasSubst i j q
  have cf : chartVariable (k := k) {i} j j = X j := by simp [chartVariable,ij.symm]
  have af : arcVariable i j q j = X j := by simp [arcVariable,ij.symm]
  have tail : axisSeries j (directionTail a n) = C (a n)+X j*axisSeries j q := by
    unfold axisSeries
    rw [directionTail_step a n,subst_add (axis_hasSubst j),subst_mul (axis_hasSubst j),
      PowerSeries.C_apply,PowerSeries.X_apply,subst_C,subst_X (axis_hasSubst j)]
  rw [subst_comp_subst_apply (arc_hasSubst i j _) hb,subst_comp_subst_apply (curve_hasSubst i j _) hc]
  congr 1
  funext s
  by_cases si : s = i
  · subst s
    rw [arcVariable,if_pos rfl,subst_add hb,subst_mul hb,subst_X hb,subst_X hb,cf,axisSeries_fixed hb j cf,tail]
    simp only [centerVariable,Finset.mem_singleton_self,if_true,subst_mul hc,subst_add hc,subst_C,
      subst_X hc,chartVariable,arcVariable,if_neg ij.symm]
    dsimp only [q]
    ring
  · simp [arcVariable,centerVariable,si,chartVariable,subst_X hb,subst_X hc]

end Resolution.PointTransform
