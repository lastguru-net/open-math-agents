import research.Resolution.PointArcCoordinates
import research.Resolution.RepeatedCurveChart

/-! An infinite equiresidual succession of point blowups in a fixed
exceptional chart detects an equimultiple formal curve at the initial
point. Its transverse equations are given by the successive directions. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

theorem branch_prepared_invariants (E S : Finset σ) (j : σ) (hj : j ∉ S)
    (free : ∀ l ∈ S, l ∉ E) (v : σ → PowerSeries k) (f : MvPowerSeries σ k) :
    let h := prepared p f
    let H := prepared p (subst (branchVariable S j v) f)
    H.order = h.order ∧ boundaryExponent E H = boundaryExponent E h := by
  induction S using Finset.induction_on with
  | empty =>
    have eq : branchVariable ∅ j v = X := by funext l; simp [branchVariable]
    simp only [eq,subst_self,id_eq,and_self]
  | insert l S out ih =>
    have ne : l ≠ j := fun eq => hj (eq ▸ Finset.mem_insert_self _ _)
    have no : j ∉ S := fun mem => hj (Finset.mem_insert_of_mem mem)
    obtain ⟨ord,bnd⟩ := ih no (fun s hs => free s (Finset.mem_insert_of_mem hs))
    let F := subst (branchVariable S j v) f
    rw [branch_insert S j l ne out]
    change (prepared p (subst (arcVariable l j (v l)) F)).order = _ ∧ _
    rw [← arcEquiv_apply l j ne,prepared_order_arc]
    refine ⟨ord,?_⟩
    by_cases non : (prepared p F).order = ⊤
    · have z := order_eq_top_iff.mp non
      have z' := order_eq_top_iff.mp ((prepared_order_arc p l j ne (v l) F).trans non)
      change boundaryExponent E (prepared p (arcEquiv l j ne _ F)) = _
      rw [z',← z]
      exact bnd
    · rw [arc_boundary p E l j ne (free l (Finset.mem_insert_self _ _)) _ F non]
      exact bnd

theorem branch_residual_order (E S : Finset σ) (j : σ) (hj : j ∉ S) (free : ∀ l ∈ S, l ∉ E)
    (v : σ → PowerSeries k) (f : MvPowerSeries σ k) :
    formalResidualOrder p E (branchEquiv S j hj v f) = formalResidualOrder p E f := by
  rw [branchEquiv_apply]
  obtain ⟨ord,bnd⟩ := branch_prepared_invariants p E S j hj free v f
  exact le_antisymm (strip_order_mono E ord bnd.ge) (strip_order_mono E ord.symm bnd.le)

omit [Fintype σ] [DecidableEq σ] in
private theorem prepared_subst_prepared {v : σ → MvPowerSeries σ k} (hv : HasSubst v) (f : MvPowerSeries σ k) :
    prepared p (subst v (prepared p f)) = prepared p (subst v f) := by
  rw [show prepared p f = f-(rootPart p f)^p from rfl,subst_sub hv,subst_pow hv,prepared_translate]

/-- Rectification commutes with the actual exceptional division of the
prepared coefficient. A target translation may be chosen independently
at each blowup. -/
theorem branch_prepared_division {m : ℕ} (div : p ∣ m) (j : σ) (a : ℕ → σ → k) (n : ℕ) (f g t : MvPowerSeries σ k)
    (step : subst (pointVariable j (a n)) (prepared p f) = X j^m*(g+t^p)) :
    let e r := branchEquiv (other j) j (Finset.notMem_erase _ _) (tails a r)
    subst (chartVariable (other j) j) (prepared p (e n f)) = X j^m*prepared p (e (n+1) g) := by
  let S := other j
  have hj : j ∉ S := Finset.notMem_erase _ _
  let e r := branchEquiv S j hj (tails a r)
  have hv := branch_hasSubst S j (tails a n)
  have hw := branch_hasSubst S j (tails a (n+1))
  have xj : branchVariable S j (tails a (n+1)) j = X j := by simp [branchVariable,hj]
  have eq := branch_chart j a n (prepared p f)
  rw [step,subst_mul hw,subst_pow hw,subst_X hw,xj,subst_add hw,subst_pow hw] at eq
  have chart := prepared_divisible_transform p S j hj div _ _ eq
  have clean (G u : MvPowerSeries σ k) : prepared p (G+u^p) = prepared p G := by
    simpa only [add_sub_cancel_right] using (prepared_translate p (G+u^p) u).symm
  change subst (chartVariable S j) (prepared p (subst (branchVariable S j (tails a n)) (prepared p f))) = _ at chart
  rw [prepared_subst_prepared p hv] at chart
  change subst (chartVariable S j) (prepared p (e n f)) = X j^m*prepared p (e (n+1) g)
  simpa only [e,branchEquiv_apply,clean] using chart

/-- The branch identity for the ordinary cover blowup. -/
theorem branch_prepared_point_transform (j : σ) (a : ℕ → σ → k) (n : ℕ) (f g t : MvPowerSeries σ k)
    (step : subst (pointVariable j (a n)) (prepared p f) = X j^p*(g+t^p)) :
    let e r := branchEquiv (other j) j (Finset.notMem_erase _ _) (tails a r)
    subst (chartVariable (other j) j) (prepared p (e n f)) = X j^p*prepared p (e (n+1) g) :=
  branch_prepared_division p (dvd_refl _) j a n f g t step

/-- A fixed-chart run divided at a p-divisible weight cuts out a smooth
formal curve on which the initial prepared coefficient vanishes to that order. -/
theorem divided_run_curve_center {m : ℕ} (hm : p ∣ m) (j : σ) (a : ℕ → σ → k) (f t : ℕ → MvPowerSeries σ k)
    (step : ∀ n, subst (pointVariable j (a n)) (prepared p (f n)) = X j^m*(f (n+1)+(t n)^p)) :
    let e := branchEquiv (other j) j (Finset.notMem_erase _ _) (tails a 0)
    CenterOrderAtLeast (other j) m (prepared p (e (f 0))) :=
  repeated_chart_center (other j) j (Finset.notMem_erase _ _) m
    (fun r => prepared p (branchEquiv (other j) j (Finset.notMem_erase _ _) (tails a r) (f r)))
    (fun r => branch_prepared_division p hm j a r _ _ _ (step r))

/-- Infinitely many p-divisions already give a formal curve along which
the whole prepared coefficient has order at least p, with no condition
on the residual orders or the exceptional boundary. -/
theorem point_run_cover_center (j : σ) (a : ℕ → σ → k) (f t : ℕ → MvPowerSeries σ k)
    (step : ∀ n, subst (pointVariable j (a n)) (prepared p (f n)) = X j^p*(f (n+1)+(t n)^p)) :
    let e := branchEquiv (other j) j (Finset.notMem_erase _ _) (tails a 0)
    CenterOrderAtLeast (other j) p (prepared p (e (f 0))) :=
  divided_run_curve_center p (dvd_refl _) j a f t step

/-- With no old exceptional component transverse to the chart axis, a
sequence of rational point blowups either lowers the residual order
or makes the residual equation equimultiple along a smooth formal
curve. In branch coordinates its ideal is generated by all parameters
other than j. -/
theorem persistent_point_arc (j : σ) (a : ℕ → σ → k) (m : ℕ)
    (E : ℕ → Finset σ) (f t : ℕ → MvPowerSeries σ k)
    (old : E 0 ⊆ {j}) (boundary : ∀ n, E (n+1) = insert j (E n))
    (ord : formalResidualOrder p (E 0) (f 0) = m)
    (step : ∀ n, subst (pointVariable j (a n)) (prepared p (f n)) = X j^p*(f (n+1)+(t n)^p)) :
    let e := branchEquiv (other j) j (Finset.notMem_erase _ _) (tails a 0)
    (∃ n, formalResidualOrder p (E n) (f n) < m) ∨
      (formalResidualOrder p (E 0) (e (f 0)) = m ∧
        CenterOrderAtLeast (other j) m (stripBoundary (E 0) (prepared p (e (f 0))))) := by
  let S := other j
  have hj : j ∉ S := Finset.notMem_erase _ _
  let e n := branchEquiv S j hj (tails a n)
  let h n := prepared p (e n (f n))
  let F n := stripBoundary (E n) (h n)
  have subset (n : ℕ) : E n ⊆ {j} := by
    induction n with
    | zero => exact old
    | succ n ih => rw [boundary n]; exact Finset.insert_subset (Finset.mem_singleton_self _) ih
  have same (n : ℕ) : (F n).order = formalResidualOrder p (E n) (f n) :=
    branch_residual_order p (E n) S j hj (fun l hl mem => (Finset.ne_of_mem_erase hl) (Finset.mem_singleton.mp (subset n mem))) _ _
  have pull (n : ℕ) : subst (chartVariable S j) (h n) = X j^p*h (n+1) :=
    branch_prepared_point_transform p j a n _ _ _ (step n)
  by_cases drop : ∃ n, formalResidualOrder p (E n) (f n) < m
  · exact Or.inl drop
  have div (n : ℕ) (at_m : (F n).order = m) :
      subst (chartVariable S j) (F n) = X j^m*F (n+1) := by
    have along : CenterOrderAtLeast (insert j S) m (F n) := by
      intro d hd
      have univ : insert j S = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
      rw [univ,← Finsupp.degree_eq_sum]
      exact_mod_cast (at_m ▸ order_le hd : (m : ℕ∞) ≤ d.degree)
    have raw := (stripBoundary_coordinate_chart (E n) S j hj p m (h n) (h (n+1)) at_m along (pull n)).2
    simpa only [F,boundary n] using raw
  have flat (n : ℕ) : (F n).order = m := by
    induction n with
    | zero => exact (same 0).trans ord
    | succ n ih =>
      have bound := (center_transform_order S j hj m _ _ ih (div n ih)).1
      exact le_antisymm bound (le_of_not_gt fun low => drop ⟨n+1,(same (n+1)) ▸ low⟩)
  exact Or.inr ⟨flat 0,repeated_chart_center S j hj m F (fun n => div n (flat n))⟩

end Resolution.Inseparable
