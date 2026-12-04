import research.Resolution.CurveArcPreparation

/-! Improvement along a succession of equimultiple codimension-two
blowups with arbitrary rational directions in a fixed exceptional chart.
The formal branch determined by all the directions gives one change of
parameters in which every chosen chart has direction zero. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- For ordinary strict transforms, persistence along the branch means
that the original equation is its smooth equation to the mth power
times a unit. The branch and its successive slopes are explicit. -/
theorem moving_curve_unit (i j : σ) (ij : i ≠ j) (a : ℕ → k) (m : ℕ) (f : ℕ → MvPowerSeries σ k)
    (ord : (f 0).order = m) (steps : ∀ n, subst (centerVariable {i} j (fun _ => a n)) (f n) =
      X j^m*f (n+1)) :
    ∃ u : MvPowerSeries σ k, IsUnit u ∧
      f 0 = (X i-X j*axisSeries j (directionTail a 0))^m*u := by
  let e n := arcEquiv i j ij (directionTail a n)
  let F n := e n (f n)
  have fixed (n : ℕ) : e n (X j) = X j := by
    dsimp only [e]
    rw [arcEquiv_apply,subst_X (arc_hasSubst i j _),arcVariable,if_neg ij.symm]
  have div (n : ℕ) : subst (chartVariable {i} j) (F n) = X j^m*F (n+1) := by
    change subst (chartVariable {i} j) (arcEquiv i j ij _ (f n)) = _
    rw [arcEquiv_apply,arc_chart i j ij a n,steps n,← arcEquiv_apply i j ij,map_mul,map_pow]
    exact congrArg (fun x : MvPowerSeries σ k => x^m*F (n+1)) (fixed (n+1))
  have fo : (F 0).order = m := by simpa only [F,e,arcEquiv_apply,order_arc i j ij] using ord
  obtain ⟨u,unit,h⟩ := repeated_curve_unit i j ij m F fo div
  let b := arcEquiv i j ij (-directionTail a 0)
  have eq := congrArg b h
  change b (e 0 (f 0)) = b (X i^m*u) at eq
  rw [map_mul,map_pow] at eq
  have back : b (e 0 (f 0)) = f 0 := by simp only [b,e,arcEquiv_apply,arc_inverse i j ij]
  have var : b (X i) = X i-X j*axisSeries j (directionTail a 0) := by
    dsimp only [b]
    rw [arcEquiv_apply,subst_X (arc_hasSubst i j _),arcVariable,if_pos rfl]
    have neg (q : PowerSeries k) : axisSeries j (-q) = -axisSeries j q := by
      unfold axisSeries
      simp only [← substAlgHom_apply (R := k) (hasSubst_of_constantCoeff_zero (a := fun _ : Unit => X (R := k) j) (by simp)),map_neg]
    rw [neg,mul_neg,sub_eq_add_neg]
  exact ⟨b u,unit.map b,by rwa [back,var] at eq⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- The chart along the coordinate curve at the rational direction a.
We use this predicate where the ruling parameter i is outside the
boundary, so the new boundary is obtained by adding the parameter j. -/
def IsRationalCurveStep (i j : σ) (a : k) (E E' : Finset σ) (f g : MvPowerSeries σ k) : Prop :=
  E' = insert j E ∧ ∃ (m : ℕ) (t : MvPowerSeries σ k), formalResidualOrder p E f = m ∧
    stripBoundary E (prepared p f) ∈ Ideal.span (X '' insert j ({i} : Set σ))^m ∧
    subst (centerVariable {i} j (fun _ => a)) f = X j^p*(g+t^p)

/-- Simultaneous rectification preserves residual orders and makes each
prepared chart an equimultiple origin chart. -/
theorem rectify_curve_sequence (i j : σ) (ij : i ≠ j) (a : ℕ → k) (E : ℕ → Finset σ)
    (f : ℕ → MvPowerSeries σ k) (free : i ∉ E 0)
    (steps : ∀ n, IsRationalCurveStep p i j (a n) (E n) (E (n+1)) (f n) (f (n+1))) :
    let F n := arcEquiv i j ij (directionTail a n) (f n)
    (∀ n, formalResidualOrder p (E n) (F n) = formalResidualOrder p (E n) (f n)) ∧
    ∀ n, IsEquimultipleCurveStep p i j (E n) (E (n+1)) (F n) (F (n+1)) := by
  let e n := arcEquiv i j ij (directionTail a n)
  let F n := e n (f n)
  have outside (n : ℕ) : i ∉ E n := by
    induction n with
    | zero => exact free
    | succ n ih => rw [(steps n).1]; simp [ij,ih]
  have pair (n : ℕ) : formalResidualOrder p (E n) (F n) = formalResidualOrder p (E n) (f n) ∧
      IsEquimultipleCurveStep p i j (E n) (E (n+1)) (F n) (F (n+1)) := by
    obtain ⟨bd,m,t,ord,along,div⟩ := steps n
    obtain ⟨ro,cm⟩ := arc_residual_center p (E n) i j ij (outside n) (directionTail a n) (f n) m ord along
    refine ⟨ro.trans ord.symm,bd,m,e (n+1) t,ro,cm,?_⟩
    change subst (chartVariable {i} j) (arcEquiv i j ij _ (f n)) = _
    rw [arcEquiv_apply,arc_chart i j ij a n,div,← arcEquiv_apply i j ij,map_mul,map_add,map_pow,map_pow]
    have fixed : e (n+1) (X j) = X j := by
      dsimp only [e]
      rw [arcEquiv_apply,subst_X (arc_hasSubst i j _),arcVariable,if_neg ij.symm]
    exact congrArg (fun x : MvPowerSeries σ k => x^p*(F (n+1)+(e (n+1) t)^p)) fixed
  exact ⟨fun n => (pair n).1,fun n => (pair n).2⟩

/-- Arbitrary rational choices along a repeated equimultiple curve in
one affine exceptional chart either lower the residual order at a finite
stage or give a formal monomial normal form for the initial cover. -/
theorem moving_prepared_curve_improvement {n : ℕ} (i j : Fin n) (ij : i ≠ j) (a : ℕ → k)
    (m : ℕ) (E : ℕ → Finset (Fin n)) (f : ℕ → MvPowerSeries (Fin n) k)
    (free : i ∉ E 0) (ord : formalResidualOrder p (E 0) (f 0) = m)
    (steps : ∀ r, IsRationalCurveStep p i j (a r) (E r) (E (r+1)) (f r) (f (r+1))) :
    (∃ r, formalResidualOrder p (E r) (f r) < m) ∨
      ∃ (d : Fin n →₀ ℕ) (c : k) (e : MvPowerSeries (Fin n) k ≃+* MvPowerSeries (Fin n) k)
        (t : MvPowerSeries (Fin n) k), c ≠ 0 ∧ (∀ v, e (C v) = C v) ∧
        f 0 = e (monomial d c)+t^p ∧ MonomialCover.Reduction p c d := by
  let F r := arcEquiv i j ij (directionTail a r) (f r)
  have problem : (∀ r, formalResidualOrder p (E r) (F r) = formalResidualOrder p (E r) (f r)) ∧
      ∀ r, IsEquimultipleCurveStep p i j (E r) (E (r+1)) (F r) (F (r+1)) :=
    rectify_curve_sequence p i j ij a E f free steps
  obtain ⟨same,rect⟩ := problem
  rcases repeated_prepared_curve_improvement p i j ij m E F ((same 0).trans ord) rect with drop | model
  · exact Or.inl (by simpa only [same] using drop)
  · obtain ⟨d,c,e,t,cn,keep,rep,red⟩ := model
    let back := (arcEquiv i j ij (directionTail a 0)).symm
    refine Or.inr ⟨d,c,e.trans back.toRingEquiv,back t,cn,fun v => ?_,?_,red⟩
    · change back (e (C v)) = C v
      rw [keep]
      exact back.commutes v
    · have eq := congrArg back rep
      rw [map_add,map_pow] at eq
      rw [show back (F 0) = f 0 from (arcEquiv i j ij (directionTail a 0)).symm_apply_apply _] at eq
      exact eq

end Resolution.Inseparable
