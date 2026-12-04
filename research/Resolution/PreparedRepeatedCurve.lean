import research.Resolution.RepeatedCurveChart
import research.Resolution.AdaptedOrderCoordinateCenter
import research.Resolution.FormalZeroAdaptedOrder

/-! In a repeated equimultiple, unshifted curve chart, either the
prepared residual order drops or the initial purely inseparable cover
admits the finite improvement of a monomial cover. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- A blowup along the two coordinate parameters at the chart origin.
The center has the given residual multiplicity, and the target may
undergo an arbitrary translation of its cover coordinate. -/
def IsEquimultipleCurveStep (i j : σ) (E E' : Finset σ) (f g : MvPowerSeries σ k) : Prop :=
  E' = insert j E ∧ ∃ (m : ℕ) (t : MvPowerSeries σ k), formalResidualOrder p E f = m ∧
    stripBoundary E (prepared p f) ∈ Ideal.span (X '' insert j ({i} : Set σ))^m ∧
    subst (chartVariable {i} j) f = X j^p*(g+t^p)

theorem equimultiple_curve_step_transform {i j : σ} (ij : i ≠ j) {E E' : Finset σ}
    {f g : MvPowerSeries σ k} (step : IsEquimultipleCurveStep p i j E E' f g)
    {m : ℕ} (ord : formalResidualOrder p E f = m) :
    subst (chartVariable {i} j) (stripBoundary E (prepared p f)) = X j^m*stripBoundary E' (prepared p g) ∧
    formalResidualOrder p E' g ≤ m := by
  obtain ⟨rfl,r,t,ro,along,pull⟩ := step
  have rm : r = m := by exact_mod_cast ro.symm.trans ord
  subst r
  have hj : j ∉ ({i} : Finset σ) := by simpa using ij.symm
  have cm := (centerOrder_iff_ideal_power {i} j hj m _).mpr (by simpa using along)
  have clean : prepared p (g+t^p) = prepared p g := by
    simpa only [add_sub_cancel_right] using (prepared_translate p (g+t^p) t).symm
  have tr := prepared_strict_transform p {i} j hj f (g+t^p) pull
  rw [clean] at tr
  have div := (stripBoundary_coordinate_chart E {i} j hj p m _ _ ord cm tr).2
  exact ⟨div,(center_transform_order {i} j hj m _ _ ord div).1⟩

/-- An infinite sequence with no drop acquires residual order zero on
adding the smooth ruling hyperplane to the original boundary. Thus the
original prepared coefficient is already a coordinate monomial times
a unit. -/
theorem repeated_prepared_curve_dichotomy (i j : σ) (ij : i ≠ j) (m : ℕ)
    (E : ℕ → Finset σ) (f : ℕ → MvPowerSeries σ k) (ord : formalResidualOrder p (E 0) (f 0) = m)
    (step : ∀ n, IsEquimultipleCurveStep p i j (E n) (E (n+1)) (f n) (f (n+1))) :
    (∃ n, formalResidualOrder p (E n) (f n) < m) ∨
      (IsUnit (stripBoundary (insert i (E 0)) (prepared p (f 0))) ∧
        formalOmega p (insert i (E 0)) (f 0) = 0) := by
  by_cases drop : ∃ n, formalResidualOrder p (E n) (f n) < m
  · exact Or.inl drop
  right
  have flat (n : ℕ) : formalResidualOrder p (E n) (f n) = m := by
    induction n with
    | zero => exact ord
    | succ n ih =>
      exact le_antisymm (equimultiple_curve_step_transform p ij (step n) ih).2
        (le_of_not_gt fun h => drop ⟨n+1,h⟩)
  let F n := stripBoundary (E n) (prepared p (f n))
  obtain ⟨u,unit,eq⟩ := repeated_curve_unit i j ij m F ord
    (fun n => (equimultiple_curve_step_transform p ij (step n) (flat n)).1)
  let h := prepared p (f 0)
  let b := boundaryExponent (E 0) h
  let d := b+Finsupp.single i m
  have fac : monomial d 1*u = h := by
    have old := boundary_factorization (E 0) h
    change monomial b 1*F 0 = h at old
    rwa [eq,X_pow_eq,← mul_assoc,monomial_mul_monomial,one_mul] at old
  have support (l : σ) (out : l ∉ insert i (E 0)) : d l = 0 := by
    have ne : l ≠ i := fun e => out (e ▸ Finset.mem_insert_self _ _)
    have no : l ∉ E 0 := fun e => out (Finset.mem_insert_of_mem e)
    simp [d,b,boundaryExponent_apply,no,Finsupp.single_eq_of_ne ne]
  have cn : constantCoeff u ≠ 0 := isUnit_iff_ne_zero.mp (isUnit_constantCoeff u unit)
  have zero : coeff (0 : σ →₀ ℕ) u ≠ 0 := cn
  obtain ⟨_,rest⟩ := stripBoundary_monomial_factor (insert i (E 0)) d h u support fac
    (fun _ _ => ⟨0,zero,rfl⟩)
  refine ⟨rest ▸ unit,le_antisymm ?_ zero_le⟩
  apply (formalOmega_bounds p _ _).1.trans
  change (stripBoundary (insert i (E 0)) h).order ≤ 0
  rw [rest]
  simpa using order_le zero

/-- In any finite number of base variables the persistent branch
admits a formal monomial normal form, with a finite chartwise order
improvement for that model. -/
theorem repeated_prepared_curve_improvement {n : ℕ} (i j : Fin n) (ij : i ≠ j) (m : ℕ)
    (E : ℕ → Finset (Fin n)) (f : ℕ → MvPowerSeries (Fin n) k)
    (ord : formalResidualOrder p (E 0) (f 0) = m)
    (step : ∀ r, IsEquimultipleCurveStep p i j (E r) (E (r+1)) (f r) (f (r+1))) :
    (∃ r, formalResidualOrder p (E r) (f r) < m) ∨
      ∃ (d : Fin n →₀ ℕ) (c : k) (e : MvPowerSeries (Fin n) k ≃+* MvPowerSeries (Fin n) k)
        (t : MvPowerSeries (Fin n) k), c ≠ 0 ∧ (∀ a, e (C a) = C a) ∧
        f 0 = e (monomial d c)+t^p ∧ MonomialCover.Reduction p c d := by
  exact (repeated_prepared_curve_dichotomy p i j ij m E f ord step).imp_right
    fun h => zeroOmega_monomial_improvement p _ _ h.2

end Resolution.Inseparable
