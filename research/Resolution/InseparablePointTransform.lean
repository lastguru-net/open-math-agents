import research.Resolution.RationalDirectionTransform
import research.Resolution.InseparablePreparation
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! Preparation and the residual coefficient of a purely inseparable
cover at every rational direction after blowing up the point. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
private theorem shear_zero (j : σ) (f : MvPowerSeries σ k) :
    subst (shearVariable j (0 : σ → k)) f = f := by
  have e : shearVariable j (0 : σ → k) = (X : σ → MvPowerSeries σ k) := by
    funext i
    by_cases eq : i = j <;> simp [shearVariable,eq]
  rw [e,subst_self]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- Shearing the base can change which coefficients require
preparation, but preserves the optimal order of the coefficient. -/
theorem prepared_order_shear (j : σ) (a : σ → k) (f : MvPowerSeries σ k) :
    (prepared p (subst (shearVariable j a) f)).order = (prepared p f).order := by
  have le (b : σ → k) (h : MvPowerSeries σ k) :
      (prepared p h).order ≤ (prepared p (subst (shearVariable j b) h)).order := by
    rw [← order_shear j b (prepared p h),prepared,subst_sub (shear_hasSubst j b),
      subst_pow (shear_hasSubst j b)]
    exact weightedOrder_translate_le_prepared p _ _ (fun _ => 1)
  have back := le (-a) (subst (shearVariable j a) f)
  rw [shear_inverse] at back
  exact le_antisymm back (le a f)

/-- At a rational direction the prepared transform is obtained by
shearing, preparing again, and dividing on the unshifted chart. -/
theorem prepared_point_division_iff {m : ℕ} (hm : p ∣ m) (j : σ) (a : σ → k) (f g : MvPowerSeries σ k) (n : ℕ)
    (pull : subst (pointVariable j a) f = (X j)^m*g) :
    n ≤ (prepared p g).order ↔ ∀ d : σ →₀ ℕ,
      coeff d (prepared p (subst (shearVariable j a) f)) ≠ 0 → m+n+d j ≤ 2*d.degree := by
  rw [point_pullback] at pull
  have h := prepared_divisible_transform p (other j) j (Finset.notMem_erase _ _) hm _ _ pull
  have h0 : subst (pointVariable j (0 : σ → k)) (prepared p (subst (shearVariable j a) f)) =
      (X j)^m * prepared p g := by rwa [point_pullback,shear_zero]
  simpa only [shear_zero] using order_point_transform_iff j (0 : σ → k) _ _ m n h0

/-- At a rational direction the prepared transform is obtained by
shearing, preparing again, and dividing on the unshifted chart. -/
theorem prepared_point_transform_iff (j : σ) (a : σ → k) (f g : MvPowerSeries σ k) (n : ℕ)
    (pull : subst (pointVariable j a) f = (X j)^p*g) :
    n ≤ (prepared p g).order ↔ ∀ d : σ →₀ ℕ,
      coeff d (prepared p (subst (shearVariable j a) f)) ≠ 0 → p+n+d j ≤ 2*d.degree :=
  prepared_point_division_iff p (dvd_refl _) j a f g n pull

/-- Factor out the exceptional power contributed by the old prepared
order. At every rational direction, even after a new cleaning, the
remaining coefficient has order at most the old prepared order.
Equality constrains every term of the prepared tangent form. -/
theorem prepared_point_residual (j : σ) (a : σ → k) (f g : MvPowerSeries σ k) (m : ℕ)
    (hm : (prepared p f).order = m) (hp : p ≤ m)
    (pull : subst (pointVariable j a) f = (X j)^p*g) :
    ∃ r : MvPowerSeries σ k, prepared p g = (X j)^(m-p)*r ∧ r.order ≤ m ∧
      (r.order = m → ∀ d : σ →₀ ℕ, d.degree = m → 0 < d j →
        coeff d (prepared p (subst (shearVariable j a) f)) = 0) := by
  let h := prepared p (subst (shearVariable j a) f)
  have ord : h.order = m := (prepared_order_shear p j a f).trans hm
  obtain ⟨r,eq⟩ := exists_point_transform j (0 : σ → k) h m ord.ge
  refine ⟨r,?_,order_point_transform_le j (0 : σ → k) h r m ord eq,?_⟩
  · have nz : (X j : MvPowerSeries σ k) ≠ 0 := by
      intro bad
      have zero := congrArg (coeff (Finsupp.single j 1)) bad
      simp [coeff_X] at zero
    apply mul_left_cancel₀ (pow_ne_zero p nz)
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hp]
    rw [point_pullback] at pull
    rw [point_pullback,shear_zero] at eq
    exact (prepared_strict_transform p (other j) j (Finset.notMem_erase _ _) _ _ pull).symm.trans eq
  · intro same d deg pos
    simpa only [shear_zero] using tangent_independent_of_persistence j (0 : σ → k) h r m eq same.ge d deg pos

end Resolution.Inseparable
