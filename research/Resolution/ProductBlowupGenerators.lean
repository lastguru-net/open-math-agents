import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic

/-! Generators for the simultaneous blowup that separates the factors
of a product hypersurface. Their consecutive quotients determine the
coordinates on each chart. -/

noncomputable section
namespace Resolution.ProductHypersurface
open Finset
variable {R A : Type*} [CommRing R] [CommRing A]

/-- Product of the first i factors. -/
def prefixProduct (f : ℕ → R) (i : ℕ) := ∏ t ∈ range i, f t

theorem prefix_succ (f : ℕ → R) (i : ℕ) : prefixProduct f (i+1) = prefixProduct f i * f i := prod_range_succ ..

theorem prefix_dvd (f : ℕ → R) {i j : ℕ} (h : i ≤ j) : prefixProduct f i ∣ prefixProduct f j :=
  ⟨_,(prod_range_mul_prod_Ico f h).symm⟩

/-- On xy = f₀ ⋯ fₙ, the i-th blowup generator is x^(n-i) times
the product of the first i nonempty prefix products. -/
def chartGenerator (c : R →+* A) (x : A) (f : ℕ → R) (n i : ℕ) : A :=
  x^(n-i) * ∏ m ∈ range i, c (prefixProduct f (m+1))

theorem generator_step (c : R →+* A) (x : A) (f : ℕ → R) (n i : ℕ) (hi : i < n) :
    chartGenerator c x f n (i+1) * x = chartGenerator c x f n i * c (prefixProduct f (i+1)) := by
  simp only [chartGenerator,prod_range_succ]
  rw [show n-i = (n-(i+1))+1 by omega,pow_succ]
  ring

/-- A common factor may be cancelled in the divisibility test for
neighboring chart denominators. -/
private theorem dvd_neighbor [IsDomain A] {a b s t : A} (eq : b*s = a*t) (ns : s ≠ 0) (div : s ∣ t) : a ∣ b := by
  obtain ⟨v,rfl⟩ := div
  exact ⟨v,mul_right_cancel₀ ns (by rw [eq]; ring)⟩

/-- Where all earlier prefixes divide x and all later prefixes are
divisible by x, the j-th generator generates the entire image ideal. -/
theorem generator_divides_all [IsDomain A] (c : R →+* A) (x : A) (f : ℕ → R)
    (n j : ℕ) (nx : x ≠ 0) (np : ∀ i ≤ n, c (prefixProduct f (i+1)) ≠ 0)
    (before : ∀ i < j, c (prefixProduct f (i+1)) ∣ x)
    (after : ∀ i, j ≤ i → x ∣ c (prefixProduct f (i+1))) (hj : j ≤ n) :
    ∀ i ≤ n, chartGenerator c x f n j ∣ chartGenerator c x f n i := by
  let d := chartGenerator c x f n
  have down (m : ℕ) (hm : m < j) : d (m+1) ∣ d m :=
    dvd_neighbor (generator_step c x f n m (lt_of_lt_of_le hm hj)).symm (np _ (by omega)) (before m hm)
  have up (m : ℕ) (lo : j ≤ m) (hi : m < n) : d m ∣ d (m+1) :=
    dvd_neighbor (generator_step c x f n m hi) nx (after m lo)
  intro i hi
  by_cases le : i ≤ j
  · have H (t : ℕ) (ht : t ≤ j) : d j ∣ d (j-t) := by
      induction t with
      | zero => simp
      | succ t ih =>
        have a := ih (by omega)
        have b := down (j-(t+1)) (by omega)
        rw [show j-(t+1)+1 = j-t by omega] at b
        exact a.trans b
    simpa [Nat.sub_sub_self le] using H (j-i) (by omega)
  · have H (t : ℕ) (ht : j+t ≤ n) : d j ∣ d (j+t) := by
      induction t with
      | zero => simp
      | succ t ih =>
        exact (ih (by omega)).trans (up (j+t) (by omega) (by omega))
    simpa [Nat.add_sub_of_le (show j ≤ i by omega)] using H (i-j) (by omega)

end Resolution.ProductHypersurface
