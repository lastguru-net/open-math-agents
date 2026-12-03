import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic

/-! Preparation of a purely inseparable equation over a formal power series
ring over a perfect field. In the case h = Z^p + F, a single translation
removes precisely the monomials whose exponent vector is divisible by p.
The remaining support is contained in the support of every translate. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries
universe u v
variable {k : Type u} [Field k] {σ : Type v} (p : ℕ) [Fact p.Prime] [CharP k p]

theorem coeff_pow_at_multiple (f : MvPowerSeries σ k) (d : σ →₀ ℕ) :
    coeff (p • d) (f^p) = (coeff d f)^p := by
  have hp := (Fact.out : p.Prime).ne_zero
  rw [← map_frobenius_expand p hp,coeff_map,coeff_expand_smul,frobenius_def]

theorem coeff_pow_off_multiples (f : MvPowerSeries σ k) (d : σ →₀ ℕ)
    (out : d ∉ Set.range (fun e : σ →₀ ℕ => p • e)) : coeff d (f^p) = 0 := by
  have hp := (Fact.out : p.Prime).ne_zero
  rw [← map_frobenius_expand p hp,coeff_map]
  apply (map_eq_zero (frobenius k p)).mpr
  by_contra hn
  have h : d ∈ (expand p hp f).support := hn
  obtain ⟨e,_,he⟩ := support_expand_subset p hp f h
  exact out ⟨e,he⟩

variable [PerfectField k]

/-- The coefficient of exponent d in this translation is the unique pth
root of the coefficient of exponent pd in F. -/
def rootPart (f : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun d => (frobeniusEquiv k p).symm (coeff (p • d) f)

/-- The coefficient of Z⁰ after the change Z ↦ Z − rootPart F in Z^p + F. -/
def prepared (f : MvPowerSeries σ k) := f - (rootPart p f)^p

@[simp] theorem coeff_prepared_multiple (f : MvPowerSeries σ k) (d : σ →₀ ℕ) :
    coeff (p • d) (prepared p f) = 0 := by
  rw [prepared,map_sub,coeff_pow_at_multiple]
  change coeff (p • d) f - frobenius k p ((frobeniusEquiv k p).symm _) = 0
  rw [frobenius_apply_frobeniusEquiv_symm,sub_self]

theorem coeff_prepared_off_multiples (f : MvPowerSeries σ k) (d : σ →₀ ℕ)
    (out : d ∉ Set.range (fun e : σ →₀ ℕ => p • e)) : coeff d (prepared p f) = coeff d f := by
  rw [prepared,map_sub,coeff_pow_off_multiples p _ d out,sub_zero]

/-- Changing the original coordinate by a formal translation gives the
same prepared constant term. -/
theorem prepared_translate (f t : MvPowerSeries σ k) : prepared p (f - t^p) = prepared p f := by
  ext d
  by_cases hd : d ∈ Set.range (fun e : σ →₀ ℕ => p • e)
  · obtain ⟨e,rfl⟩ := hd
    rw [coeff_prepared_multiple,coeff_prepared_multiple]
  · rw [coeff_prepared_off_multiples p _ _ hd,coeff_prepared_off_multiples p _ _ hd,map_sub,
      coeff_pow_off_multiples p t d hd,sub_zero]

/-- Nonzero coefficients left by preparation survive every formal translation.
This simultaneous assertion implies optimality for all weights and faces. -/
theorem support_prepared_subset_translate (f t : MvPowerSeries σ k) :
    (prepared p f).support ⊆ (f - t^p).support := by
  intro d hd
  change coeff d (prepared p f) ≠ 0 at hd
  change coeff d (f - t^p) ≠ 0
  by_cases inRange : d ∈ Set.range (fun e : σ →₀ ℕ => p • e)
  · obtain ⟨e,rfl⟩ := inRange
    exact (hd (coeff_prepared_multiple p f e)).elim
  · rw [map_sub,coeff_pow_off_multiples p _ _ inRange,sub_zero]
    rwa [coeff_prepared_off_multiples p f d inRange] at hd

/-- One translation realizes the maximum weighted order of F over its
entire translation class, for every weight vector at once. -/
theorem weightedOrder_translate_le_prepared (f t : MvPowerSeries σ k) (w : σ → ℕ) :
    (f - t^p).weightedOrder w ≤ (prepared p f).weightedOrder w := by
  apply le_weightedOrder
  intro d hd
  by_contra hn
  exact (support_prepared_subset_translate p f t hn)
    (coeff_eq_zero_of_lt_weightedOrder w hd)

end Resolution.Inseparable
