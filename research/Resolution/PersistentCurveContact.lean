import research.Resolution.EquimultipleCurveDifferentials
import research.Resolution.SectionChartOrder
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! A persistent curve transform of order below the characteristic
determines a smooth equation containing all its equimultiple primes.
The equation is transverse to the section coordinate. -/
noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable IsLocalRing
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k

/-- Clearing a denominator and differentiating drops the exponent of the
prime ideal by at most one. Squaring the same denominator clears the
Leibniz correction. -/
theorem derivation_with_denominator {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (P : Ideal A) [P.IsPrime] (n : ℕ) (g : A)
    (h : ∃ s ∉ P, s*g ∈ P^(n+1)) :
    ∃ t ∉ P, t*D g ∈ P^n := by
  obtain ⟨s,out,mem⟩ := h
  have lower (e : ℕ) {x : A} (inPow : x∈P^(e+1)) : D x ∈ P^e := by
    induction e generalizing x with
    | zero => simp
    | succ e ih =>
      rw [pow_succ] at inPow
      refine Submodule.mul_induction_on (C := fun y : A => D y ∈ P^(e+1)) inPow ?_ ?_
      · intro a ha b hb
        rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
        apply Ideal.add_mem
        · exact Ideal.mul_mem_right _ _ ha
        · rw [pow_succ' P e]; exact Ideal.mul_mem_mul hb (ih ha)
      · intro a b ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
  have sg := Ideal.pow_le_pow_right (by omega : n ≤ n+1) mem
  have diff := (P^n).sub_mem ((P^n).mul_mem_left s (lower n mem)) ((P^n).mul_mem_left (D s) sg)
  refine ⟨s*s,fun h => (P.primeCompl.mul_mem out out) h,?_⟩
  convert diff using 1
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem iteratedPartial_mem_of_local_order (P : Ideal S) [P.IsPrime] (w : List σ) (g : S)
    (high : algebraMap S (Localization.AtPrime P) g ∈ (maximalIdeal (Localization.AtPrime P))^(1+w.length)) :
    iteratedPartial w g ∈ P := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P,← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at high
  induction w generalizing g with
  | nil =>
    obtain ⟨s,hs,prod⟩ := high
    exact (Ideal.IsPrime.mem_or_mem ‹P.IsPrime› (by simpa using prod : s*g ∈ P)).resolve_left hs
  | cons i w ih =>
    exact ih _ (derivation_with_denominator (pderiv k i) P (1+w.length) _ (by simpa [Nat.add_assoc] using high))

omit [Fintype σ] [DecidableEq σ] in
private theorem pure_partial_nonzero (p : ℕ) [CharP k p] (i : σ) (r n : ℕ)
    (small : r+n<p) (g : S) (nz : coeff (Finsupp.single i (r+n)) g≠0) :
    coeff (Finsupp.single i r) (iteratedPartial (List.replicate n i) g)≠0 := by
  induction n generalizing g with
  | zero => simpa [iteratedPartial] using nz
  | succ n ih =>
    rw [List.replicate_succ,iteratedPartial]
    apply ih (by omega)
    rw [coeff_pderiv,← Finsupp.single_add,Finsupp.single_eq_same]
    exact mul_ne_zero nz (by
      rw [← Nat.cast_one,← Nat.cast_add,ne_eq,CharP.cast_eq_zero_iff k p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) small)

omit [DecidableEq σ] in
/-- Repeated differentiation in the transverse coordinate produces an
equation smooth in that coordinate, including when the initial order is one. -/
theorem transverse_partial_smooth (p : ℕ) [CharP k p] (i : σ) (m : ℕ)
    (pos : 0 < m) (small : m < p) (g : S) (same : g.order=m)
    (pure : coeff (Finsupp.single i m) g≠0) :
    let H := iteratedPartial (List.replicate (m-1) i) g
    constantCoeff H=0 ∧ coeff (Finsupp.single i 1) H≠0 := by
  let w := List.replicate (m-1) i
  have len : 1+w.length=m := by simp [w]; omega
  constructor
  · have high : g ∈ (maximalIdeal S)^m := by
      rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order]; exact same.ge
    have mem := iteratedPartial_ideal_pow (maximalIdeal S) w 1 (len ▸ high)
    simpa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero] using mem
  · apply pure_partial_nonzero p i 1 (m-1) (by omega)
    simpa [show 1+(m-1)=m by omega] using pure

/-- The same transverse equation works for every prime of the formal
base where the linear coefficient retains its order after localization. -/
theorem persistent_section_contact (p : ℕ) [CharP k p] (i j : σ) (ij : i≠j)
    (a : MvPowerSeries {l : σ // l≠i} k) (m : ℕ) (pos : 0 < m) (small : m < p)
    (f g : S) (ord : f.order=m) (div : sectionPull i j a f=X j^m*g) (same : g.order=m) :
    ∃ H : S, constantCoeff H=0 ∧ coeff (Finsupp.single i 1) H≠0 ∧
      ∀ (P : Ideal S) [P.IsPrime],
        algebraMap S (Localization.AtPrime P) g ∈ (maximalIdeal (Localization.AtPrime P))^m → H∈P := by
  let w := List.replicate (m-1) i
  have len : 1+w.length=m := by simp [w]; omega
  have pure := section_transform_transverse_coefficient i j ij a m f g ord div same
  have sm := transverse_partial_smooth p i m pos small g same pure
  exact ⟨iteratedPartial w g,sm.1,sm.2,fun P _ mem => iteratedPartial_mem_of_local_order P w g (len ▸ mem)⟩
end Resolution.PointTransform
