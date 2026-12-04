import research.Resolution.CompleteLocalParameters
import Mathlib.RingTheory.Henselian

/-! Formal changes of parameters for the monomial case of local uniformization. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries IsLocalRing
variable {k : Type*} [Field k] {n : ℕ}
private abbrev A (n : ℕ) (k : Type*) := MvPowerSeries (Fin n) k

private theorem coeff_linear_X_mul (j i : Fin n) (g : A n k) :
    coeff (Finsupp.single j 1) (X i*g) = if i = j then constantCoeff g else 0 := by
  rw [X_def,coeff_monomial_mul]
  by_cases hi : i = j
  · subst i
    simp [coeff_zero_eq_constantCoeff_apply]
  · have ne : ¬ Finsupp.single i 1 ≤ Finsupp.single j (1 : ℕ) := by
      rw [Finsupp.single_le_iff,Finsupp.single_eq_of_ne hi]
      decide
    simp [ne,hi]

/-- A series with a nonzero linear term in the j direction may replace
that parameter while the other parameters and the coefficient field stay fixed. -/
theorem replace_parameter (j : Fin n) (f : A n k) (zero : constantCoeff f = 0)
    (linear : coeff (Finsupp.single j 1) f ≠ 0) :
    ∃ e : A n k ≃+* A n k, (∀ a, e (C a) = C a) ∧
      e (X j) = f ∧ ∀ i, i ≠ j → e (X i) = X i := by
  classical
  let v : Fin n → A n k := Function.update X j f
  let I := Ideal.span (Set.range v)
  have hit (i) : v i ∈ I := Ideal.subset_span ⟨i,rfl⟩
  have keep (i) (ne : i ≠ j) : X i ∈ I := by simpa [v,ne] using hit i
  have hmem : f ∈ I := by simpa [v] using hit j
  obtain ⟨g,hg,_⟩ := exists_eq_sum_X_mul Finset.univ f fun d hd => by
    have eq : d = 0 := Finsupp.ext fun i => hd i (Finset.mem_univ _)
    rw [eq,coeff_zero_eq_constantCoeff_apply,zero]
  have cf : coeff (Finsupp.single j 1) f = constantCoeff (g j) := by
    rw [hg,map_sum]
    simp only [coeff_linear_X_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  obtain ⟨w,hw⟩ := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (cf ▸ linear))
  have rest : (∑ i ∈ Finset.univ.erase j, X i*g i) ∈ I := I.sum_mem
    fun i hi => I.mul_mem_right _ (keep i (Finset.ne_of_mem_erase hi))
  have prod : X j*g j ∈ I := by
    rw [hg,← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)] at hmem
    exact (I.add_mem_iff_right rest).mp hmem
  have xj := I.mul_mem_right (↑w⁻¹ : A n k) prod
  rw [← hw,mul_assoc,Units.mul_inv, mul_one] at xj
  have gen : I = maximalIdeal (A n k) := by
    apply le_antisymm
    · rw [maximalIdeal_eq_span_range_X]
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi : i = j
      · simpa [v,hi] using mem_span_range_X_of_constantCoeff_eq_zero zero
      · simpa [v,hi] using (Ideal.subset_span (s := Set.range (X : Fin n → A n k)) ⟨i,rfl⟩)
    · rw [maximalIdeal_eq_span_range_X]
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi : i = j
      · exact hi ▸ xj
      · exact keep i hi
  obtain ⟨e,coef,vars⟩ := Lipman.powerSeries_parameter_equiv k v gen
  exact ⟨e,coef,by simpa [v] using vars j,fun i ne => by simpa [v,ne] using vars i⟩

/-- A formal unit has an rth root after dividing by its constant term
whenever r is invertible in the coefficient field. -/
theorem exists_unit_root (u : A n k) (unit : IsUnit u) (r : ℕ) (inv : (r : k) ≠ 0) :
    ∃ v : A n k, constantCoeff v = 1 ∧ u = C (constantCoeff u)*v^r := by
  let m := maximalIdeal (A n k)
  let : IsAdicComplete m (A n k) := by dsimp [m,A]; rw [maximalIdeal_eq_span_range_X]; infer_instance
  have cne : constantCoeff u ≠ 0 := isUnit_iff_ne_zero.mp (isUnit_constantCoeff u unit)
  let h := C (constantCoeff u)⁻¹*u
  let F := Polynomial.X^r-Polynomial.C h
  have root : F.eval 1 ∈ m := by
    change ¬ IsUnit _
    rw [isUnit_iff_constantCoeff]
    simp [F,h,cne]
  have simple : IsUnit (Ideal.Quotient.mk m (F.derivative.eval 1)) := by
    apply IsUnit.map
    rw [isUnit_iff_constantCoeff]
    simpa [F,Polynomial.derivative_X_pow] using (isUnit_iff_ne_zero.mpr inv)
  obtain ⟨v,hv,vm⟩ := HenselianRing.is_henselian F
    (Polynomial.monic_X_pow_sub_C h (fun eq => inv (by simp [eq]))) 1 root simple
  have v0 : constantCoeff v = 1 := by
    change ¬ IsUnit (v-1) at vm
    exact sub_eq_zero.mp (by simpa [isUnit_iff_constantCoeff] using vm)
  have pow : v^r = h := sub_eq_zero.mp (by simpa [Polynomial.IsRoot,F] using hv)
  refine ⟨v,v0,?_⟩
  rw [pow,show h = _ from rfl,← mul_assoc,← map_mul,mul_inv_cancel₀ cne,map_one,one_mul]

end Resolution.Inseparable
