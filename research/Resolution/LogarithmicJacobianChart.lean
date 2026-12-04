import research.Resolution.FormalChartSupport
import research.Resolution.ArtinSchreierPreparation
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! Logarithmic derivatives of a formal hypersurface coefficient on a
coordinate blowup chart, including preparation in characteristic p. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries
variable {k σ : Type*} [Field k] [DecidableEq σ]

def logDerivative (i : σ) (f : MvPowerSeries σ k) := X i * pderiv k i f

omit [DecidableEq σ] in
theorem coeff_logDerivative (i : σ) (f : MvPowerSeries σ k) (d : σ →₀ ℕ) :
    coeff d (logDerivative i f) = coeff d f * (d i : k) := by
  rw [logDerivative,X,coeff_monomial_mul]
  split_ifs with h
  · rw [one_mul,coeff_pderiv,tsub_add_cancel_of_le h]
    congr 1
    have e : (d - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = d i := by
      have := Finsupp.single_le_iff.mp h
      simp only [Finsupp.tsub_apply,Finsupp.single_eq_same]
      omega
    simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n : k)) e
  · have : d i = 0 := by
      rw [Finsupp.single_le_iff] at h
      omega
    simp [this]

variable [Fintype σ]

def chartSubstitution (T : Finset σ) (j : σ) :=
  (substAlgHom (R := k) (S := k) (chart_hasSubst (k := k) T j)).toRingHom

private theorem coeff_chart_outside (T : Finset σ) (j : σ) (d : σ →₀ ℕ)
    (out : d ∉ Set.range (chartExponent T j)) (f : MvPowerSeries σ k) :
    coeff d (chartSubstitution T j f) = 0 := by
  simp only [chartSubstitution,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,substAlgHom_apply]
  rw [coeff_subst (chart_hasSubst (k := k) T j)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro a
  rw [chart_product,coeff_monomial_ne (fun h => out ⟨a,h.symm⟩),smul_zero]

/-- Away from the exceptional coordinate the Euler derivations commute
with chart pullback. At the exceptional coordinate one adds every
other Euler derivative in the center. -/
theorem logDerivative_chart (T : Finset σ) (j : σ) (hj : j ∉ T) (i : σ) (f : MvPowerSeries σ k) :
    logDerivative i (chartSubstitution T j f) =
      chartSubstitution T j (logDerivative i f) +
        if i = j then ∑ l ∈ T, chartSubstitution T j (logDerivative l f) else 0 := by
  classical
  ext d
  rw [coeff_logDerivative,map_add]
  by_cases hd : d ∈ Set.range (chartExponent T j)
  · obtain ⟨a,rfl⟩ := hd
    have pull (g : MvPowerSeries σ k) :
        coeff (chartExponent T j a) (chartSubstitution T j g) = coeff a g :=
      by simpa only [chartSubstitution,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,substAlgHom_apply] using coeff_chartExponent T j hj a g
    by_cases eq : i = j
    · subst i
      simp only [ite_true,map_sum,pull,coeff_logDerivative]
      simp only [chartExponent,Finsupp.add_apply,
        Finsupp.single_eq_same,Nat.cast_add,Nat.cast_sum,mul_add,Finset.mul_sum]
    · simp only [if_neg eq,map_zero,add_zero,pull,coeff_logDerivative]
      simp [chartExponent,Finsupp.single_eq_of_ne eq]
  · by_cases eq : i = j <;> simp [eq,map_sum,coeff_chart_outside T j d hd]

/-- Ordinary partial derivatives acquire the exceptional factor exactly
for nonexceptional variables in the blowup center. -/
theorem pderiv_chart (T : Finset σ) (j : σ) (hj : j ∉ T) (i : σ) (hi : i ≠ j)
    (f : MvPowerSeries σ k) :
    pderiv k i (chartSubstitution T j f) = (if i ∈ T then X j else 1) *
      chartSubstitution T j (pderiv k i f) := by
  have nz : (X i : MvPowerSeries σ k) ≠ 0 := by
    intro h
    have bad := congrArg (coeff (Finsupp.single i 1)) h
    simp [coeff_X] at bad
  apply mul_left_cancel₀ nz
  have eq := logDerivative_chart T j hj i f
  rw [if_neg hi,add_zero,logDerivative,logDerivative,map_mul] at eq
  have v : chartSubstitution (k := k) T j (X i) = chartVariable T j i :=
    substAlgHom_X (chart_hasSubst (k := k) T j) i
  rwa [v,chartVariable,mul_assoc] at eq

/-- Derivations tangent to the specified coordinate boundary use an
Euler derivative on its components and an ordinary derivative elsewhere. -/
def boundaryDerivative (E : Finset σ) (i : σ) (f : MvPowerSeries σ k) :=
  if i ∈ E then logDerivative i f else pderiv k i f

def boundaryJacobian (E : Finset σ) (f : MvPowerSeries σ k) :=
  Ideal.span (Set.range fun i => boundaryDerivative E i f)

omit [Fintype σ] in
private theorem log_mem_boundary (E : Finset σ) (f : MvPowerSeries σ k) (i : σ) :
    logDerivative i f ∈ boundaryJacobian E f := by
  have mem : boundaryDerivative E i f ∈ boundaryJacobian E f := Ideal.subset_span ⟨i,rfl⟩
  by_cases hi : i ∈ E
  · simpa [boundaryDerivative,hi] using mem
  · exact (boundaryJacobian E f).mul_mem_left _ (by simpa [boundaryDerivative,hi] using mem)

omit [Fintype σ] [DecidableEq σ] in
private theorem scaled_generators (v : MvPowerSeries σ k) (D : σ → MvPowerSeries σ k) :
    Ideal.span {v} * Ideal.span (Set.range D) = Ideal.span (Set.range fun i => v*D i) := by
  rw [Ideal.span_mul_span',Set.singleton_mul,← Set.range_comp']

/-- On a blowup chart, the logarithmic Jacobian for the new boundary
lies between the pullback ideal and its exceptional multiple. Centers
formed entirely from boundary components give equality with pullback. -/
theorem boundaryJacobian_chart (T E : Finset σ) (j : σ) (hj : j ∉ T) (f : MvPowerSeries σ k) :
    let β := chartSubstitution (k := k) T j
    let J := (boundaryJacobian E f).map β
    let K := boundaryJacobian (insert j E) (β f)
    K ≤ J ∧ Ideal.span {X j} * J ≤ K ∧ (j ∈ E → T ⊆ E → K = J) := by
  classical
  let β := chartSubstitution (k := k) T j
  let J := (boundaryJacobian E f).map β
  let K := boundaryJacobian (insert j E) (β f)
  have old (i : σ) : β (boundaryDerivative E i f) ∈ J :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i,rfl⟩)
  have oldLog (i : σ) : β (logDerivative i f) ∈ J := Ideal.mem_map_of_mem _ (log_mem_boundary E f i)
  have new' (i : σ) : boundaryDerivative (insert j E) i (β f) ∈ K := Ideal.subset_span ⟨i,rfl⟩
  have newLog (i : σ) : logDerivative i (β f) ∈ K := log_mem_boundary _ _ _
  have upper : K ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change boundaryDerivative (insert j E) i (β f) ∈ J
    by_cases eq : i = j
    · subst i
      simp only [boundaryDerivative,Finset.mem_insert_self,if_true,β,logDerivative_chart T j hj]
      exact J.add_mem (oldLog j) (J.sum_mem fun l _ => oldLog l)
    by_cases hi : i ∈ E
    · simpa [boundaryDerivative,eq,hi,β,logDerivative_chart T j hj] using oldLog i
    · have ho : β (pderiv k i f) ∈ J := by simpa [boundaryDerivative,hi] using old i
      simpa [boundaryDerivative,eq,hi,β,pderiv_chart T j hj i eq] using
        J.mul_mem_left (if i ∈ T then X j else 1) ho
  have recoverLog (i : σ) : β (logDerivative i f) ∈ K := by
    have off (l : σ) (ne : l ≠ j) : β (logDerivative l f) ∈ K := by
      simpa [β,logDerivative_chart T j hj,ne] using newLog l
    by_cases eq : i = j
    · subst i
      have h := newLog j
      rw [show logDerivative j (β f) = _ from logDerivative_chart T j hj j f,if_pos rfl] at h
      exact (K.add_mem_iff_left (K.sum_mem fun l hl => off l (fun e => hj (e ▸ hl)))).mp h
    · exact off i eq
  have bi (i : σ) (ne : i ≠ j) (hi : i ∉ E) :
      (if i ∈ T then X j else 1) * β (pderiv k i f) ∈ K := by
    simpa [boundaryDerivative,ne,hi,β,pderiv_chart T j hj i ne] using new' i
  refine ⟨upper,?_,?_⟩
  · have gj : J = Ideal.span (Set.range fun i => β (boundaryDerivative E i f)) := by
      change (Ideal.span _).map β = _
      rw [Ideal.map_span,← Set.range_comp']
    change Ideal.span {X j} * J ≤ K
    rw [gj,scaled_generators,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change X j * β (boundaryDerivative E i f) ∈ K
    by_cases hi : i ∈ E
    · simpa [boundaryDerivative,hi] using K.mul_mem_left (X j) (recoverLog i)
    rw [boundaryDerivative,if_neg hi]
    by_cases eq : i = j
    · subst i
      have v : β (X j) = X j := by
        change substAlgHom _ (X j) = _
        rw [substAlgHom_X,chartVariable,if_neg hj,mul_one]
      simpa only [logDerivative,map_mul,v] using recoverLog j
    by_cases ti : i ∈ T
    · simpa [ti] using bi i eq hi
    · exact K.mul_mem_left _ (by simpa [ti] using bi i eq hi)
  · intro hjE hTE
    apply le_antisymm upper
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change β (boundaryDerivative E i f) ∈ K
    by_cases hi : i ∈ E
    · simpa [hi,boundaryDerivative] using recoverLog i
    · have ne : i ≠ j := fun e => hi (e ▸ hjE)
      simpa [boundaryDerivative,hi,show i ∉ T from fun it => hi (hTE it)] using bi i ne hi

variable (p : ℕ) [Fact p.Prime] [CharP k p]

omit [Fintype σ] [Fact p.Prime] in
theorem boundaryDerivative_division (E : Finset σ) (i : σ) (x f t : MvPowerSeries σ k) :
    boundaryDerivative E i (x^p*f + t^p) = x^p * boundaryDerivative E i f := by
  have : CharP (MvPowerSeries σ k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have d : ∀ u : MvPowerSeries σ k, pderiv k i (u^p) = 0 := fun u => by
    rw [pderiv_pow,CharP.cast_eq_zero,zero_mul,zero_mul]
  have prod : pderiv k i (x^p*f + t^p) = x^p*pderiv k i f := by
    rw [map_add,(pderiv k i).leibniz,d,d,smul_zero,add_zero,add_zero,smul_eq_mul]
  by_cases hi : i ∈ E <;> simp [boundaryDerivative,hi,logDerivative,prod,mul_left_comm]

omit [Fintype σ] [Fact p.Prime] in
theorem boundaryJacobian_division (E : Finset σ) (x f t : MvPowerSeries σ k) :
    boundaryJacobian E (x^p*f + t^p) = Ideal.span {x^p} * boundaryJacobian E f := by
  simp only [boundaryJacobian,boundaryDerivative_division,scaled_generators]

omit [Fact p.Prime] in
/-- The same bounds hold for the divided coefficient after an arbitrary
translation of the inseparable coordinate. -/
theorem boundaryJacobian_strict_transform (T E : Finset σ) (j : σ) (hj : j ∉ T)
    (f g t : MvPowerSeries σ k)
    (pull : chartSubstitution T j f = (X j)^p*g + t^p) :
    let J := (boundaryJacobian E f).map (chartSubstitution T j)
    let K := Ideal.span {(X j)^p} * boundaryJacobian (insert j E) g
    K ≤ J ∧ Ideal.span {X j} * J ≤ K ∧ (j ∈ E → T ⊆ E → K = J) := by
  have h := boundaryJacobian_chart T E j hj f
  dsimp only at h ⊢
  rwa [pull,boundaryJacobian_division] at h

omit [DecidableEq σ] [Fintype σ] in
/-- For every nonnegative weight, the optimal order after inseparable
preparation is the minimum of the orders of the logarithmic derivatives. -/
theorem weightedOrder_prepared_eq_iInf_logDerivative [PerfectField k]
    (w : σ → ℕ) (f : MvPowerSeries σ k) :
    (prepared p f).weightedOrder w = ⨅ i, (logDerivative i f).weightedOrder w := by
  classical
  apply le_antisymm
  · apply le_iInf
    intro i
    apply le_weightedOrder w
    intro d hd
    rw [coeff_logDerivative]
    by_cases div : p ∣ d i
    · rw [(CharP.cast_eq_zero_iff k p (d i)).mpr div,mul_zero]
    · have out : d ∉ Set.range (fun e : σ →₀ ℕ => p • e) := by
        rintro ⟨e,rfl⟩
        exact div ((multiple_iff p _).mp ⟨e,rfl⟩ i)
      rw [← coeff_prepared_off_multiples p f d out,coeff_eq_zero_of_lt_weightedOrder w hd,zero_mul]
  · apply le_weightedOrder w
    intro d hd
    by_cases div : ∀ i, p ∣ d i
    · obtain ⟨e,rfl⟩ := (multiple_iff p d).mpr div
      exact coeff_prepared_multiple p f e
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp div
      have zero := coeff_eq_zero_of_lt_weightedOrder w (lt_of_lt_of_le hd
        (iInf_le (fun i => (logDerivative i f).weightedOrder w) i))
      rw [coeff_logDerivative] at zero
      have cf := (mul_eq_zero.mp zero).resolve_right (fun q => hi ((CharP.cast_eq_zero_iff k p _).mp q))
      apply (coeff_prepared_off_multiples p f d ?_).trans cf
      rintro ⟨e,rfl⟩
      exact hi ((multiple_iff p _).mp ⟨e,rfl⟩ i)

omit [Fintype σ] [Fact p.Prime] in
theorem boundaryDerivative_translate (E : Finset σ) (i : σ) (M F t : MvPowerSeries σ k) :
    boundaryDerivative E i (ArtinSchreier.translate p M F t) =
      boundaryDerivative E i F + M*boundaryDerivative E i t + t*boundaryDerivative E i M := by
  have : CharP (MvPowerSeries σ k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have shift : pderiv k i (ArtinSchreier.translate p M F t) =
      pderiv k i F + M*pderiv k i t + t*pderiv k i M := by
    rw [ArtinSchreier.translate,map_add,map_sub,pderiv_pow,CharP.cast_eq_zero,zero_mul,zero_mul,
      sub_zero,(pderiv k i).leibniz,smul_eq_mul,smul_eq_mul,add_assoc]
  by_cases hi : i ∈ E
  · simp only [boundaryDerivative,if_pos hi,logDerivative,shift]
    ring
  · simpa only [boundaryDerivative,if_neg hi] using shift

omit [Fintype σ] [Fact p.Prime] in
/-- Modulo the linear coefficient and its boundary derivatives, the
differential ideal of the constant term is invariant under every
Artin–Schreier translation. -/
theorem boundaryJacobian_translate (E : Finset σ) (M F t : MvPowerSeries σ k) :
    let L := Ideal.span {M} ⊔ boundaryJacobian E M
    L ⊔ boundaryJacobian E (ArtinSchreier.translate p M F t) = L ⊔ boundaryJacobian E F := by
  let L := Ideal.span {M} ⊔ boundaryJacobian E M
  have correction (i : σ) : M*boundaryDerivative E i t + t*boundaryDerivative E i M ∈ L := by
    apply L.add_mem
    · apply (show Ideal.span {M} ≤ L from le_sup_left)
      exact (Ideal.span {M}).mul_mem_right _ (Ideal.mem_span_singleton_self M)
    · apply (show boundaryJacobian E M ≤ L from le_sup_right)
      exact (boundaryJacobian E M).mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)
  have adj (I : Ideal (MvPowerSeries σ k)) (inc : L ≤ I) :
      boundaryJacobian E (ArtinSchreier.translate p M F t) ≤ I ↔ boundaryJacobian E F ≤ I := by
    simp only [boundaryJacobian,Ideal.span_le,Set.range_subset_iff]
    apply forall_congr'
    intro i
    rw [boundaryDerivative_translate,add_assoc]
    exact I.add_mem_iff_left (inc (correction i))
  exact le_antisymm (sup_le le_sup_left ((adj _ le_sup_left).mpr le_sup_right))
    (sup_le le_sup_left ((adj _ le_sup_left).mp le_sup_right))

end Resolution.Inseparable
