import research.Resolution.InseparablePreparation
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! Preparation of a purely inseparable equation commutes with the formal
strict transform on an unshifted coordinate blowup chart. In this chart
u_i is replaced by u_i u_j for i in T, with j outside T. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries
variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]

def chartVariable (T : Finset σ) (j i : σ) : MvPowerSeries σ k :=
  X i * (if i ∈ T then X j else 1)

theorem chart_hasSubst (T : Finset σ) (j : σ) : HasSubst (chartVariable (k := k) T j) :=
  ⟨fun i => by by_cases h : i ∈ T <;> simp [chartVariable,h],fun _ => Set.toFinite _⟩

def chartExponent (T : Finset σ) (j : σ) (d : σ →₀ ℕ) :=
  d + Finsupp.single j (∑ i ∈ T, d i)

theorem chart_product (T : Finset σ) (j : σ) (d : σ →₀ ℕ) :
    (d.prod fun i n => (chartVariable (k := k) T j i)^n) = monomial (chartExponent T j d) 1 := by
  simp only [chartVariable,mul_pow,Finsupp.prod_mul,← monomial_one_eq]
  have second : (d.prod fun i n => (if i ∈ T then X j else (1 : MvPowerSeries σ k)) ^ n) =
      (X j)^(∑ i ∈ T, d i) := by
    rw [d.prod_fintype _ (by simp)]
    simp only [ite_pow,one_pow,Finset.prod_ite_mem,Finset.univ_inter]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [second,X_pow_eq,monomial_mul_monomial,one_mul]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem multiple_iff (p : ℕ) (d : σ →₀ ℕ) :
    (∃ e : σ →₀ ℕ, d = p • e) ↔ ∀ i, p ∣ d i := by
  constructor
  · rintro ⟨e,rfl⟩ i
    exact ⟨e i, by simp⟩
  · intro hd
    refine ⟨d.mapRange (fun n => n/p) (Nat.zero_div p),?_⟩
    ext i
    simpa using (Nat.mul_div_cancel' (hd i)).symm

omit [Fintype σ] in
theorem reflect_multiple (T : Finset σ) (j : σ) (hj : j ∉ T) (p : ℕ) (d e : σ →₀ ℕ)
    (h : chartExponent T j d = p • e) : ∃ v, d = p • v := by
  apply (multiple_iff p d).mpr
  have off (i : σ) (hi : i ≠ j) : p ∣ d i := by
    refine ⟨e i,?_⟩
    simpa [chartExponent,Finsupp.single_eq_of_ne hi] using DFunLike.congr_fun h i
  intro i
  by_cases hi : i = j
  · subst i
    have div : p ∣ ∑ i ∈ T, d i := Finset.dvd_sum fun i hi => off i (fun eq => hj (eq ▸ hi))
    have hj' : d j + ∑ i ∈ T, d i = p*e j := by simpa [chartExponent] using DFunLike.congr_fun h j
    exact (Nat.dvd_add_iff_left div).mpr ⟨e j,hj'⟩
  · exact off i hi

private theorem coeff_chart_multiple (T : Finset σ) (j : σ) (hj : j ∉ T) (p : ℕ)
    (f : MvPowerSeries σ k) (clean : ∀ d, coeff (p • d) f = 0) (e : σ →₀ ℕ) :
    coeff (p • e) (subst (chartVariable (k := k) T j) f) = 0 := by
  rw [coeff_subst (chart_hasSubst (k := k) T j)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  rw [chart_product]
  by_cases hit : chartExponent T j d = p • e
  · obtain ⟨v,hv⟩ := reflect_multiple T j hj p d e hit
    rw [hv,clean,zero_smul]
  · rw [coeff_monomial_ne (Ne.symm hit),smul_zero]

/-- A series vanishing to order n along the coordinate center is divisible
by the nth power of the exceptional coordinate after substitution. -/
theorem exists_chart_division (T : Finset σ) (j : σ) (hj : j ∉ T) (n : ℕ) (f : MvPowerSeries σ k)
    (order : f ∈ Ideal.span (X '' (insert j (T : Set σ))) ^ n) :
    ∃ g : MvPowerSeries σ k, subst (chartVariable (k := k) T j) f = (X j)^n*g := by
  let I : Ideal (MvPowerSeries σ k) := Ideal.span (X '' (insert j (T : Set σ)))
  let β := (substAlgHom (R := k) (S := k) (chart_hasSubst (k := k) T j)).toRingHom
  have le : I.map β ≤ Ideal.span {X j} := by
    rw [show I = Ideal.span _ from rfl,Ideal.map_span,Ideal.span_le]
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    change substAlgHom _ (X i) ∈ _
    rw [substAlgHom_X]
    rcases hi with rfl | hi
    · simp only [chartVariable,if_neg hj,mul_one]
      exact Ideal.mem_span_singleton_self _
    · change i ∈ T at hi
      rw [chartVariable,if_pos hi]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
  have mem : β f ∈ (I^n).map β := Ideal.mem_map_of_mem β order
  rw [Ideal.map_pow] at mem
  have div := Ideal.pow_right_mono le n mem
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at div
  obtain ⟨g,hg⟩ := div
  have hg' : subst (chartVariable (k := k) T j) f = (X j)^n*g := by
    simpa only [β,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,substAlgHom_apply] using hg
  exact ⟨g,hg'⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

omit [Fintype σ] [DecidableEq σ] in
theorem prepared_of_clean (f : MvPowerSeries σ k) (clean : ∀ d, coeff (p • d) f = 0) :
    prepared p f = f := by
  ext d
  by_cases hit : d ∈ Set.range (fun e : σ →₀ ℕ => p • e)
  · obtain ⟨e,rfl⟩ := hit
    rw [coeff_prepared_multiple,clean]
  · exact coeff_prepared_off_multiples p f d hit

/-- At the origin of the coordinate chart no new p-divisible exponent
appears. Preparing before or after substitution gives the same series. -/
theorem prepared_chart (T : Finset σ) (j : σ) (hj : j ∉ T) (f : MvPowerSeries σ k) :
    prepared p (subst (chartVariable (k := k) T j) f) = subst (chartVariable (k := k) T j) (prepared p f) := by
  have eq := prepared_translate p (subst (chartVariable (k := k) T j) f) (subst (chartVariable (k := k) T j) (rootPart p f))
  rw [← subst_pow (chart_hasSubst (k := k) T j),← subst_sub (chart_hasSubst (k := k) T j)] at eq
  exact eq.symm.trans (prepared_of_clean p _ (coeff_chart_multiple T j hj p _ (coeff_prepared_multiple p f)))

omit [Fintype σ] [Fact p.Prime] [CharP k p] [PerfectField k] in
private theorem clean_mul_exceptional (j : σ) (f : MvPowerSeries σ k) (clean : ∀ d, coeff (p • d) f = 0)
    (e : σ →₀ ℕ) : coeff (p • e) ((X j)^p*f) = 0 := by
  rw [X_pow_eq,coeff_monomial_mul]
  split_ifs with h
  · have eq : Finsupp.single j p = p • Finsupp.single j 1 := by ext i; simp [Finsupp.single_apply]
    have diff : p • e - p • Finsupp.single j 1 = p • (e - Finsupp.single j 1) := by
      ext i
      by_cases hi : i = j <;> simp [Nat.mul_sub_left_distrib,hi]
    rw [eq,diff,clean,one_mul]
  · rfl

omit [Fintype σ] in
/-- Multiplying by any p-divisible power of the exceptional parameter
commutes with preparation of the coefficient. -/
theorem prepared_exceptional_multiple (j : σ) {m : ℕ} (hm : p ∣ m) (g : MvPowerSeries σ k) :
    prepared p (X j^m*g) = X j^m*prepared p g := by
  obtain ⟨n,rfl⟩ := hm
  induction n with
  | zero => simp
  | succ n ih =>
    have eq := prepared_translate p ((X j)^p*(X j^(p*n)*g)) (X j * rootPart p (X j^(p*n)*g))
    rw [mul_pow,← mul_sub] at eq
    have comp := eq.symm.trans (prepared_of_clean p _
      (clean_mul_exceptional p j _ (coeff_prepared_multiple p (X j^(p*n)*g))))
    change prepared p (X j^p*(X j^(p*n)*g)) = X j^p*prepared p (X j^(p*n)*g) at comp
    rw [Nat.mul_succ,add_comm (p*n),pow_add,mul_assoc,comp,ih,mul_assoc]

/-- The divided chart for a p-divisible exponent can be prepared before
or after removing the exceptional power. -/
theorem prepared_divisible_transform (T : Finset σ) (j : σ) (hj : j ∉ T) {m : ℕ} (hm : p ∣ m)
    (f g : MvPowerSeries σ k) (transform : subst (chartVariable T j) f = (X j)^m*g) :
    subst (chartVariable T j) (prepared p f) = (X j)^m*prepared p g := by
  rw [← prepared_chart p T j hj,transform,prepared_exceptional_multiple p j hm]

/-- Dividing by the exceptional parameter to the pth power also commutes
with preparation. This compares the two strict transforms, including all
coefficients of the series. -/
theorem prepared_strict_transform (T : Finset σ) (j : σ) (hj : j ∉ T) (f g : MvPowerSeries σ k)
    (transform : subst (chartVariable (k := k) T j) f = (X j)^p*g) :
    subst (chartVariable (k := k) T j) (prepared p f) = (X j)^p*prepared p g :=
  prepared_divisible_transform p T j hj (dvd_refl _) f g transform

/-- For a permissible coordinate center the divided series exists. The
same division after preparation produces the prepared strict transform. -/
theorem exists_prepared_strict_transform (T : Finset σ) (j : σ) (hj : j ∉ T) (f : MvPowerSeries σ k)
    (order : f ∈ Ideal.span (X '' (insert j (T : Set σ))) ^ p) :
    ∃ g : MvPowerSeries σ k, subst (chartVariable (k := k) T j) f = (X j)^p*g ∧
      subst (chartVariable (k := k) T j) (prepared p f) = (X j)^p*prepared p g := by
  obtain ⟨g,hg⟩ := exists_chart_division T j hj p f order
  exact ⟨g,hg,prepared_strict_transform p T j hj f g hg⟩

end Resolution.Inseparable
