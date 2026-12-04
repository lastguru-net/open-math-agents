import research.Resolution.ArtinSchreierDependencies

/-! Preparation of Artin–Schreier equations with arbitrary formal linear
coefficient. Over a perfect field in finitely many variables a single
translation minimizes the characteristic polyhedron among all translations. -/

noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries
universe u v
variable {k : Type u} [Field k] {σ : Type v}

private theorem restricted_wf {α : Type*} (r : α → α → Prop) :
    WellFounded (fun a b => r a b ∧ Acc r b) := by
  constructor
  intro b
  by_cases hb : Acc r b
  · induction hb with
    | intro b _ ih => exact Acc.intro b fun a h => ih a h.1
  · exact Acc.intro _ fun _ h => (hb h.2).elim

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

private def rootStep (M F : MvPowerSeries σ k) (e : σ →₀ ℕ)
    (prev : ∀ v, Depends p M v e ∧ Acc (Depends p M) e → k) : k := by
  classical
  exact if he : Acc (Depends p M) e then
    (frobeniusEquiv k p).symm (coeff (p • e) F +
      ∑ av ∈ (Finset.antidiagonal (p • e)).attach,
        if ha : coeff av.1.1 M ≠ 0 then
          coeff av.1.1 M * prev av.1.2 ⟨⟨av.1.1,ha,Finset.mem_antidiagonal.mp av.2⟩,he⟩
        else 0)
    else 0

/-- Solve the coefficient equations by recursion wherever the dependency
relation is accessible, setting all other translation coefficients to zero. -/
def preparingTranslation (M F : MvPowerSeries σ k) : MvPowerSeries σ k :=
  (restricted_wf (Depends p M)).fix (rootStep p M F)

theorem coeff_preparingTranslation (M F : MvPowerSeries σ k) (e : σ →₀ ℕ)
    (he : Acc (Depends p M) e) :
    coeff e (preparingTranslation p M F) =
      (frobeniusEquiv k p).symm (coeff (p • e) F + coeff (p • e) (M * preparingTranslation p M F)) := by
  classical
  change (restricted_wf (Depends p M)).fix (rootStep p M F) e = _
  rw [WellFounded.fix_eq,rootStep,dif_pos he,coeff_mul]
  conv_rhs => rw [← Finset.sum_attach (Finset.antidiagonal (p • e))]
  congr 2
  apply Finset.sum_congr rfl
  intro av _
  split_ifs with ha
  · rfl
  · simp [not_ne_iff.mp ha]

/-- Every p-divisible coefficient outside the polyhedron of M is killed. -/
theorem coeff_translate_of_acc (M F : MvPowerSeries σ k) (e : σ →₀ ℕ)
    (he : Acc (Depends p M) e) : coeff (p • e) (translate p M F (preparingTranslation p M F)) = 0 := by
  rw [translate,map_add,map_sub,Inseparable.coeff_pow_at_multiple,coeff_preparingTranslation p M F e he]
  change _ - frobenius k p ((frobeniusEquiv k p).symm _) + _ = 0
  rw [frobenius_apply_frobeniusEquiv_symm]
  abel

omit [PerfectField k] in
private theorem product_witness (M t : MvPowerSeries σ k) {d : σ →₀ ℕ} (h : coeff d (M*t) ≠ 0) :
    ∃ a v : σ →₀ ℕ, coeff a M ≠ 0 ∧ coeff v t ≠ 0 ∧ a+v = d := by
  classical
  rw [coeff_mul] at h
  obtain ⟨⟨a,v⟩,hmem,hav⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a,v,left_ne_zero_of_mul hav,right_ne_zero_of_mul hav,Finset.mem_antidiagonal.mp hmem⟩

private theorem point_multiple_eq (n : ℕ) (hn : 0 < n) (e : σ →₀ ℕ) :
    exponentPoint n (n • e) = latticePoint e := by
  ext i
  simp [exponentPoint,latticePoint,hn.ne']

/-- Every surviving p-divisible exponent is already in the polyhedron
contributed by the linear coefficient. -/
def IsPolyhedronPrepared (M F : MvPowerSeries σ k) : Prop :=
  ∀ e, coeff (p • e) F ≠ 0 → latticePoint e ∈ polyhedron p M 0

theorem preparingTranslation_prepared [Finite σ] (M F : MvPowerSeries σ k) :
    IsPolyhedronPrepared p M (translate p M F (preparingTranslation p M F)) := by
  intro e he C conv upper hM _
  exact latticePoint_mem_of_not_acc p (Fact.out : p.Prime).one_lt M conv upper hM
    (fun acc => he (coeff_translate_of_acc p M F e acc))

omit [PerfectField k] in
private theorem translation_mem [Finite σ] (M F t : MvPowerSeries σ k)
    (prepared : IsPolyhedronPrepared p M F)
    {C : Set (σ → ℝ)} (conv : Convex ℝ C) (upper : IsUpperSet C)
    (hM : ∀ a, coeff a M ≠ 0 → exponentPoint (p-1) a ∈ C)
    (hF : ∀ d, coeff d (translate p M F t) ≠ 0 → exponentPoint p d ∈ C)
    (e : σ →₀ ℕ) (he : coeff e t ≠ 0) : latticePoint e ∈ C := by
  have hp := (Fact.out : p.Prime).pos
  have hpp := (Fact.out : p.Prime).one_lt
  by_cases acc : Acc (Depends p M) e
  · induction acc with
    | intro e h ih =>
      by_cases new : coeff (p • e) (translate p M F t) ≠ 0
      · simpa only [point_multiple_eq p hp] using hF _ new
      · by_cases old : coeff (p • e) F ≠ 0
        · exact prepared e old C conv upper hM (by simp)
        have cor : coeff (p • e) (M*t) ≠ 0 := by
          intro z
          apply new
          rw [translate,map_add,map_sub,not_ne_iff.mp old,z,
            Inseparable.coeff_pow_at_multiple,zero_sub,add_zero]
          exact neg_ne_zero.mpr (pow_ne_zero _ he)
        obtain ⟨a,v,ha,hv,eq⟩ := product_witness M t cor
        have dep : Depends p M v e := ⟨a,ha,eq⟩
        exact latticePoint_mem_of_depends p hpp M conv hM dep (ih v dep hv)
  · exact latticePoint_mem_of_not_acc p hpp M conv upper hM acc

private theorem point_sum_mem (p : ℕ) (hp : 1 < p) {C : Set (σ → ℝ)} (conv : Convex ℝ C)
    (a v : σ →₀ ℕ) (ha : exponentPoint (p-1) a ∈ C) (hv : latticePoint v ∈ C) :
    exponentPoint p (a+v) ∈ C := by
  have pp : (1:ℝ) < p := by exact_mod_cast hp
  have pos : (0:ℝ) < p := by linarith
  let s := 1/(p:ℝ)
  have hs : s ≤ 1 := ((div_lt_one pos).mpr pp).le
  have eq : exponentPoint p (a+v) = (1-s) • exponentPoint (p-1) a + s • latticePoint v := by
    ext i
    change _ = (1-s)*_ + s*_
    simp only [exponentPoint,latticePoint,Finsupp.add_apply,Nat.cast_add,Nat.cast_sub (show 1 ≤ p by omega),Nat.cast_one]
    dsimp [s]
    field_simp [pos.ne',sub_ne_zero.mpr pp.ne']
  rw [eq]
  exact conv ha hv (sub_nonneg.mpr hs) (div_nonneg zero_le_one pos.le) (by ring)

omit [PerfectField k] in
/-- A coordinate with no p-divisible exponent outside the polyhedron of
the linear coefficient realizes the minimum over all translations. -/
theorem polyhedron_subset_of_prepared [Finite σ] (M G u : MvPowerSeries σ k)
    (prep : IsPolyhedronPrepared p M G) :
    polyhedron p M G ⊆ polyhedron p M (translate p M G u) := by
  intro x hx C conv upper hM hF
  apply hx C conv upper hM
  intro d hd
  change coeff d G ≠ 0 at hd
  have hp := (Fact.out : p.Prime).pos
  have hpp := (Fact.out : p.Prime).one_lt
  by_cases new : coeff d (translate p M G u) ≠ 0
  · exact hF d new
  by_cases hit : d ∈ Set.range (fun e : σ →₀ ℕ => p • e)
  · obtain ⟨e,rfl⟩ := hit
    rw [point_multiple_eq p hp]
    exact prep e hd C conv upper hM (by simp)
  · have cor : coeff d (M*u) ≠ 0 := by
      intro z
      apply new
      simpa only [translate,map_add,map_sub,Inseparable.coeff_pow_off_multiples p u d hit,z,sub_zero,add_zero] using hd
    obtain ⟨a,v,ha,hv,rfl⟩ := product_witness M u cor
    exact point_sum_mem p hpp conv a v (hM _ ha) (translation_mem p M G u prep conv upper hM hF v hv)

/-- The minimum over all formal translations of Z^p − M Z + F is
attained for every M and F in finitely many variables over a perfect field. -/
theorem preparingTranslation_minimal [Finite σ] (M F s : MvPowerSeries σ k) :
    polyhedron p M (translate p M F (preparingTranslation p M F)) ⊆
      polyhedron p M (translate p M F s) := by
  have h := polyhedron_subset_of_prepared p M _ (s-preparingTranslation p M F)
    (preparingTranslation_prepared p M F)
  simpa only [← translate_add,add_sub_cancel] using h

end Resolution.ArtinSchreier
