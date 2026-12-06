import OMAReductions.R_arxiv_2608_17771_R1

-- Step arxiv-2608.17771.R1.H1
-- Credit: @lastguru-net

namespace OMA.AffineDegreeOne

open OMA.S_arxiv_2608_17771

private def unit {m : ℕ} (j : Fin m) : Exponents m 1 :=
  fun i => if i = j then 1 else 0

@[simp] private theorem unit_val {m : ℕ} (i j : Fin m) :
    (unit j i).val = (if i = j then 1 else 0 : ℕ) := by
  by_cases h : i = j <;> simp [unit, h]

private theorem unit_injective (m : ℕ) : Function.Injective (@unit m) := by
  intro i j h
  by_contra hij
  have e := congrFun h i
  simp [unit, hij] at e

private theorem unit_ne_zero {m : ℕ} (j : Fin m) : unit j ≠ 0 := by
  intro h
  have e := congrFun h j
  simp [unit] at e

private theorem mem_zero (m k : ℕ) : (0 : Exponents m 1) ∈ exponentBox m 1 k := by
  simp [exponentBox]

private theorem mem_unit {m k : ℕ} (j : Fin m) :
    unit j ∈ exponentBox m 1 k ↔ m - k ≤ j.val := by
  classical
  have hs : (∑ i : Fin m, (unit j i).val) = 1 := by simp
  simp only [exponentBox, Finset.mem_filter, Finset.mem_univ, true_and, hs, le_refl]
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun hlt => by simpa [unit] using h j hlt)
  · intro h i hi
    have e : i ≠ j := by rintro rfl; omega
    simp [unit, e]

private theorem classify {m k : ℕ} {a : Exponents m 1}
    (h : a ∈ exponentBox m 1 k) : a = 0 ∨ ∃ j, m - k ≤ j.val ∧ a = unit j := by
  classical
  by_cases hz : a = 0
  · exact Or.inl hz
  have hj : ∃ j, a j ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨j, hj⟩ := hj
  have hj' : a j = 1 := by
    apply Fin.ext
    have hlt := (a j).isLt
    have hne : (a j).val ≠ 0 := fun h => hj (Fin.ext h)
    change (a j).val = 1
    omega
  have hsum : (∑ i : Fin m, (a i).val) ≤ 1 := (Finset.mem_filter.mp h).2.1
  have hrest (i : Fin m) (hne : i ≠ j) : a i = 0 := by
    have hp : (a i).val + (a j).val ≤ ∑ t : Fin m, (a t).val := by
      rw [← Finset.sum_pair hne (f := fun t => (a t).val)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
    apply Fin.ext
    have : (a j).val = (1 : ℕ) := by simp [hj']
    change (a i).val = 0
    omega
  have e : a = unit j := by
    funext i
    by_cases h : i = j
    · simp [unit, h, hj']
    · simp [unit, h, hrest i h]
  exact Or.inr ⟨j, (mem_unit j).mp (e ▸ h), e⟩

private theorem lex_units {m : ℕ} (i j : Fin m) :
    lexGreater (unit i) (unit j) ↔ i < j := by
  constructor
  · rintro ⟨p, hp, hlt⟩
    have e : p = i := by
      by_contra hn
      simp [unit, hn] at hlt
    subst p
    have hne : i ≠ j := by rintro rfl; exact (lt_irrefl _) hlt
    refine lt_of_not_ge (fun hji => ?_)
    have := hp j (lt_of_le_of_ne hji hne.symm)
    simp [unit, hne.symm] at this
  · intro h
    refine ⟨i, ?_, ?_⟩
    · intro p hp
      have hpi : p ≠ i := ne_of_lt hp
      have hpj : p ≠ j := ne_of_lt (hp.trans h)
      simp [unit, hpi, hpj]
    · simp [unit, ne_of_lt h]

private theorem lex_unit_zero {m : ℕ} (j : Fin m) :
    lexGreater (unit j) (0 : Exponents m 1) := by
  refine ⟨j, fun i h => ?_, ?_⟩
  · simp [unit, ne_of_lt h]
  · simp [unit]

private theorem not_lex_zero {m : ℕ} (a : Exponents m 1) :
    ¬ lexGreater (0 : Exponents m 1) a := by
  rintro ⟨i, _, hi⟩
  simp at hi

private theorem count_indices {m c t : ℕ} (ht : t ≤ m) :
    (Finset.univ.filter (fun i : Fin m => c ≤ i.val ∧ i.val < t)).card = t - c := by
  classical
  rw [← Nat.card_Ico]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
  · intro i hi j hj e
    exact Fin.ext e
  · intro n hn
    obtain ⟨hcn, hnt⟩ := Finset.mem_Ico.mp hn
    exact ⟨⟨n, hnt.trans_le ht⟩, by simp [hcn, hnt], rfl⟩

open scoped Classical

private theorem unit_rank {m k : ℕ} (j : Fin m) :
    ((exponentBox m 1 k).filter (fun a => lexGreater a (unit j))).card =
      j.val - (m - k) := by
  classical
  have he : (exponentBox m 1 k).filter (fun a => lexGreater a (unit j)) =
      (Finset.univ.filter (fun i : Fin m => m - k ≤ i.val ∧ i.val < j.val)).image unit := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hl⟩
      rcases classify ha with rfl | ⟨i, hi, rfl⟩
      · exact (not_lex_zero _ hl).elim
      · exact ⟨i, ⟨hi, (lex_units i j).mp hl⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hij⟩, rfl⟩
      exact ⟨(mem_unit i).mpr hi, (lex_units i j).mpr hij⟩
  rw [he, Finset.card_image_of_injective _ (unit_injective m)]
  exact count_indices j.isLt.le

private theorem zero_rank (m k : ℕ) :
    ((exponentBox m 1 k).filter (fun a => lexGreater a 0)).card = m - (m - k) := by
  classical
  have he : (exponentBox m 1 k).filter (fun a => lexGreater a 0) =
      (Finset.univ.filter (fun i : Fin m => m - k ≤ i.val ∧ i.val < m)).image unit := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hl⟩
      rcases classify ha with rfl | ⟨i, hi, rfl⟩
      · exact (not_lex_zero _ hl).elim
      · exact ⟨i, ⟨hi, i.isLt⟩, rfl⟩
    · rintro ⟨i, ⟨hi, _⟩, rfl⟩
      exact ⟨(mem_unit i).mpr hi, lex_unit_zero i⟩
  rw [he, Finset.card_image_of_injective _ (unit_injective m)]
  exact count_indices le_rfl

private theorem mixed_unit {m k q : ℕ} (j : Fin m) (hj : m - k ≤ j.val) :
    mixedRadixValue k q (unit j) = q ^ (m - (j.val + 1)) := by
  classical
  unfold mixedRadixValue
  rw [Finset.sum_eq_single j]
  · simp [Nat.not_lt_of_ge (show m - k ≤ j.val + 1 by omega)]
  · intro i _ h
    simp [h]
  · simp

private theorem formula (m k r q : ℕ) (hkm : k < m) (hl : m - k ≤ r)
    (hu : r ≤ m + 1) : predictedMaximum 1 m k r q = if r ≤ m then q ^ (m - r) else 0 := by
  classical
  unfold predictedMaximum
  dsimp only
  by_cases he : r = m - k
  · subst r
    simp [Nat.sub_sub_self hkm.le]
  rw [if_neg he]
  by_cases hr : r ≤ m
  · let j : Fin m := ⟨r - 1, by omega⟩
    have hj : m - k ≤ j.val := by dsimp [j]; omega
    have hs : (exponentBox m 1 k).filter
        (fun a => ((exponentBox m 1 k).filter fun b => lexGreater b a).card + 1 = r - (m - k)) =
        {unit j} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, hcount⟩
        rcases classify ha with rfl | ⟨i, hi, rfl⟩
        · rw [zero_rank] at hcount
          omega
        · rw [unit_rank] at hcount
          have e : i = j := Fin.ext (by dsimp [j]; omega)
          rw [e]
      · rintro rfl
        refine ⟨(mem_unit j).mpr hj, ?_⟩
        rw [unit_rank]
        dsimp [j]
        omega
    rw [hs, Finset.sum_singleton, mixed_unit j hj, if_pos hr]
    congr 1
    dsimp [j]
    omega
  · have hs : (exponentBox m 1 k).filter
        (fun a => ((exponentBox m 1 k).filter fun b => lexGreater b a).card + 1 = r - (m - k)) =
        {0} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, hcount⟩
        rcases classify ha with rfl | ⟨i, hi, rfl⟩
        · rfl
        · rw [unit_rank] at hcount
          have := i.isLt
          omega
      · rintro rfl
        refine ⟨mem_zero m k, ?_⟩
        rw [zero_rank]
        omega
    simp [hs, mixedRadixValue, hr]

end OMA.AffineDegreeOne

theorem OMA.solution : OMA.R_arxiv_2608_17771_R1.H1 := OMA.AffineDegreeOne.formula
