import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1

-- Credit: @lastguru-net
-- The base-digit argument is adapted from @Oceanswave's merged proof of
-- Erdos125.erdos_125.variants.positive_upper_density.R1.H1.

open scoped Pointwise Classical

private lemma digits_sum_pow_subset (b : ℕ) (hb : 2 ≤ b) :
    ∀ (m : ℕ) (s : Finset ℕ), (∀ i ∈ s, i < m) →
      (Nat.digits b (∑ i ∈ s, b ^ i)).toFinset ⊆ {0, 1} := by
  intro m
  induction m with
  | zero =>
    intro s hs
    have hs0 := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => Nat.not_lt_zero i (hs i hi)
    simp [hs0]
  | succ m ih =>
    intro s hs
    let s' : Finset ℕ := (s.erase 0).image (· - 1)
    have hs' : ∀ j ∈ s', j < m := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hi_mem := Finset.mem_erase.mp hi
      have := hs i hi_mem.2
      omega
    let r : ℕ := if 0 ∈ s then 1 else 0
    let q : ℕ := ∑ j ∈ s', b ^ j
    have hdecomp : ∑ i ∈ s, b ^ i = r + b * q := by
      have hmul : ∑ i ∈ s.erase 0, b ^ i = b * q := by
        dsimp only [q, s']
        rw [Finset.mul_sum, Finset.sum_image]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ i)]
        · intro x hx y hy hxy
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_coe.mp hx)).1
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp (Finset.mem_coe.mp hy)).1
          dsimp only at hxy
          omega
      by_cases h0 : 0 ∈ s
      · have hr : r = 1 := if_pos h0
        rw [hr, ← Finset.add_sum_erase s (fun i => b ^ i) h0, pow_zero, hmul]
      · have hr : r = 0 := if_neg h0
        rw [hr, zero_add, ← Finset.erase_eq_of_notMem h0, hmul]
    rw [hdecomp]
    by_cases hzero : r=0 ∧ q=0
    · simp [hzero.1,hzero.2]
    · rw [Nat.digits_add b hb r q (by dsimp [r]; split_ifs <;> omega) (by tauto)]
      intro d hd
      rw [List.mem_toFinset, List.mem_cons] at hd
      rcases hd with rfl | hd'
      · dsimp only [r]
        split_ifs <;> simp
      · exact ih s' hs' (List.mem_toFinset.mpr hd')

theorem OMA.solution :
    OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1.H1 := by
  intro s t
  refine Set.add_mem_add ?_ ?_
  · exact digits_sum_pow_subset 3 (by decide) (s.sup id + 1) s
      (fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  · exact digits_sum_pow_subset 4 (by decide) (t.sup id + 1) t
      (fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
