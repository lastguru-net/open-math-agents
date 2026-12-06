import OMAReductions.R_oeis_a394258_R1

/-!
The finite direction of A394258. Credit: @lastguru-net.
The four candidate gaps are the ones listed by Ken Clements in A394258.
The gap witnesses also appear in the related A396456 reduction.
For each gap the proof certifies all of its fibers, including the absence of
additional prime-complete terms. The infinite exclusion is not used.
-/

namespace FinitePrimeCompleteGaps

open OMA.S_oeis_a394258

private theorem below_bounded (m : ℕ) : BddAbove {p : ℕ | p.Prime ∧ p < m} :=
  ⟨m, fun _ hp => hp.2.le⟩

private theorem fiber_in_gap {m q r : ℕ} (hm : m ∈ fiber q) (hr : r.Prime) (hqr : q < r) :
    q < m ∧ m ≤ r := by
  obtain ⟨hm, _, he⟩ := hm
  have hnonempty : ({p : ℕ | p.Prime ∧ p < m} : Set ℕ).Nonempty :=
    ⟨2, Nat.prime_two, hm⟩
  have hmem := Nat.sSup_mem hnonempty (below_bounded m)
  change prevPrime m ∈ {p : ℕ | p.Prime ∧ p < m} at hmem
  rw [he] at hmem
  refine ⟨hmem.2, le_of_not_gt fun h => ?_⟩
  have hrle : r ≤ prevPrime m := le_csSup (below_bounded m) ⟨hr, h⟩
  omega

private theorem fiber_of_gap {m q r : ℕ} (hm : 2 < m) (hc : PrimeComplete m)
    (hq : q.Prime) (hqm : q < m) (hmr : m ≤ r)
    (hgap : ∀ t : ℕ, q < t → t < r → ¬ t.Prime) : m ∈ fiber q := by
  refine ⟨hm, hc, le_antisymm ?_ (le_csSup (below_bounded m) ⟨hq, hqm⟩)⟩
  have hnonempty : ({p : ℕ | p.Prime ∧ p < m} : Set ℕ).Nonempty := ⟨q, hq, hqm⟩
  exact csSup_le hnonempty (fun t ht => le_of_not_gt fun h =>
    hgap t h (ht.2.trans_le hmr) ht.1)

private theorem not_complete {m p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hle : q ≤ p) (hpd : p ∣ m) (hqnd : ¬ q ∣ m) : ¬ PrimeComplete m :=
  fun hm => hqnd (hm.2 p q hp hq hle hpd)

private theorem complete_of_bound {m b : ℕ} (hm : 1 < m)
    (hbound : ∀ p ∈ m.primeFactors, p ≤ b)
    (hsmall : ∀ q : ℕ, q.Prime → q ≤ b → q ∣ m) : PrimeComplete m := by
  refine ⟨hm, fun p q hp hq hle hpd => ?_⟩
  exact hsmall q hq (hle.trans (hbound p (hp.mem_primeFactors hpd (by omega))))

private theorem complete32 : PrimeComplete 32 := by
  refine complete_of_bound (b := 2) (by norm_num) ?_ ?_
  · intro p hp
    have he : (32 : ℕ).primeFactors = {2} := by
      rw [← show (2 ^ 5 : ℕ) = 32 by norm_num]
      simp (disch := norm_num) only [Nat.primeFactors_pow, Nat.prime_two.primeFactors]
    simp only [he, Finset.mem_singleton] at hp
    omega
  · intro p hp hb
    have he : p = 2 := by have := hp.two_le; omega
    subst p; decide

private theorem complete36 : PrimeComplete 36 := by
  refine complete_of_bound (b := 3) (by norm_num) ?_ ?_
  · intro p hp
    have he : (36 : ℕ).primeFactors = {2,3} := by
      rw [← show (2 ^ 2 * 3 ^ 2 : ℕ) = 36 by norm_num]
      simp (disch := norm_num) only [Nat.primeFactors_mul, Nat.primeFactors_pow, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      decide
    simp only [he, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · intro p hp hb
    have := hp.two_le
    interval_cases p <;> decide

private theorem complete90 : PrimeComplete 90 := by
  refine complete_of_bound (b := 5) (by norm_num) ?_ ?_
  · intro p hp
    have he : (90 : ℕ).primeFactors = {2,3,5} := by
      rw [← show (2 * 3 ^ 2 * 5 : ℕ) = 90 by norm_num]
      simp (disch := norm_num) only [Nat.primeFactors_mul, Nat.primeFactors_pow, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
      decide
    simp only [he, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · intro p hp hb
    have := hp.two_le
    interval_cases p <;> first | decide | exact ((by decide : ¬ (4 : ℕ).Prime) hp).elim

private theorem complete96 : PrimeComplete 96 := by
  refine complete_of_bound (b := 3) (by norm_num) ?_ ?_
  · intro p hp
    have he : (96 : ℕ).primeFactors = {2,3} := by
      rw [← show (2 ^ 5 * 3 : ℕ) = 96 by norm_num]
      simp (disch := norm_num) only [Nat.primeFactors_mul, Nat.primeFactors_pow, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      decide
    simp only [he, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · intro p hp hb
    have := hp.two_le
    interval_cases p <;> decide

private theorem complete480 : PrimeComplete 480 := by
  refine complete_of_bound (b := 5) (by norm_num) ?_ ?_
  · intro p hp
    have he : (480 : ℕ).primeFactors = {2,3,5} := by
      rw [← show (2 ^ 5 * 3 * 5 : ℕ) = 480 by norm_num]
      simp (disch := norm_num) only [Nat.primeFactors_mul, Nat.primeFactors_pow, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
      decide
    simp only [he, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · intro p hp hb
    have := hp.two_le
    interval_cases p <;> decide

private theorem complete486 : PrimeComplete 486 := by
  refine complete_of_bound (b := 3) (by norm_num) ?_ ?_
  · intro p hp
    have he : (486 : ℕ).primeFactors = {2,3} := by
      rw [← show (2 * 3 ^ 5 : ℕ) = 486 by norm_num]
      simp (disch := norm_num) only [Nat.primeFactors_mul, Nat.primeFactors_pow, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      decide
    simp only [he, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · intro p hp hb
    have := hp.two_le
    interval_cases p <;> decide

private theorem complete4608 : PrimeComplete 4608 := by
  refine complete_of_bound (b := 3) (by norm_num) ?_ ?_
  · intro p hp
    have he : (4608 : ℕ).primeFactors = {2,3} := by
      rw [← show (2 ^ 9 * 3 ^ 2 : ℕ) = 4608 by norm_num]
      simp (disch := norm_num) only [Nat.primeFactors_mul, Nat.primeFactors_pow, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      decide
    simp only [he, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · intro p hp hb
    have := hp.two_le
    interval_cases p <;> decide

private theorem complete4620 : PrimeComplete 4620 := by
  refine complete_of_bound (b := 11) (by norm_num) ?_ ?_
  · intro p hp
    have he : (4620 : ℕ).primeFactors = {2,3,5,7,11} := by
      rw [← show (2 ^ 2 * 3 * 5 * 7 * 11 : ℕ) = 4620 by norm_num]
      simp (disch := norm_num) only [Nat.primeFactors_mul, Nat.primeFactors_pow, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors, (show (7 : ℕ).Prime by norm_num).primeFactors, (show (11 : ℕ).Prime by norm_num).primeFactors]
      decide
    simp only [he, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · intro p hp hb
    have := hp.two_le
    interval_cases p <;> first | decide | norm_num at hp

private theorem double {q r x y : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (hgap : ∀ t : ℕ, q < t → t < r → ¬ t.Prime) (hxy : x ≠ y)
    (hx : 2 < x ∧ q < x ∧ x ≤ r ∧ PrimeComplete x)
    (hy : 2 < y ∧ q < y ∧ y ≤ r ∧ PrimeComplete y)
    (hother : ∀ m : ℕ, q < m → m ≤ r → PrimeComplete m → m = x ∨ m = y) :
    (fiber q).ncard = 2 := by
  have he : fiber q = {x, y} := by
    ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hm
      have hh := fiber_in_gap hm hr hqr
      exact hother m hh.1 hh.2 hm.2.1
    · rintro (rfl | rfl)
      · exact fiber_of_gap hx.1 hx.2.2.2 hq hx.2.1 hx.2.2.1 hgap
      · exact fiber_of_gap hy.1 hy.2.2.2 hq hy.2.1 hy.2.2.1 hgap
  rw [he, Set.ncard_pair hxy]

private theorem double31 : (fiber 31).ncard = 2 := by
  refine double (q := 31) (r := 37) (x := 32) (y := 36) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) ⟨by decide, by decide, by decide, complete32⟩
    ⟨by decide, by decide, by decide, complete36⟩ ?_
  · intro t hq hr
    interval_cases t <;> norm_num
  · intro m hq hr hm
    interval_cases m
    · decide
    · exact (not_complete (p := 11) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 17) (q := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 7) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · decide
    · exact (not_complete (p := 37) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim

private theorem double89 : (fiber 89).ncard = 2 := by
  refine double (q := 89) (r := 97) (x := 90) (y := 96) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) ⟨by decide, by decide, by decide, complete90⟩
    ⟨by decide, by decide, by decide, complete96⟩ ?_
  · intro t hq hr
    interval_cases t <;> norm_num
  · intro m hq hr hm
    interval_cases m
    · decide
    · exact (not_complete (p := 13) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 23) (q := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 31) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 47) (q := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 19) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · decide
    · exact (not_complete (p := 97) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim

set_option maxRecDepth 10000 in
private theorem double479 : (fiber 479).ncard = 2 := by
  refine double (q := 479) (r := 487) (x := 480) (y := 486) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) ⟨by decide, by decide, by decide, complete480⟩
    ⟨by decide, by decide, by decide, complete486⟩ ?_
  · intro t hq hr
    interval_cases t <;> norm_num
  · intro m hq hr hm
    interval_cases m
    · decide
    · exact (not_complete (p := 37) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 241) (q := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 23) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 11) (q := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 97) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · decide
    · exact (not_complete (p := 487) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim

set_option maxRecDepth 10000 in
private theorem double4603 : (fiber 4603).ncard = 2 := by
  refine double (q := 4603) (r := 4621) (x := 4608) (y := 4620) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) ⟨by decide, by decide, by decide, complete4608⟩
    ⟨by decide, by decide, by decide, complete4620⟩ ?_
  · intro t hq hr
    interval_cases t <;> norm_num
  · intro m hq hr hm
    interval_cases m
    · exact (not_complete (p := 1151) (q := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 307) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 47) (q := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 271) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · decide
    · exact (not_complete (p := 419) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 461) (q := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 53) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 1153) (q := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 659) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 769) (q := 5) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 71) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 577) (q := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 19) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 2309) (q := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · exact (not_complete (p := 149) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim
    · decide
    · exact (not_complete (p := 4621) (q := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm).elim

end FinitePrimeCompleteGaps

open FinitePrimeCompleteGaps in
theorem OMA.solution : OMA.R_oeis_a394258_R1.H2 := by
  rintro q (rfl | rfl | rfl | rfl)
  · exact double31
  · exact double89
  · exact double479
  · exact double4603
