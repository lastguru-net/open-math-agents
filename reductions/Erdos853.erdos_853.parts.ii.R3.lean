import FormalConjectures.ErdosProblems.«853»
import Mathlib

/-!
# Erdős 853(ii) via almost-prime endpoints

Credit: @lastguru-net. First cover every prescribed even length at the required
height with composite interiors and a bounded number of endpoint prime factors.
The remaining step lowers that number at the same height and gap length.
-/

namespace OMA.R_Erdos853_erdos_853_parts_ii_R3
open Filter Nat

private theorem prime_of_single_factor {a : ℕ} (ha : 2 ≤ a)
    (hlen : a.primeFactorsList.length = 1) : a.Prime := by
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen
  have prod := Nat.prod_primeFactorsList (show a ≠ 0 by omega)
  rw [hp] at prod
  have hpa : p = a := by simpa using prod
  exact hpa ▸ Nat.prime_of_mem_primeFactorsList (show p ∈ a.primeFactorsList by simp [hp])

private theorem indexed_gap {N a d : ℕ} (hd : 0 < d) (bound : a + d ≤ N)
    (left : a.Prime) (right : (a + d).Prime)
    (inside : ∀ j : ℕ, 0 < j → j < d → ¬ (a + j).Prime) :
    ∃ i ≤ N, primeGap i = d := by
  obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := Nat.Prime) left
  obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := Nat.Prime) right
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hik : i < k := mono.lt_iff_lt.mp (by rw [hi, hk]; omega)
  have succ : k = i + 1 := by
    by_contra h
    let q := Nat.nth Nat.Prime (i + 1)
    have lo : a < q := hi ▸ mono (Nat.lt_succ_self i)
    have hiq : q < a + d := hk ▸ mono (show i + 1 < k by omega)
    have hp : q.Prime := Nat.prime_nth_prime _
    have eq : a + (q - a) = q := by omega
    exact inside (q - a) (by omega) (by omega) (eq.symm ▸ hp)
  have ib := Nat.add_two_le_nth_prime i
  rw [hi] at ib
  refine ⟨i, by omega, ?_⟩
  unfold primeGap
  rw [← succ, hk, hi, Nat.add_sub_cancel_left]

-- The finite-prefix nonemptiness argument follows @Pixelstorm44's R1.
private theorem missing (n : ℕ) :
    0 < Erdos853.r n ∧ Erdos853.r n % 2 = 0 ∧ ¬ ∃ i ≤ n, primeGap i = Erdos853.r n := by
  apply Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ ∃ i ≤ n, primeGap i = t})
  let M := (Finset.range (n+1)).sup primeGap
  refine ⟨2*(M+1), by omega, by omega, ?_⟩
  rintro ⟨i, hi, he⟩
  have : primeGap i ≤ M := Finset.le_sup (f := primeGap) (Finset.mem_range.mpr (by omega : i < n+1))
  omega

/-- Uniform existence with almost-prime endpoints, counting factors with multiplicity. -/
def H1 : Prop :=
  ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → 2 ∣ d → (d : ℝ) ≤ C * Real.log N →
    ∃ a : ℕ, 2 ≤ a ∧ a + d ≤ N ∧
      a.primeFactorsList.length ≤ 20533 ∧ (a + d).primeFactorsList.length ≤ 20533 ∧
      ∀ j : ℕ, 0 < j → j < d → ¬ (a + j).Prime

/-- Within the initial total factor budget, a total above two can be strictly
improved while preserving the displacement, the height bound and the composite interior. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → 2 ∣ d → (d : ℝ) ≤ C * Real.log N →
    ∀ a : ℕ, 2 ≤ a → a + d ≤ N → (∀ j : ℕ, 0 < j → j < d → ¬ (a + j).Prime) →
      let total := a.primeFactorsList.length + (a + d).primeFactorsList.length
      2 < total → total ≤ 41066 →
      ∃ b : ℕ, 2 ≤ b ∧ b + d ≤ N ∧ (∀ j : ℕ, 0 < j → j < d → ¬ (b + j).Prime) ∧
        b.primeFactorsList.length + (b + d).primeFactorsList.length < total

theorem main : H1 → H2 → type_of% @Erdos853.erdos_853.parts.ii := by
  intro supply improve
  apply tendsto_atTop.mpr
  intro c
  obtain ⟨C, hC⟩ := exists_nat_ge c
  filter_upwards [supply C, improve C, eventually_ge_atTop (2 : ℕ)] with N hs hi two
  have logpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  apply (le_div_iff₀ logpos).mpr
  by_contra! hsmall
  let d := Erdos853.r N
  obtain ⟨hd, he, miss⟩ := missing N
  have even : 2 ∣ d := Nat.dvd_of_mod_eq_zero he
  have size : (d : ℝ) ≤ C * Real.log N :=
    hsmall.le.trans (mul_le_mul_of_nonneg_right hC logpos.le)
  obtain ⟨a, a2, ab, al, ar, ac⟩ := hs d hd even size
  let realized := fun t : ℕ => ∃ b : ℕ, 2 ≤ b ∧ b + d ≤ N ∧
    (∀ j : ℕ, 0 < j → j < d → ¬ (b + j).Prime) ∧
    b.primeFactorsList.length + (b+d).primeFactorsList.length = t
  classical
  have seed : ∃ t, realized t := ⟨_, a, a2, ab, ac, rfl⟩
  obtain ⟨b, b2, bound, inside, total⟩ := Nat.find_spec seed
  have cap : Nat.find seed ≤ 41066 :=
    (Nat.find_min' seed (show realized _ from ⟨a,a2,ab,ac,rfl⟩)).trans (by omega)
  have small : Nat.find seed ≤ 2 := by
    by_contra! h
    obtain ⟨s, s2, sb, sc, less⟩ :=
      hi d hd even size b b2 bound inside (by simpa only [total] using h) (by simpa only [total] using cap)
    exact Nat.find_min seed (less.trans_eq total) ⟨s,s2,sb,sc,rfl⟩
  have pos (v : ℕ) (hv : 2 ≤ v) : 0 < v.primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil v).mpr (by omega))
  have p := pos b b2
  have q := pos (b+d) (by omega)
  have left : b.Prime := prime_of_single_factor b2 (by omega)
  have right : (b+d).Prime := prime_of_single_factor (by omega) (by omega)
  exact miss (indexed_gap (d := d) hd bound left right inside)

end OMA.R_Erdos853_erdos_853_parts_ii_R3
