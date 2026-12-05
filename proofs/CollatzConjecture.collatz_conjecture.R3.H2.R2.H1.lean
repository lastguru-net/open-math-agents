import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R2
import Mathlib

/-!
A short Collatz predecessor in the class 13 modulo 24, as required by
@aaddbda's reduction. The construction uses the six units modulo 9.
-/

open CollatzConjecture

/-- A power of two is stripped off by exactly that many even steps.
Adapted from `collatzStep_pow2_mul` in the R4 reduction, credit @gmarisi. -/
private lemma iterate_pow_two_mul (k a : ℕ) :
    collatzStep^[k] (2 ^ k * a) = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have he : Even (2 ^ (k + 1) * a) := ⟨2 ^ k * a, by ring⟩
    rw [collatzStep, if_pos he]
    have hd : 2 ^ (k + 1) * a / 2 = 2 ^ k * a := by
      rw [pow_succ, mul_assoc, Nat.mul_comm 2, ← mul_assoc]
      exact Nat.mul_div_cancel _ (by decide)
    rwa [hd]

private lemma scaled_residue {a r k : ℕ} (hr : r < 9) (ha : a % 9 = r)
    (hd : 72 ∣ 2 ^ k * 9) (hk : (2 ^ k * r) % 72 = 40) :
    (2 ^ k * a) % 72 = 40 := by
  have hag : a ≡ r [MOD 9] := ha.trans (Nat.mod_eq_of_lt hr).symm
  have hscaled : (2 ^ k * a) % 72 = (2 ^ k * r) % 72 :=
    (hag.mul_left' (2 ^ k)).of_dvd hd
  exact hscaled.trans hk

/-- The selected power is a multiple of 8, and multiplication by it sends
the given residue modulo 9 to 4. Together these give 40 modulo 72. -/
private lemma find_power (a : ℕ) (ha : ¬ 3 ∣ a) :
    ∃ k ≤ 8, (2 ^ k * a) % 72 = 40 := by
  have h₃ : a % 9 % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd a (by decide : 3 ∣ 9)]
    exact fun h => ha (Nat.dvd_of_mod_eq_zero h)
  have h₉ : a % 9 < 9 := Nat.mod_lt a (by decide)
  interval_cases hr : a % 9
  · exact (h₃ (by decide)).elim
  · exact ⟨8, by decide, scaled_residue (by decide) hr (by decide) (by decide)⟩
  · exact ⟨7, by decide, scaled_residue (by decide) hr (by decide) (by decide)⟩
  · exact (h₃ (by decide)).elim
  · exact ⟨6, by decide, scaled_residue (by decide) hr (by decide) (by decide)⟩
  · exact ⟨3, by decide, scaled_residue (by decide) hr (by decide) (by decide)⟩
  · exact (h₃ (by decide)).elim
  · exact ⟨4, by decide, scaled_residue (by decide) hr (by decide) (by decide)⟩
  · exact ⟨5, by decide, scaled_residue (by decide) hr (by decide) (by decide)⟩

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2.H1 := by
  intro a _ ha
  obtain ⟨k, hk, hr⟩ := find_power a ha
  let b := 24 * ((2 ^ k * a) / 72) + 13
  have hb : b % 24 = 13 := by dsimp [b]; omega
  have hodd : ¬ Even b := by rw [Nat.even_iff]; dsimp [b]; omega
  have hmul : 3 * b + 1 = 2 ^ k * a := by dsimp [b]; omega
  refine ⟨b, k + 1, hb, by omega, ?_⟩
  rw [Function.iterate_succ_apply]
  have hstep : collatzStep b = 2 ^ k * a := by
    rw [collatzStep, if_neg hodd, hmul]
  rw [hstep, iterate_pow_two_mul]
