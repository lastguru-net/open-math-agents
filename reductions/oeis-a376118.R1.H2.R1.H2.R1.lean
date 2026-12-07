import OMAReductions.R_oeis_a376118_R1_H2_R1

/-!
Separate the equality patterns by the sum of the first-occurrence labels
in a short prefix. This gives independent packets without duplicating prime
searches across steps. A palindrome has the same half-word when read from
either end.
-/

namespace OMA.R_oeis_a376118_R1_H2_R1_H2_R1

open OMA.S_oeis_a376118

/-- Pattern prefix with label sum congruent to 0 modulo 3. -/
def H1 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → 3 ≤ (Nat.digits 10 p).toFinset.card → (Nat.digits 10 p).toFinset.card ≤ 4 →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  (w.map w.idxOf).sum % 3 = 0 → False

/-- Pattern prefix with label sum congruent to 1 modulo 3. -/
def H2 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → 3 ≤ (Nat.digits 10 p).toFinset.card → (Nat.digits 10 p).toFinset.card ≤ 4 →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  (w.map w.idxOf).sum % 3 = 1 → False

/-- Pattern prefix with label sum congruent to 2 modulo 3. -/
def H3 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → 3 ≤ (Nat.digits 10 p).toFinset.card → (Nat.digits 10 p).toFinset.card ≤ 4 →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  (w.map w.idxOf).sum % 3 = 2 → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a376118_R1_H2_R1.H2 := by
  intro h0 h1 h2 p ht hb hlo hhi
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let r := (w.map w.idxOf).sum % 3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  interval_cases eq : r
  · exact h0 p ht hb hlo hhi eq
  · exact h1 p ht hb hlo hhi eq
  · exact h2 p ht hb hlo hhi eq

end OMA.R_oeis_a376118_R1_H2_R1_H2_R1
