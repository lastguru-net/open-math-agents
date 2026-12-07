import OMAReductions.R_oeis_a376118_R1_H2_R1

/-!
Separate the equality patterns by the sum of the first-occurrence labels
in a short prefix. This gives independent packets without duplicating prime
searches across steps. A palindrome has the same half-word when read from
either end.
-/

namespace OMA.R_oeis_a376118_R1_H2_R1_H4_R1

open OMA.S_oeis_a376118

/-- Pattern prefix with label sum congruent to 0 modulo 2. -/
def H1 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → 6 ≤ (Nat.digits 10 p).toFinset.card →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  (w.map w.idxOf).sum % 2 = 0 → False

/-- Pattern prefix with label sum congruent to 1 modulo 2. -/
def H2 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → 6 ≤ (Nat.digits 10 p).toFinset.card →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  (w.map w.idxOf).sum % 2 = 1 → False

theorem main : H1 → H2 → OMA.R_oeis_a376118_R1_H2_R1.H4 := by
  intro h0 h1 p ht hb hcount
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let r := (w.map w.idxOf).sum % 2
  have hr : r < 2 := Nat.mod_lt _ (by decide)
  interval_cases eq : r
  · exact h0 p ht hb hcount eq
  · exact h1 p ht hb hcount eq

end OMA.R_oeis_a376118_R1_H2_R1_H4_R1
