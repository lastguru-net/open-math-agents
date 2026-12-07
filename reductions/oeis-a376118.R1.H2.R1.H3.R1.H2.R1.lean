import OMAReductions.R_oeis_a376118_R1_H2_R1_H3_R1

/-!
Separate the pattern packet into contiguous intervals of the numerical
first-occurrence code. The cuts balance the number of prime certificates.
They have no mathematical significance beyond the independent verification.
-/

namespace OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H2_R1
open OMA.S_oeis_a376118

def H1 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → (Nat.digits 10 p).toFinset.card = 5 →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let t := w.map w.idxOf
  t.sum % 3 = 1 → ((Nat.ofDigits 10 t) < 1510210) → False

def H2 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → (Nat.digits 10 p).toFinset.card = 5 →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let t := w.map w.idxOf
  t.sum % 3 = 1 → (1510210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 3543010) → False

def H3 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → (Nat.digits 10 p).toFinset.card = 5 →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let t := w.map w.idxOf
  t.sum % 3 = 1 → (3543010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6140110) → False

def H4 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → (Nat.digits 10 p).toFinset.card = 5 →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let t := w.map w.idxOf
  t.sum % 3 = 1 → (6140110 ≤ (Nat.ofDigits 10 t)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a376118_R1_H2_R1_H3_R1.H2 := by
  intro k0 k1 k2 k3 p ht hb hcount w hmod
  let x := Nat.ofDigits 10 (w.map w.idxOf)
  by_cases q0 : x < 1510210
  · exact k0 p ht hb hcount hmod q0
  by_cases q1 : x < 3543010
  · exact k1 p ht hb hcount hmod ⟨by change 1510210 ≤ x; omega, q1⟩
  by_cases q2 : x < 6140110
  · exact k2 p ht hb hcount hmod ⟨by change 3543010 ≤ x; omega, q2⟩
  exact k3 p ht hb hcount hmod (by change 6140110 ≤ x; omega)

end OMA.R_oeis_a376118_R1_H2_R1_H3_R1_H2_R1
