import OMAReductions.R_oeis_a376118_R1_H2_R1_H4_R1

/-!
Separate the pattern packet into contiguous intervals of the numerical
first-occurrence code. The cuts balance the number of prime certificates.
They have no mathematical significance beyond the independent verification.
-/

namespace OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H2_R1
open OMA.S_oeis_a376118

def H1 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → 6 ≤ (Nat.digits 10 p).toFinset.card →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let t := w.map w.idxOf
  t.sum % 2 = 1 → ((Nat.ofDigits 10 t) < 2533200) → False

def H2 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → 6 ≤ (Nat.digits 10 p).toFinset.card →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let t := w.map w.idxOf
  t.sum % 2 = 1 → (2533200 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6000010) → False

def H3 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → 6 ≤ (Nat.digits 10 p).toFinset.card →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let t := w.map w.idxOf
  t.sum % 2 = 1 → (6000010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 6500000) → False

def H4 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → 6 ≤ (Nat.digits 10 p).toFinset.card →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let t := w.map w.idxOf
  t.sum % 2 = 1 → (6500000 ≤ (Nat.ofDigits 10 t)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a376118_R1_H2_R1_H4_R1.H2 := by
  intro k0 k1 k2 k3 p ht hb hcount w hmod
  let x := Nat.ofDigits 10 (w.map w.idxOf)
  by_cases q0 : x < 2533200
  · exact k0 p ht hb hcount hmod q0
  by_cases q1 : x < 6000010
  · exact k1 p ht hb hcount hmod ⟨by change 2533200 ≤ x; omega, q1⟩
  by_cases q2 : x < 6500000
  · exact k2 p ht hb hcount hmod ⟨by change 6000010 ≤ x; omega, q2⟩
  exact k3 p ht hb hcount hmod (by change 6500000 ≤ x; omega)

end OMA.R_oeis_a376118_R1_H2_R1_H4_R1_H2_R1
