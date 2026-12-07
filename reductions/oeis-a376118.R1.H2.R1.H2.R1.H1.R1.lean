import OMAReductions.R_oeis_a376118_R1_H2_R1_H2_R1

/-!
Separate the pattern packet into contiguous intervals of the numerical
first-occurrence code. The cuts balance the number of prime certificates.
They have no mathematical significance beyond the independent verification.
-/

namespace OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H1_R1
open OMA.S_oeis_a376118

def H1 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → 3 ≤ (Nat.digits 10 p).toFinset.card → (Nat.digits 10 p).toFinset.card ≤ 4 →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let t := w.map w.idxOf
  t.sum % 3 = 0 → ((Nat.ofDigits 10 t) < 1001010) → False

def H2 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → 3 ≤ (Nat.digits 10 p).toFinset.card → (Nat.digits 10 p).toFinset.card ≤ 4 →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let t := w.map w.idxOf
  t.sum % 3 = 0 → (1001010 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2211210) → False

def H3 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → 3 ≤ (Nat.digits 10 p).toFinset.card → (Nat.digits 10 p).toFinset.card ≤ 4 →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let t := w.map w.idxOf
  t.sum % 3 = 0 → (2211210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540200) → False

def H4 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 → 3 ≤ (Nat.digits 10 p).toFinset.card → (Nat.digits 10 p).toFinset.card ≤ 4 →
  let w := (Nat.digits 10 p).take (min 7 (((Nat.digits 10 p).length+1)/2))
  let t := w.map w.idxOf
  t.sum % 3 = 0 → (4540200 ≤ (Nat.ofDigits 10 t)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a376118_R1_H2_R1_H2_R1.H1 := by
  intro k0 k1 k2 k3 p ht hb hlo hhi w hmod
  let x := Nat.ofDigits 10 (w.map w.idxOf)
  by_cases q0 : x < 1001010
  · exact k0 p ht hb hlo hhi hmod q0
  by_cases q1 : x < 2211210
  · exact k1 p ht hb hlo hhi hmod ⟨by change 1001010 ≤ x; omega, q1⟩
  by_cases q2 : x < 4540200
  · exact k2 p ht hb hlo hhi hmod ⟨by change 2211210 ≤ x; omega, q2⟩
  exact k3 p ht hb hlo hhi hmod (by change 4540200 ≤ x; omega)

end OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H1_R1
