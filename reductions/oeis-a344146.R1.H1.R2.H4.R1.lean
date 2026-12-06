import OMAReductions.R_oeis_a344146_R1_H1_R2
import Mathlib

/-! Checker-sized subranges of the pentanomial certificate. -/

namespace OMA.R_oeis_a344146_R1_H1_R2_H4_R1

open OMAPentanomialCertificate

/-- Degrees 4347 through 4521. -/
def H1 : Prop :=
  ∀ n : Nat, 4347 ≤ n → n < 4522 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 4522 through 4686. -/
def H2 : Prop :=
  ∀ n : Nat, 4522 ≤ n → n < 4687 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 4687 through 4845. -/
def H3 : Prop :=
  ∀ n : Nat, 4687 ≤ n → n < 4846 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 4846 through 5000. -/
def H4 : Prop :=
  ∀ n : Nat, 4846 ≤ n → n < 5001 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a344146_R1_H1_R2.H4 := by
  intro h1 h2 h3 h4
  exact (joinRanges (joinRanges h1 h2) (joinRanges h3 h4))

end OMA.R_oeis_a344146_R1_H1_R2_H4_R1
