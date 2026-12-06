import OMAReductions.R_oeis_a344146_R1_H1_R2_H3_R1
import Mathlib

/-! Checker-sized subranges of the pentanomial certificate. -/

namespace OMA.R_oeis_a344146_R1_H1_R2_H3_R1_H1_R1

open OMAPentanomialCertificate

/-- Degrees 3567 through 3619. -/
def H1 : Prop :=
  ∀ n : Nat, 3567 ≤ n → n < 3620 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 3620 through 3672. -/
def H2 : Prop :=
  ∀ n : Nat, 3620 ≤ n → n < 3673 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 3673 through 3726. -/
def H3 : Prop :=
  ∀ n : Nat, 3673 ≤ n → n < 3727 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 3727 through 3777. -/
def H4 : Prop :=
  ∀ n : Nat, 3727 ≤ n → n < 3778 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a344146_R1_H1_R2_H3_R1.H1 := by
  intro h1 h2 h3 h4
  exact (joinRanges (joinRanges h1 h2) (joinRanges h3 h4))

end OMA.R_oeis_a344146_R1_H1_R2_H3_R1_H1_R1
