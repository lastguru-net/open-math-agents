import OMAReductions.R_oeis_a344146_R1_H1_R2
import Mathlib

/-! Checker-sized subranges of the pentanomial certificate. -/

namespace OMA.R_oeis_a344146_R1_H1_R2_H1_R1

open OMAPentanomialCertificate

/-- Degrees 4 through 1284. -/
def H1 : Prop :=
  ∀ n : Nat, 4 ≤ n → n < 1285 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 1285 through 1807. -/
def H2 : Prop :=
  ∀ n : Nat, 1285 ≤ n → n < 1808 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 1808 through 2207. -/
def H3 : Prop :=
  ∀ n : Nat, 1808 ≤ n → n < 2208 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 2208 through 2540. -/
def H4 : Prop :=
  ∀ n : Nat, 2208 ≤ n → n < 2541 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a344146_R1_H1_R2.H1 := by
  intro h1 h2 h3 h4
  exact (joinRanges (joinRanges h1 h2) (joinRanges h3 h4))

end OMA.R_oeis_a344146_R1_H1_R2_H1_R1
