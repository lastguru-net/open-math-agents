import OMAReductions.R_oeis_a344146_R1_H1_R2_H1_R1
import Mathlib

/-! Checker-sized subranges of the pentanomial certificate. -/

namespace OMA.R_oeis_a344146_R1_H1_R2_H1_R1_H3_R1

open OMAPentanomialCertificate

/-- Degrees 1808 through 1917. -/
def H1 : Prop :=
  ∀ n : Nat, 1808 ≤ n → n < 1918 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 1918 through 2019. -/
def H2 : Prop :=
  ∀ n : Nat, 1918 ≤ n → n < 2020 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 2020 through 2116. -/
def H3 : Prop :=
  ∀ n : Nat, 2020 ≤ n → n < 2117 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 2117 through 2207. -/
def H4 : Prop :=
  ∀ n : Nat, 2117 ≤ n → n < 2208 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a344146_R1_H1_R2_H1_R1.H3 := by
  intro h1 h2 h3 h4
  exact (joinRanges (joinRanges h1 h2) (joinRanges h3 h4))

end OMA.R_oeis_a344146_R1_H1_R2_H1_R1_H3_R1
