import FormalConjectures.ErdosProblems.«854»

/-!
# Erdős 854(ii) by adjoining one prime

Credit: @lastguru-net.

Write J for the largest internal gap, D for the number of distinct internal
gap lengths, and p for the largest prime. H2 bounds the increase in J when
one prime is adjoined by B times the increase in D plus A times the increase
in p. Summing bounds J by B D + A p plus a constant. H1 absorbs both error
terms. The increment estimate is a sufficient condition and remains open.
-/

namespace OMA.R_Erdos854_erdos_854_parts_ii_R3

open Filter Erdos854

/-- At the primorial with k+1 factors the distinct gap count eventually
dominates its largest prime (prime indices start at zero in Lean). -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    (Nat.nth Nat.Prime k : ℝ) ≤ ((gapSet (kthPrimorial (k + 1))).card : ℝ)

/-- Uniform one-prime increment bound, with signed differences in ℝ. -/
def H2 : Prop :=
  let largestGap (k : ℕ) : ℝ := maxGap (kthPrimorial (k + 1))
  let gapCount (k : ℕ) : ℝ := (gapSet (kthPrimorial (k + 1))).card
  let prime (k : ℕ) : ℝ := Nat.nth Nat.Prime k
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
    largestGap (k + 1) - largestGap k ≤
      B * (gapCount (k + 1) - gapCount k) + A * (prime (k + 1) - prime k)

theorem main : H1 → H2 → type_of% @Erdos854.erdos_854.parts.ii := by
  intro count h
  let largestGap (k : ℕ) : ℝ := maxGap (kthPrimorial (k + 1))
  let gapCount (k : ℕ) : ℝ := (gapSet (kthPrimorial (k + 1))).card
  let prime (k : ℕ) : ℝ := Nat.nth Nat.Prime k
  obtain ⟨A, B, hA, hB, hstep⟩ := h
  obtain ⟨K, hK⟩ := eventually_atTop.mp hstep
  let excess := fun k => largestGap k - B * gapCount k - A * prime k
  have decreasing : AntitoneOn excess (Set.Ici K) := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro k hk
    dsimp only [excess]
    linarith only [hK k hk]
  let C := A + B + |excess K| + 1
  have hC : 0 < C := by dsimp only [C]; linarith [abs_nonneg (excess K)]
  refine ⟨1 / C, one_div_pos.mpr hC, ?_⟩
  obtain ⟨L, hL⟩ := eventually_atTop.mp count
  apply eventually_atTop.mpr
  refine ⟨max K L + 1, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hk : K ≤ k := by omega
  have inherited : excess k ≤ excess K := decreasing (le_refl K) hk hk
  have hp : prime k ≤ gapCount k := hL k (by omega)
  have pone : 1 ≤ prime k := by
    change (1 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ)
    exact_mod_cast (Nat.prime_nth_prime k).one_le
  have done : 1 ≤ gapCount k := pone.trans hp
  have allowed : largestGap k ≤ C * gapCount k := by
    dsimp only [excess] at inherited
    dsimp only [C]
    nlinarith only [inherited, le_abs_self (excess K),
      mul_le_mul_of_nonneg_left hp hA,
      mul_le_mul_of_nonneg_left done (abs_nonneg (excess K)), done]
  change 1 / C * largestGap k ≤ gapCount k
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using allowed)

end OMA.R_Erdos854_erdos_854_parts_ii_R3
