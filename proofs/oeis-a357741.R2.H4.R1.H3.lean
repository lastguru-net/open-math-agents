import OMAReductions.R_oeis_a357741_R2_H4_R1

section

/-!
# Explicit bounds for the A357741 semiprime rank

This standalone adaptation of `oeis-a357741.R1.H1` certifies the inequalities
at the endpoints of the alternate reduction's larger hop `x+x/128`. The
least-prime argument is also adapted from Daniel Zagaynov's A357741 reduction.
The cut points are packed; Lean checks the table recurrences and every
endpoint inequality before applying monotonicity of the semiprime rank.

The Chebyshev inequalities with weights of period 420 are adapted from
`proofs/OeisA110835.conjecture.R2.H1.lean` in open-math-agents. The bitmask sieve is adapted
from `proofs/oeis-a263001.lean` and `proofs/oeis-a262999.lean`, ultimately from Neal Patel's
`A262995Refutation.lean` at e0c9810910fd2faa896326257d0a7b95216756cc.

MIT License

Copyright (c) 2026 Neal Patel

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Real Finset ArithmeticFunction

namespace A357741Chebyshev

/-- `T N = log N!`. -/
noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

/-- `S N = ψ(N) = ∑_{0 < n ≤ N} Λ n`. -/
noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

theorem psi_nat (N : ℕ) : Chebyshev.psi N = S N := by
  simp [Chebyshev.psi, S]

theorem divisors_eq_filter (m : ℕ) (hm : m ≠ 0) :
    m.divisors = (Ioc 0 m).filter (· ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hm), Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, hm⟩

/-- Chebyshev's identity: `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
theorem T_eq (N : ℕ) : T N = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  induction N with
  | zero => simp [T]
  | succ N ih =>
    have h1 : T (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) + T N := by
      simp only [T, Nat.factorial_succ, Nat.cast_mul]
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : ∀ n ∈ Ioc 0 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ)
        = Λ n * ((N / n : ℕ) : ℝ) + (if n ∣ N + 1 then Λ n else 0) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [h1, ih, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← divisors_eq_filter (N + 1) (Nat.succ_ne_zero N), ArithmeticFunction.vonMangoldt_sum,
      Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    ring

theorem T_div (N d : ℕ) (hd : 0 < d) :
    T (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (((N / n) / d : ℕ) : ℝ) := by
  rw [T_eq]
  have hc : ∀ n, (N / d) / n = (N / n) / d := by
    intro n; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp_rw [hc]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.div_le_self N d)⟩
  · intro n hn hn'
    simp only [Finset.mem_Ioc, not_and, not_le] at hn hn'
    have : N / d < n := hn' hn.1
    rw [← hc, Nat.div_eq_of_lt this]
    simp

/-- Chebyshev's weight function. -/
def fC (k : ℕ) : ℤ := (k : ℤ) - ((k / 2 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) - ((k / 5 : ℕ) : ℤ)
  + ((k / 30 : ℕ) : ℤ)

theorem fC_le_one (k : ℕ) : fC k ≤ 1 := by unfold fC; omega
theorem fC_cast (k : ℕ) : ((fC k : ℤ) : ℝ) = (k : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)
    - ((k / 5 : ℕ) : ℝ) + ((k / 30 : ℕ) : ℝ) := by
  unfold fC
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

/-- Chebyshev's combination. -/
noncomputable def C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)

theorem C_eq (N : ℕ) : C N = ∑ n ∈ Ioc 0 N, Λ n * (fC (N / n) : ℝ) := by
  rw [C, T_eq N, T_div N 2 (by norm_num), T_div N 3 (by norm_num), T_div N 5 (by norm_num),
    T_div N 30 (by norm_num), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [fC_cast]
  simp only [Nat.div_div_eq_div_mul]
  ring

theorem C_le_S (N : ℕ) : C N ≤ S N := by
  rw [C_eq, S]
  apply Finset.sum_le_sum
  intro n _
  have h1 : (fC (N / n) : ℝ) ≤ 1 := by exact_mod_cast fC_le_one (N / n)
  have h2 : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

theorem sum_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc a c, f n = ∑ n ∈ Ioc a b, f n + ∑ n ∈ Ioc b c, f n :=
  (Finset.sum_Ioc_consecutive f hab hbc).symm

theorem S_sub (a b : ℕ) (hab : a ≤ b) : S b - S a = ∑ n ∈ Ioc a b, Λ n := by
  rw [S, S, sum_split 0 a b (Nat.zero_le a) hab]; ring

end A357741Chebyshev

namespace A357741Chebyshev

/-- `g y = y log y - y`. -/
noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

/-- Tangent-line inequality for the convex function `g`. -/
theorem g_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g a + Real.log a * (b - a) ≤ g b := by
  unfold g
  rcases hb.eq_or_lt with rfl | hb
  · simp; nlinarith [Real.log_le_sub_one_of_pos ha]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have h2 : b * (1 - a / b) = b - a := by field_simp
    have h3 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
    nlinarith

theorem g_ge_neg_one (y : ℝ) (hy : 0 ≤ y) : -1 ≤ g y := by
  have := g_tangent (a := 1) one_pos hy
  simp [g] at this ⊢; linarith

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_ge (M : ℕ) : g M ≤ T M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [g, T]
  · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold g T; linarith

theorem T_le (M : ℕ) (hM : 1 ≤ M) : T M ≤ g M + Real.log M / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold g T
  push_cast at h ⊢
  linarith

theorem log_nat_mono {m N : ℕ} (h : m ≤ N) : Real.log m ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem T_div_ge (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    g ((N : ℝ) / d) - Real.log N ≤ T (N / d) := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyN : y ≤ N := by
    rw [hy]; exact div_le_self (by positivity) (by exact_mod_cast hd)
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hMge : y - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor y
    rwa [hy, Nat.floor_div_eq_div] at this
  have ht := g_tangent hy0 (Nat.cast_nonneg (N / d))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have key : -Real.log N ≤ Real.log y * (((N / d : ℕ) : ℝ) - y) := by
    rcases le_or_gt 1 y with h1 | h1
    · have hl : 0 ≤ Real.log y := Real.log_nonneg h1
      have hl2 : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN
      nlinarith
    · have hl : Real.log y < 0 := Real.log_neg hy0 h1
      nlinarith
  have := T_ge (N / d)
  linarith

theorem T_div_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    T (N / d) ≤ g ((N : ℝ) / d) + Real.log N / 2 + 1 := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
  · rw [h0, T_zero]
    have := g_ge_neg_one y hy0.le
    linarith
  · have hM : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hpos
    have ht := g_tangent hM hy0.le
    have hl : 0 ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    have hl2 : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N d)
    have h1 := T_le (N / d) hpos
    nlinarith

/-- Chebyshev's constant `A = log(2^{1/2} 3^{1/3} 5^{1/5} / 30^{1/30}) ≈ 0.92129`. -/
noncomputable def A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

theorem g_comb (N : ℝ) (hN : 0 < N) :
    g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold g A
  rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
    Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num), h30]
  ring

theorem C_ge (N : ℕ) (hN : 1 ≤ N) : A * N - 5 / 2 * Real.log N - 3 ≤ C N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_ge N
  have a2 := T_div_le N 2 hN (by norm_num)
  have a3 := T_div_le N 3 hN (by norm_num)
  have a5 := T_div_le N 5 hN (by norm_num)
  have a30 := T_div_ge N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

/-- Chebyshev's lower bound, explicit: `ψ(N) ≥ A N - (5/2) log N - 3`. -/
theorem S_ge (N : ℕ) : A * N - 5 / 2 * Real.log N - 3 ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  · exact (C_ge N hN).trans (C_le_S N)

end A357741Chebyshev

namespace A357741Chebyshev

theorem sqrt_le_mul (m : ℝ) (N : ℝ) (k : ℝ) (hk : 0 ≤ k) (h : m ≤ k ^ 2 * N) :
    Real.sqrt m ≤ k * Real.sqrt N := by
  rcases le_or_gt 0 N with hN | hN
  · rw [show k * Real.sqrt N = Real.sqrt (k ^ 2 * N) by
      rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]]
    exact Real.sqrt_le_sqrt h
  · have : m ≤ 0 := by nlinarith [sq_nonneg k]
    rw [Real.sqrt_eq_zero'.mpr this]
    exact mul_nonneg hk (Real.sqrt_nonneg _)

theorem cast_div_gt (N d : ℕ) : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
  have := Nat.sub_one_lt_floor ((N : ℝ) / d)
  rwa [Nat.floor_div_eq_div] at this

theorem theta_eq_of_no_prime (N M : ℕ) (hNM : N ≤ M) (h : ∀ p, p.Prime → N < p → M < p) :
    Chebyshev.theta M = Chebyshev.theta N := by
  unfold Chebyshev.theta
  simp only [Nat.floor_natCast]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hpM⟩, hp⟩
    refine ⟨⟨h0, ?_⟩, hp⟩
    by_contra hc
    push_neg at hc
    exact absurd hpM (not_le.mpr (h p hp hc))
  · rintro ⟨⟨h0, hpN⟩, hp⟩
    exact ⟨⟨h0, hpN.trans hNM⟩, hp⟩

end A357741Chebyshev

namespace A357741Chebyshev

end A357741Chebyshev

/-! ## Generic Chebyshev-type weight systems (for intervals `(x, (1+1/k) x]` with `k > 5`) -/

namespace A357741Chebyshev

/-- A weight system: a list of pairs `(d, c)`, meaning `∑ c ⌊t/d⌋`. -/
abbrev Weights := List (ℕ × ℤ)

def fW : Weights → ℕ → ℤ
  | [], _ => 0
  | p :: W, k => p.2 * ((k / p.1 : ℕ) : ℤ) + fW W k

noncomputable def CW : Weights → ℕ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * T (N / p.1) + CW W N

theorem CW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℕ) :
    CW W N = ∑ n ∈ Ioc 0 N, Λ n * (fW W (N / n) : ℝ) := by
  induction W with
  | nil => simp [CW, fW]
  | cons p W ih =>
    rw [CW, ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), T_div N p.1 (hW p (by simp)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

/-- Runs: a list of triples `(α, β, w)`, meaning `w · 1[α ≤ t < β]`. -/
abbrev Runs := List (ℕ × ℕ × ℕ)

def hR : Runs → ℕ → ℤ
  | [], _ => 0
  | r :: R, k => (if r.1 ≤ k ∧ k < r.2.1 then (r.2.2 : ℤ) else 0) + hR R k

noncomputable def SR : Runs → ℕ → ℝ
  | [], _ => 0
  | r :: R, N => (r.2.2 : ℝ) * (S (N / r.1) - S (N / r.2.1)) + SR R N

theorem run_sum (α β N : ℕ) (h1 : 1 ≤ α) (h2 : α ≤ β) :
    ∑ n ∈ Ioc 0 N, Λ n * (if α ≤ N / n ∧ N / n < β then (1 : ℝ) else 0) = S (N / α) - S (N / β) := by
  rw [S_sub _ _ (Nat.div_le_div_left h2 (by omega))]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, hα, hβ⟩
      refine ⟨?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by have := (Nat.div_lt_iff_lt_mul hn0).mp hβ; linarith)
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr
          (by have := (Nat.le_div_iff_mul_le hn0).mp hα; linarith)
    · rintro ⟨hlo, hhi⟩
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlo
      have hnN : n ≤ N := hhi.trans (Nat.div_le_self N α)
      refine ⟨⟨hn0, hnN⟩, ?_, ?_⟩
      · exact (Nat.le_div_iff_mul_le hn0).mpr
          (by have := (Nat.le_div_iff_mul_le (by omega)).mp hhi; linarith)
      · exact (Nat.div_lt_iff_lt_mul hn0).mpr
          (by have := (Nat.div_lt_iff_lt_mul (by omega)).mp hlo; linarith)

theorem SR_eq (R : Runs) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Λ n * (hR R (N / n) : ℝ) = SR R N := by
  induction R with
  | nil => simp [hR, SR]
  | cons r R ih =>
    have hr := hR1 r (by simp)
    rw [SR, ← ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq)),
      ← run_sum r.1 r.2.1 N hr.1 hr.2, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hR, Int.cast_add]
    split_ifs <;> push_cast <;> ring

/-- Lower-bound structure: if `fW + hR ≤ Q` pointwise, then `CW + SR ≤ Q ψ`. -/
theorem lower_struct (W : Weights) (R : Runs) (Q : ℕ) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q) (N : ℕ) :
    CW W N + SR R N ≤ Q * S N := by
  rw [CW_eq W hW, ← SR_eq R hR1, ← Finset.sum_add_distrib, S, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (fW W (N / n) : ℝ) + (hR R (N / n) : ℝ) ≤ Q := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-- Upper-bound structure: if `hR ≤ fW` pointwise, then `SR ≤ CW`. -/
theorem upper_struct (W : Weights) (R : Runs) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → hR R k ≤ fW W k) (N : ℕ) :
    SR R N ≤ CW W N := by
  rw [CW_eq W hW, ← SR_eq R hR1]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (hR R (N / n) : ℝ) ≤ (fW W (N / n) : ℝ) := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-! ### Periodicity: pointwise conditions from finitely many checks -/

theorem fW_add (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (k : ℕ) :
    fW W (P + k) = fW W P + fW W k := by
  induction W with
  | nil => simp [fW]
  | cons p W ih =>
    simp only [fW]
    rw [ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)),
      Nat.add_div_of_dvd_right (hP p (by simp))]
    push_cast; ring

theorem fW_periodic (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0) (k : ℕ) :
    fW W k = fW W (k % P) := by
  have key : ∀ q r, fW W (P * q + r) = fW W r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show P * (q + 1) + r = P + (P * q + r) by ring, fW_add W P hP, h0, zero_add, ih]
  conv_lhs => rw [← Nat.div_add_mod k P]
  exact key _ _

theorem hR_eq_zero (R : Runs) (B : ℕ) (hB : ∀ r ∈ R, r.2.1 ≤ B) (k : ℕ) (hk : B ≤ k) :
    hR R k = 0 := by
  induction R with
  | nil => simp [hR]
  | cons r R ih =>
    simp only [hR]
    rw [ih (fun q hq => hB q (List.mem_cons_of_mem _ hq))]
    have := hB r (by simp)
    rw [if_neg (by omega)]; simp

/-- Lower pointwise condition from a finite certificate. -/
theorem lower_pt (W : Weights) (R : Runs) (Q P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0)
    (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → fW W k + hR R k ≤ Q)
    (hper : ∀ k < P, fW W k ≤ Q) : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, add_zero, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

/-- Upper pointwise condition from a finite certificate. -/
theorem upper_pt (W : Weights) (R : Runs) (P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0) (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → hR R k ≤ fW W k)
    (hper : ∀ k < P, 0 ≤ fW W k) : ∀ k, 1 ≤ k → hR R k ≤ fW W k := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

end A357741Chebyshev

namespace A357741Chebyshev

noncomputable def gW : Weights → ℝ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * g (N / p.1) + gW W N

noncomputable def meanW : Weights → ℝ
  | [] => 0
  | p :: W => (p.2 : ℝ) / p.1 + meanW W

noncomputable def KW : Weights → ℝ
  | [] => 0
  | p :: W => -((p.2 : ℝ) * Real.log p.1 / p.1) + KW W

noncomputable def absW : Weights → ℝ
  | [] => 0
  | p :: W => |(p.2 : ℝ)| + absW W

theorem gW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℝ) (hN : 0 < N) :
    gW W N = N * (Real.log N - 1) * meanW W + N * KW W := by
  induction W with
  | nil => simp [gW, meanW, KW]
  | cons p W ih =>
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    simp only [gW, meanW, KW]
    rw [ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), g, Real.log_div hN.ne' hd.ne']
    field_simp
    ring

theorem CW_ge (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    gW W N - absW W * (Real.log N + 1) ≤ CW W N := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem CW_le (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    CW W N ≤ gW W N + absW W * (Real.log N + 1) := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem meanW_mul (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (hW : ∀ p ∈ W, 0 < p.1) :
    (P : ℝ) * meanW W = fW W P := by
  induction W with
  | nil => simp [meanW, fW]
  | cons p W ih =>
    simp only [meanW, fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, ih (fun q hq => hP q (List.mem_cons_of_mem _ hq))
      (fun q hq => hW q (List.mem_cons_of_mem _ hq)),
      Nat.cast_div (hP p (by simp)) (by exact_mod_cast (hW p (by simp)).ne')]
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    field_simp

/-- With mean zero (`fW W P = 0`), the weighted sum is `K_W · N` up to `O(log N)`. -/
theorem CW_bounds (W : Weights) (P : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (h0 : fW W P = 0) (N : ℕ) (hN : 1 ≤ N) :
    KW W * N - absW W * (Real.log N + 1) ≤ CW W N ∧
    CW W N ≤ KW W * N + absW W * (Real.log N + 1) := by
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hm : meanW W = 0 := by
    have := meanW_mul W P hP hW0
    rw [h0] at this
    have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP0.ne'
    simpa [hP'] using this
  have hg := gW_eq W hW0 N (by exact_mod_cast hN)
  rw [hm] at hg
  have a := CW_ge W hW N hN
  have b := CW_le W hW N hN
  constructor <;> nlinarith

end A357741Chebyshev

/-! ## Interval `(x, 7x/6]`: one bootstrap round with weights on divisors of 210 -/

namespace A357741Chebyshev

theorem log_le_sqrt' (N : ℕ) (hN : 1 ≤ N) : Real.log N ≤ 7359 / 10000 * Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsq : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt hN0.le).symm
  have he : (271813 / 100000 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hs hepos)
  rw [Real.log_div hs.ne' hepos.ne', Real.log_exp] at h
  have h2 : Real.sqrt N / Real.exp 1 ≤ Real.sqrt N / (271813 / 100000) :=
    div_le_div_of_nonneg_left hs.le (by norm_num) he
  have h3 : Real.log (Real.sqrt N) ≤ Real.sqrt N / (271813 / 100000) := by linarith
  have h4 : Real.log N = 2 * Real.log (Real.sqrt N) := by
    conv_lhs => rw [hsq]
    rw [Real.log_pow]; push_cast; ring
  rw [h4]; linarith

theorem log_pow_ratio (p a b : ℕ) (hp : 0 < p) :
    1 - (2 : ℝ) ^ b / (p : ℝ) ^ a ≤ a * Real.log p - b * Real.log 2 ∧
    a * Real.log p - b * Real.log 2 ≤ (p : ℝ) ^ a / 2 ^ b - 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hr : (0 : ℝ) < (p : ℝ) ^ a / 2 ^ b := by positivity
  have hl : Real.log ((p : ℝ) ^ a / 2 ^ b) = a * Real.log p - b * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hr
    rw [hl, inv_div] at this; exact this
  · have := Real.log_le_sub_one_of_pos hr
    rw [hl] at this; exact this

theorem log3_lo : (1098612247 : ℝ) / 1000000000 ≤ Real.log 3 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log3_hi : Real.log 3 ≤ (1098612331 : ℝ) / 1000000000 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log5_lo : (201179719 : ℝ) / 125000000 ≤ Real.log 5 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log5_hi : Real.log 5 ≤ (201179759 : ℝ) / 125000000 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log7_lo : (389181887 : ℝ) / 200000000 ≤ Real.log 7 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log7_hi : Real.log 7 ≤ (97295543 : ℝ) / 50000000 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log2_lo' : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
theorem log2_hi' : Real.log 2 ≤ (0.6931471808 : ℝ) := Real.log_two_lt_d9.le

theorem log_6 : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_10 : Real.log 10 = Real.log 2 + Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_14 : Real.log 14 = Real.log 2 + Real.log 7 := by
  rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_21 : Real.log 21 = Real.log 3 + Real.log 7 := by
  rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_35 : Real.log 35 = Real.log 5 + Real.log 7 := by
  rw [show (35 : ℝ) = 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_42 : Real.log 42 = Real.log 2 + Real.log 3 + Real.log 7 := by
  rw [show (42 : ℝ) = 2 * 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by
  rw [show (70 : ℝ) = 2 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_105 : Real.log 105 = Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (105 : ℝ) = 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_210 : Real.log 210 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (210 : ℝ) = 2 * 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

end A357741Chebyshev

namespace A357741Chebyshev

theorem A_ge' : (92129 / 100000 : ℝ) ≤ A := by
  unfold A; linarith [log2_lo', log3_lo, log5_lo]

theorem one_le_sqrt_nat (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.sqrt N :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hN)

theorem floor_le (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

end A357741Chebyshev

namespace A357741Chebyshev

/-- Generic prime chain with ratio `u / v`. -/
def chainR (u v : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => decide (v * b ≤ u * a) && chainR u v b t

theorem chainR_cover (u v : ℕ) (l : List ℕ) : ∀ a : ℕ, (∀ p ∈ l, p.Prime) → chainR u v a l = true →
    ∀ x, a ≤ x → (∃ p ∈ l, x < p) → ∃ p, p.Prime ∧ x < p ∧ v * p ≤ u * x := by
  induction l with
  | nil => intro a _ _ x _ ⟨p, hp, _⟩; simp at hp
  | cons b t ih =>
    intro a hpr hch x hax hex
    simp only [chainR, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hxb : x < b
    · exact ⟨b, hpr b (by simp), hxb, le_trans hch.1 (Nat.mul_le_mul_left u hax)⟩
    · push_neg at hxb
      apply ih b (fun p hp => hpr p (by simp [hp])) hch.2 x hxb
      obtain ⟨p, hp, hxp⟩ := hex
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact ⟨p, hp, hxp⟩

end A357741Chebyshev

/-! ## Interval `(x, 8x/7]` (tag 7): one bootstrap round, weights on divisors of 420 -/

namespace A357741Chebyshev

theorem log_20 : Real.log 20 = Real.log 2 + Real.log 2 + Real.log 5 := by
  rw [show (20 : ℝ) = 2 * 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_420 : Real.log 420 = Real.log 2 + Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (420 : ℝ) = 2 * 2 * 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

def WU7 : Weights := [(1, 1), (2, -1), (3, -1), (5, -1), (7, -1), (10, 1), (14, 1), (20, -1), (21, 1), (30, 1), (42, -1), (420, -1)]
def WL7 : Weights := [(1, 3), (2, -3), (3, -3), (5, -3), (6, 2), (7, -3), (10, 1), (14, 1), (21, 1), (35, 1), (42, -1), (70, -2), (105, -1), (210, 2)]
def RU7a : Runs := [(1, 6, 1)]
def RU7 : Runs := [(1, 6, 1), (13, 15, 1), (29, 35, 1), (31, 36, 1)]
def RL7 : Runs := [(1, 13, 2), (6, 11, 1), (14, 17, 2), (15, 17, 1), (15, 19, 2), (20, 23, 1), (20, 40, 1), (24, 29, 1)]

theorem WU7_pos : ∀ p ∈ WU7, 1 ≤ p.1 := by decide
theorem WU7_pos0 : ∀ p ∈ WU7, 0 < p.1 := by decide
theorem WU7_dvd : ∀ p ∈ WU7, p.1 ∣ 420 := by decide
set_option maxRecDepth 100000 in
theorem WU7_mean : fW WU7 420 = 0 := by decide

theorem WL7_pos : ∀ p ∈ WL7, 1 ≤ p.1 := by decide
theorem WL7_pos0 : ∀ p ∈ WL7, 0 < p.1 := by decide
theorem WL7_dvd : ∀ p ∈ WL7, p.1 ∣ 420 := by decide
set_option maxRecDepth 100000 in
theorem WL7_mean : fW WL7 420 = 0 := by decide

theorem RU7a_ok : ∀ r ∈ RU7a, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide

theorem RU7_ok : ∀ r ∈ RU7, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide

theorem RL7_ok : ∀ r ∈ RL7, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide

set_option maxRecDepth 100000 in
theorem ptU7a : ∀ k, 1 ≤ k → hR RU7a k ≤ fW WU7 k :=
  upper_pt WU7 RU7a 420 6 (by norm_num) WU7_dvd WU7_mean (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem ptU7 : ∀ k, 1 ≤ k → hR RU7 k ≤ fW WU7 k :=
  upper_pt WU7 RU7 420 36 (by norm_num) WU7_dvd WU7_mean (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem ptL7 : ∀ k, 1 ≤ k → fW WL7 k + hR RL7 k ≤ 5 :=
  lower_pt WL7 RL7 5 420 40 (by norm_num) WL7_dvd WL7_mean (by decide) (by decide) (by decide)

theorem absW_WU7 : absW WU7 = 12 := by simp [absW, WU7]; norm_num
theorem absW_WL7 : absW WL7 = 27 := by simp [absW, WL7]; norm_num

theorem KW_WU7_le : KW WU7 ≤ ((8887 : ℝ) / 10000) := by
  simp only [KW, WU7]
  push_cast
  simp only [Real.log_one, log_6, log_10, log_14, log_20, log_21, log_30, log_35, log_42, log_70, log_105, log_210, log_420]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi]

theorem KW_WL7_ge : ((1439579 : ℝ) / 500000) ≤ KW WL7 := by
  simp only [KW, WL7]
  push_cast
  simp only [Real.log_one, log_6, log_10, log_14, log_20, log_21, log_30, log_35, log_42, log_70, log_105, log_210, log_420]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi]

set_option maxHeartbeats 4000000 in
theorem S_le_U0_7 (N : ℕ) : S N ≤ ((21329 : ℝ) / 20000) * N + 37 * Real.sqrt N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := upper_struct WU7 RU7a WU7_pos0 RU7a_ok ptU7a N
  simp only [SR, RU7a, Nat.div_one, Nat.cast_one, one_mul, add_zero] at hs
  have hc := (CW_bounds WU7 420 (by norm_num) WU7_dvd WU7_pos WU7_mean N hN).2
  rw [absW_WU7] at hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK := mul_le_mul_of_nonneg_right KW_WU7_le hN0
  have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := floor_le N 6; push_cast at this; exact this
  have q6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ ((1021 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  push_cast at hc hK ⊢
  linarith

set_option maxHeartbeats 8000000 in
theorem S_ge_L1_7 (N : ℕ) : ((11699 : ℝ) / 12500) * N - 66 * Real.sqrt N ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := lower_struct WL7 RL7 5 WL7_pos0 RL7_ok ptL7 N
  simp only [SR, RL7, Nat.div_one, add_zero] at hs
  have hc := (CW_bounds WL7 420 (by norm_num) WL7_dvd WL7_pos WL7_mean N hN).1
  rw [absW_WL7] at hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK := mul_le_mul_of_nonneg_right KW_WL7_ge hN0
  have i6 := S_ge (N / 6)
  have a6 : ((92129 : ℝ) / 100000) * ((N / 6 : ℕ) : ℝ) ≤ A * ((N / 6 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i14 := S_ge (N / 14)
  have a14 : ((92129 : ℝ) / 100000) * ((N / 14 : ℕ) : ℝ) ≤ A * ((N / 14 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i15 := S_ge (N / 15)
  have a15 : ((92129 : ℝ) / 100000) * ((N / 15 : ℕ) : ℝ) ≤ A * ((N / 15 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i20 := S_ge (N / 20)
  have a20 : ((92129 : ℝ) / 100000) * ((N / 20 : ℕ) : ℝ) ≤ A * ((N / 20 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i24 := S_ge (N / 24)
  have a24 : ((92129 : ℝ) / 100000) * ((N / 24 : ℕ) : ℝ) ≤ A * ((N / 24 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have u11 := S_le_U0_7 (N / 11)
  have u13 := S_le_U0_7 (N / 13)
  have u17 := S_le_U0_7 (N / 17)
  have u19 := S_le_U0_7 (N / 19)
  have u23 := S_le_U0_7 (N / 23)
  have u29 := S_le_U0_7 (N / 29)
  have u40 := S_le_U0_7 (N / 40)
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := floor_le N 6; push_cast at this; exact this
  have q6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ ((1021 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m11 : ((N / 11 : ℕ) : ℝ) ≤ (N : ℝ) / 11 := by
    have := floor_le N 11; push_cast at this; exact this
  have q11 : Real.sqrt ((N / 11 : ℕ) : ℝ) ≤ ((3017 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m13 : ((N / 13 : ℕ) : ℝ) ≤ (N : ℝ) / 13 := by
    have := floor_le N 13; push_cast at this; exact this
  have q13 : Real.sqrt ((N / 13 : ℕ) : ℝ) ≤ ((111 : ℝ) / 400) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m14 : ((N / 14 : ℕ) : ℝ) ≤ (N : ℝ) / 14 := by
    have := floor_le N 14; push_cast at this; exact this
  have q14 : Real.sqrt ((N / 14 : ℕ) : ℝ) ≤ ((1337 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m15 : ((N / 15 : ℕ) : ℝ) ≤ (N : ℝ) / 15 := by
    have := floor_le N 15; push_cast at this; exact this
  have q15 : Real.sqrt ((N / 15 : ℕ) : ℝ) ≤ ((2583 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m17 : ((N / 17 : ℕ) : ℝ) ≤ (N : ℝ) / 17 := by
    have := floor_le N 17; push_cast at this; exact this
  have q17 : Real.sqrt ((N / 17 : ℕ) : ℝ) ≤ ((2427 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m19 : ((N / 19 : ℕ) : ℝ) ≤ (N : ℝ) / 19 := by
    have := floor_le N 19; push_cast at this; exact this
  have q19 : Real.sqrt ((N / 19 : ℕ) : ℝ) ≤ ((287 : ℝ) / 1250) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m20 : ((N / 20 : ℕ) : ℝ) ≤ (N : ℝ) / 20 := by
    have := floor_le N 20; push_cast at this; exact this
  have q20 : Real.sqrt ((N / 20 : ℕ) : ℝ) ≤ ((1119 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m23 : ((N / 23 : ℕ) : ℝ) ≤ (N : ℝ) / 23 := by
    have := floor_le N 23; push_cast at this; exact this
  have q23 : Real.sqrt ((N / 23 : ℕ) : ℝ) ≤ ((2087 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m24 : ((N / 24 : ℕ) : ℝ) ≤ (N : ℝ) / 24 := by
    have := floor_le N 24; push_cast at this; exact this
  have q24 : Real.sqrt ((N / 24 : ℕ) : ℝ) ≤ ((2043 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m29 : ((N / 29 : ℕ) : ℝ) ≤ (N : ℝ) / 29 := by
    have := floor_le N 29; push_cast at this; exact this
  have q29 : Real.sqrt ((N / 29 : ℕ) : ℝ) ≤ ((929 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m40 : ((N / 40 : ℕ) : ℝ) ≤ (N : ℝ) / 40 := by
    have := floor_le N 40; push_cast at this; exact this
  have q40 : Real.sqrt ((N / 40 : ℕ) : ℝ) ≤ ((1583 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have g6 : (N : ℝ) / 6 - 1 < ((N / 6 : ℕ) : ℝ) := by
    have := cast_div_gt N 6; push_cast at this; exact this
  have l6 : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 6)
  have g14 : (N : ℝ) / 14 - 1 < ((N / 14 : ℕ) : ℝ) := by
    have := cast_div_gt N 14; push_cast at this; exact this
  have l14 : Real.log ((N / 14 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 14)
  have g15 : (N : ℝ) / 15 - 1 < ((N / 15 : ℕ) : ℝ) := by
    have := cast_div_gt N 15; push_cast at this; exact this
  have l15 : Real.log ((N / 15 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 15)
  have g20 : (N : ℝ) / 20 - 1 < ((N / 20 : ℕ) : ℝ) := by
    have := cast_div_gt N 20; push_cast at this; exact this
  have l20 : Real.log ((N / 20 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 20)
  have g24 : (N : ℝ) / 24 - 1 < ((N / 24 : ℕ) : ℝ) := by
    have := cast_div_gt N 24; push_cast at this; exact this
  have l24 : Real.log ((N / 24 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 24)
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  push_cast at hs hc hK ⊢
  linarith

set_option maxHeartbeats 8000000 in
theorem S_le_U1_7 (N : ℕ) : S N ≤ ((106253 : ℝ) / 100000) * N + 150 * Real.sqrt N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := upper_struct WU7 RU7 WU7_pos0 RU7_ok ptU7 N
  simp only [SR, RU7, Nat.div_one, Nat.cast_one, one_mul, add_zero] at hs
  have hc := (CW_bounds WU7 420 (by norm_num) WU7_dvd WU7_pos WU7_mean N hN).2
  rw [absW_WU7] at hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK := mul_le_mul_of_nonneg_right KW_WU7_le hN0
  have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
  have i13 := S_ge_L1_7 (N / 13)
  have u15 := S_le_U0_7 (N / 15)
  have i29 := S_ge_L1_7 (N / 29)
  have u35 := S_le_U0_7 (N / 35)
  have i31 := S_ge_L1_7 (N / 31)
  have u36 := S_le_U0_7 (N / 36)
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := floor_le N 6; push_cast at this; exact this
  have q6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ ((1021 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m13 : ((N / 13 : ℕ) : ℝ) ≤ (N : ℝ) / 13 := by
    have := floor_le N 13; push_cast at this; exact this
  have q13 : Real.sqrt ((N / 13 : ℕ) : ℝ) ≤ ((111 : ℝ) / 400) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m15 : ((N / 15 : ℕ) : ℝ) ≤ (N : ℝ) / 15 := by
    have := floor_le N 15; push_cast at this; exact this
  have q15 : Real.sqrt ((N / 15 : ℕ) : ℝ) ≤ ((2583 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m29 : ((N / 29 : ℕ) : ℝ) ≤ (N : ℝ) / 29 := by
    have := floor_le N 29; push_cast at this; exact this
  have q29 : Real.sqrt ((N / 29 : ℕ) : ℝ) ≤ ((929 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m31 : ((N / 31 : ℕ) : ℝ) ≤ (N : ℝ) / 31 := by
    have := floor_le N 31; push_cast at this; exact this
  have q31 : Real.sqrt ((N / 31 : ℕ) : ℝ) ≤ ((899 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m35 : ((N / 35 : ℕ) : ℝ) ≤ (N : ℝ) / 35 := by
    have := floor_le N 35; push_cast at this; exact this
  have q35 : Real.sqrt ((N / 35 : ℕ) : ℝ) ≤ ((423 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m36 : ((N / 36 : ℕ) : ℝ) ≤ (N : ℝ) / 36 := by
    have := floor_le N 36; push_cast at this; exact this
  have q36 : Real.sqrt ((N / 36 : ℕ) : ℝ) ≤ ((417 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have g13 : (N : ℝ) / 13 - 1 < ((N / 13 : ℕ) : ℝ) := by
    have := cast_div_gt N 13; push_cast at this; exact this
  have l13 : Real.log ((N / 13 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 13)
  have g29 : (N : ℝ) / 29 - 1 < ((N / 29 : ℕ) : ℝ) := by
    have := cast_div_gt N 29; push_cast at this; exact this
  have l29 : Real.log ((N / 29 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 29)
  have g31 : (N : ℝ) / 31 - 1 < ((N / 31 : ℕ) : ℝ) := by
    have := cast_div_gt N 31; push_cast at this; exact this
  have l31 : Real.log ((N / 31 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 31)
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  push_cast at hs hc hK ⊢
  linarith

end A357741Chebyshev

namespace A357741Sieve

/-! ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

/-- The number of set bits of `B` at positions `a, ..., a + len - 1`. -/
def segCount (B a len : ℕ) : ℕ := dsum 1 len ((B >>> a) % 2^len)

theorem segCount_eq (B a len : ℕ) :
    segCount B a len = Nat.count (fun i => B.testBit (a + i) = true) len := by
  rw [segCount, dsum_one_eq_count, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true (Finset.mem_range.mp hi), Bool.true_and]

/-! ## Certified tables of prime counts -/

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/-- The prime bitmask of `[0, 1031)`, sieved by `2, ..., 32`. -/
def smallSieve : ℕ := sieveW 0 1031 (List.range' 2 31)

theorem testBit_smallSieve {i : ℕ} (hi : i < 1031) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 31, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 1031 → p ∈ List.range' 2 31 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 31, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 1031) _ hall h2, zero_add]


/-- The primes below `1031`. -/
def ds : List ℕ := (List.range 1031).filter (fun p => smallSieve.testBit p)

theorem ds_eq : ds = (List.range 1031).filter (fun p => smallSieve.testBit p) := rfl

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 1031 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `1031 ^ 2`. -/
def NMax : ℕ := 1031 * 1031

theorem testBit_sieveW_ds {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < NMax) _ hall h2]

end A357741Sieve

end

section

namespace A357741Cited

open OMA.S_oeis_a357741

/-- With the factors sorted, the first factor is the least prime divisor. -/
private theorem first_le_of_prime_dvd_product {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≤ q)
    (h : r ∣ p * q) : p ≤ r := by
  rcases hr.dvd_mul.mp h with h | h
  · rcases (Nat.dvd_prime hp).mp h with e | e
    · exact (hr.ne_one e).elim
    · omega
  · rcases (Nat.dvd_prime hq).mp h with e | e
    · exact (hr.ne_one e).elim
    · omega

/-- Count each semiprime at most `x` once, using its ordered pair of prime factors. -/
theorem semiprimeIndex_eq_prime_pair_sum (x : ℕ) :
    semiprimeIndex x =
      ∑ p ∈ (Finset.Icc 2 x.sqrt).filter Nat.Prime,
        ((Finset.Icc p (x / p)).filter Nat.Prime).card := by
  classical
  let P := (Finset.Icc 2 x.sqrt).filter Nat.Prime
  let Q := fun p => (Finset.Icc p (x / p)).filter Nat.Prime
  let pairs : Finset (Σ _ : ℕ, ℕ) := P.sigma Q
  let value : (Σ _ : ℕ, ℕ) → ℕ := fun t => t.1 * t.2
  have mem_pairs (p q : ℕ) : (⟨p, q⟩ : Σ _ : ℕ, ℕ) ∈ pairs ↔
      p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q ≤ x := by
    simp only [pairs, P, Q, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hp⟩, ⟨⟨hpq, hqmax⟩, hq⟩⟩
      exact ⟨hp, hq, hpq, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hqmax⟩
    · rintro ⟨hp, hq, hpq, hmax⟩
      exact ⟨⟨⟨hp.two_le, Nat.le_sqrt.mpr ((Nat.mul_le_mul_left p hpq).trans hmax)⟩, hp⟩,
        ⟨⟨hpq, (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hmax)⟩, hq⟩⟩
  have image_eq : {n : ℕ | n ≤ x ∧ IsSemiprime n} = ↑(pairs.image value) := by
    ext n
    change (n ≤ x ∧ IsSemiprime n) ↔ n ∈ pairs.image value
    constructor
    · rintro ⟨hn, p, q, hp, hq, rfl⟩
      rcases le_total p q with h | h
      · exact Finset.mem_image.mpr ⟨⟨p,q⟩, (mem_pairs p q).mpr ⟨hp,hq,h,hn⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨q,p⟩,
          (mem_pairs q p).mpr ⟨hq,hp,h,by simpa [mul_comm] using hn⟩, Nat.mul_comm q p⟩
    · intro hn
      obtain ⟨⟨p,q⟩, hmem, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hp,hq,_,hmax⟩ := (mem_pairs p q).mp hmem
      exact ⟨hmax,p,q,hp,hq,rfl⟩
  have inj : Set.InjOn value ↑pairs := by
    rintro ⟨p,q⟩ hx ⟨r,s⟩ hy heq
    obtain ⟨hp,hq,hpq,_⟩ := (mem_pairs p q).mp hx
    obtain ⟨hr,hs,hrs,_⟩ := (mem_pairs r s).mp hy
    change p * q = r * s at heq
    have hpr : p = r := le_antisymm
      (first_le_of_prime_dvd_product hp hq hr hpq (heq ▸ dvd_mul_right r s))
      (first_le_of_prime_dvd_product hr hs hp hrs (heq ▸ dvd_mul_right p q))
    subst r
    obtain rfl := Nat.mul_left_cancel hp.pos heq
    rfl
  rw [semiprimeIndex, image_eq, Set.ncard_coe_finset, Finset.card_image_iff.mpr inj]
  exact Finset.card_sigma P Q

end A357741Cited

end

section

open Finset
open scoped Chebyshev

namespace A357741Rank

/-- Prefix dominance against every nonnegative decreasing weight. -/
theorem prefix_compare (f g w : ℕ → ℝ) (n : ℕ)
    (h : ∀ i ≤ n, ∑ j ∈ range i, f j ≤ ∑ j ∈ range i, g j)
    (hw : ∀ i < n, 0 ≤ w i)
    (hd : ∀ i, i+1 < n → w (i+1) ≤ w i) :
    ∑ i ∈ range n, f i * w i ≤ ∑ i ∈ range n, g i * w i := by
  obtain rfl | n := n
  · simp
  have hb (a : ℕ → ℝ) :
      ∑ i ∈ range (n+1), a i * w i =
        w n * (∑ i ∈ range (n+1), a i) -
          ∑ i ∈ range n, (w (i+1)-w i) * (∑ j ∈ range (i+1), a j) := by
    simpa only [smul_eq_mul, Nat.add_sub_cancel, mul_comm (w _) (a _)] using
      (Finset.sum_range_by_parts w a (n+1))
  rw [hb, hb]
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_left (h _ le_rfl) (hw _ (Nat.lt_succ_self _))
  · apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    exact mul_le_mul_of_nonpos_left (h _ (by omega)) (sub_nonpos.mpr (hd i (by omega)))

/-- Distribution function of a finite collection of atoms. -/
noncomputable def cdf {α : Type*} (s : Finset α) (p : α → ℕ) (w : α → ℝ) (x : ℕ) : ℝ :=
  ∑ i ∈ s, if p i ≤ x then w i else 0

/-- Weighted count of ordered atom pairs with bounded product. -/
noncomputable def pairMass {α β : Type*} (s : Finset α) (p : α → ℕ) (w : α → ℝ)
    (t : Finset β) (q : β → ℕ) (v : β → ℝ) (x : ℕ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, if p i * q j ≤ x then w i * v j else 0

theorem pairMass_comm {α β : Type*} (s : Finset α) (p : α → ℕ) (w : α → ℝ)
    (t : Finset β) (q : β → ℕ) (v : β → ℝ) (x : ℕ) :
    pairMass s p w t q v x = pairMass t q v s p w x := by
  unfold pairMass
  rw [sum_comm]
  simp only [mul_comm (p _) (q _), mul_comm (w _) (v _)]

theorem pairMass_cdf {α β : Type*} (s : Finset α) (p : α → ℕ) (w : α → ℝ)
    (t : Finset β) (q : β → ℕ) (v : β → ℝ) (x : ℕ) (hp : ∀ i ∈ s, 0 < p i) :
    pairMass s p w t q v x = ∑ i ∈ s, w i * cdf t q v (x / p i) := by
  apply sum_congr rfl
  intro i hi
  unfold cdf
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have e : p i * q j ≤ x ↔ q j ≤ x / p i := by
    rw [Nat.mul_comm, Nat.le_div_iff_mul_le (hp i hi)]
  simp only [e]
  split_ifs <;> simp

theorem pairMass_compare {α β : Type*} (s : Finset α) (p : α → ℕ) (w : α → ℝ)
    (t : Finset β) (q : β → ℕ) (v : β → ℝ) (x C : ℕ)
    (hp : ∀ i ∈ s, 2 ≤ p i) (hq : ∀ j ∈ t, 2 ≤ q j)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ j ∈ t, 0 ≤ v j)
    (hC : x / 2 ≤ C) (h : ∀ y ≤ C, cdf s p w y ≤ cdf t q v y) :
    pairMass s p w s p w x ≤ pairMass t q v t q v x := by
  have key (n : ℕ) (hn : 2 ≤ n) : x / n ≤ C :=
    (Nat.div_le_div_left hn (by decide : 0 < (2 : ℕ))).trans hC
  calc
    _ ≤ pairMass s p w t q v x := by
      rw [pairMass_cdf _ _ _ _ _ _ _ (fun i hi => by have := hp i hi; omega),
        pairMass_cdf _ _ _ _ _ _ _ (fun i hi => by have := hp i hi; omega)]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h _ (key _ (hp i hi))) (hw i hi)
    _ = pairMass t q v s p w x := pairMass_comm ..
    _ ≤ _ := by
      rw [pairMass_cdf _ _ _ _ _ _ _ (fun i hi => by have := hq i hi; omega),
        pairMass_cdf _ _ _ _ _ _ _ (fun i hi => by have := hq i hi; omega)]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h _ (key _ (hq i hi))) (hv i hi)

def limit : ℕ := 50000000000000000

noncomputable def rank (x : ℕ) := OMA.S_oeis_a357741.semiprimeIndex x

/-- The project reduction counts exactly the ordered-by-size pairs of primes. -/
theorem rank_pair (x C : ℕ) (hx : x ≤ 2 * C) :
    rank x = ((Nat.primesLE C ×ˢ Nat.primesLE C).filter
      (fun z => z.1 ≤ z.2 ∧ z.1 * z.2 ≤ x)).card := by
  rw [rank, A357741Cited.semiprimeIndex_eq_prime_pair_sum]
  let P := (Icc 2 x.sqrt).filter Nat.Prime
  let Q := fun p => (Icc p (x / p)).filter Nat.Prime
  change (∑ p ∈ P, (Q p).card) = _
  rw [← card_sigma]
  apply card_bij (fun z _ => (z.1, z.2))
  · rintro ⟨p,q⟩ h
    simp only [mem_sigma, P, Q, mem_filter, mem_Icc] at h
    have hp := h.1.2
    have hq := h.2.2
    have hprod : p*q ≤ x := by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).1 h.2.1.2
    have hx2 := Nat.mul_le_mul_right q hp.two_le
    have hy2 := Nat.mul_le_mul_left p hq.two_le
    simp only [mem_filter, mem_product, Nat.mem_primesLE]
    exact ⟨⟨⟨by omega, hp⟩, ⟨by omega, hq⟩⟩, h.2.1.1, by simpa [Nat.mul_comm] using hprod⟩
  · rintro ⟨p,q⟩ _ ⟨r,s⟩ _ e
    cases e
    rfl
  · rintro ⟨p,q⟩ h
    simp only [mem_filter, mem_product, Nat.mem_primesLE] at h
    obtain ⟨⟨⟨_,hp⟩,⟨_,hq⟩⟩, hpq, hx⟩ := h
    exact ⟨⟨p,q⟩, mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, Nat.le_sqrt.mpr
        ((Nat.mul_le_mul_left p hpq).trans hx)⟩, hp⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hpq, (Nat.le_div_iff_mul_le hp.pos).mpr
          (by simpa [Nat.mul_comm] using hx)⟩, hq⟩⟩, rfl⟩

theorem rank_mono : Monotone rank := by
  intro x y h
  unfold rank OMA.S_oeis_a357741.semiprimeIndex
  exact Set.ncard_le_ncard (fun _ hz => ⟨hz.1.trans h, hz.2⟩)
    ((Set.finite_le_nat y).subset fun _ hz => hz.1)

/-- Counting both orientations counts the diagonal only once. -/
theorem double_rank (x C : ℕ) (hx : x ≤ 2 * C) :
    2 * (rank x : ℝ) = pairMass (Nat.primesLE C) id (fun _ => 1)
      (Nat.primesLE C) id (fun _ => 1) x + cdf (Nat.primesLE C) id (fun _ => 1) x.sqrt := by
  let s := Nat.primesLE C
  let A := (s ×ˢ s).filter fun z => z.1 * z.2 ≤ x
  let L := A.filter fun z => z.1 ≤ z.2
  let R := A.filter fun z => z.2 ≤ z.1
  let D := A.filter fun z => z.1 = z.2
  have hrank : rank x = L.card := by
    rw [rank_pair x C hx]
    congr 1
    ext z
    simp only [L, A, mem_filter]
    tauto
  have hLR : L.card = R.card := by
    apply card_bij (fun z _ => z.swap)
    · intro z hz
      simpa only [L, R, A, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap,
        Nat.mul_comm z.1 z.2, and_left_comm, and_comm, and_assoc] using hz
    · intro z _ w _ h
      exact Prod.swap_injective h
    · intro z hz
      refine ⟨z.swap, ?_, Prod.swap_swap _⟩
      simpa only [L, R, A, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap,
        Nat.mul_comm z.1 z.2, and_left_comm, and_comm, and_assoc] using hz
  have hU : L ∪ R = A := by
    ext z
    simp only [L, R, mem_union, mem_filter]
    have := le_total z.1 z.2
    tauto
  have hI : L ∩ R = D := by
    ext z
    simp only [L, R, D, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨hz, h₁⟩, -, h₂⟩
      exact ⟨hz, le_antisymm h₁ h₂⟩
    · rintro ⟨hz, h⟩
      exact ⟨⟨hz, h.le⟩, hz, h.ge⟩
  have hA : (A.card : ℝ) = pairMass s id (fun _ => 1) s id (fun _ => 1) x := by
    rw [card_filter, Nat.cast_sum, sum_product]
    simp [pairMass]
  have hD : D.card = (s.filter (· ≤ x.sqrt)).card := by
    symm
    apply card_bij (fun p _ => (p,p))
    · intro p h
      simp only [mem_filter, D, A, mem_product, and_self, true_and, and_true] at h ⊢
      exact ⟨h.1, Nat.le_sqrt.mp h.2⟩
    · intro p _ q _ h
      exact congrArg Prod.fst h
    · rintro ⟨p,q⟩ h
      simp only [mem_filter, D, A, mem_product] at h
      obtain ⟨⟨h₁, hpq⟩, h⟩ := h
      subst q
      exact ⟨p, mem_filter.mpr ⟨h₁.1, Nat.le_sqrt.mpr hpq⟩, rfl⟩
  have hc := card_union_add_card_inter L R
  rw [hU, hI, ← hLR, ← hrank] at hc
  have he : (A.card : ℝ) + (D.card : ℝ) = (rank x : ℝ) + (rank x : ℝ) := by
    exact_mod_cast hc
  rw [hA, hD] at he
  simpa only [two_mul, cdf, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    id_eq] using he.symm

theorem primes_cdf {x C : ℕ} (hx : x ≤ C) :
    cdf (Nat.primesLE C) id (fun _ => 1) x = x.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  simp only [cdf, id_eq, ← Nat.cast_one (R := ℝ), ← Nat.cast_zero (R := ℝ), ← Nat.cast_ite, ← Nat.cast_sum,
    ← card_filter]
  congr 2
  ext p
  simp only [mem_filter, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hx, h.2⟩, h.1⟩⟩

end A357741Rank

end

section

open Finset Real
open scoped Chebyshev

namespace A357741Log

def scale : ℕ := 1000000

def logTerm (n d j : ℕ) : ℕ :=
  2 * scale * (n - d) ^ (2*j+1) / ((2*j+1) * (n+d) ^ (2*j+1))

def mantLog (n d : ℕ) : ℕ := ((List.range 6).map (logTerm n d)).sum

def logLow (n : ℕ) : ℕ := n.log2 * 693147 + mantLog n (2 ^ n.log2)
def logHigh (n : ℕ) : ℕ := n.log2 * 693148 + mantLog n (2 ^ n.log2) + 8

theorem cast_div_bounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · exact (le_div_iff₀ hbr).2 (by exact_mod_cast Nat.div_mul_le_self a b)
  · apply (div_le_iff₀ hbr).2
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul]
    exact_mod_cast (Nat.lt_mul_div_succ a hb).le.trans_eq (Nat.mul_comm _ _)

theorem log_est {n : ℕ} (hn : 0 < n) :
    (logLow n : ℝ) ≤ (scale : ℝ) * log n ∧ (scale : ℝ) * log n ≤ logHigh n := by
  let k := n.log2
  let d : ℕ := 2 ^ k
  have hd : 0 < d := by dsimp [d]; positivity
  have hdn : d ≤ n := by
    dsimp [d,k]
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have hnd : n ≤ 2*d := by
    have hl := Nat.lt_log2_self (n := n)
    simpa [d,k,pow_succ'] using hl.le
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hdnr : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hndr : (n : ℝ) ≤ 2*d := by exact_mod_cast hnd
  let z : ℝ := ((n : ℝ) - d) / (n+d)
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hdnr) (by positivity)
  have hz3 : z ≤ 1/3 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+d)).2
    linarith
  have hz1 : z < 1 := by linarith
  have hratio : (1 + z) / (1 - z) = (n : ℝ) / d := by
    dsimp [z]
    have he : (n : ℝ) + d ≠ 0 := by positivity
    field_simp [hdr.ne']
    ring
  have hlo := Real.sum_range_le_log_div hz0 hz1 6
  have hhi := Real.log_div_le_sum_range_add hz0 hz1 6
  rw [hratio] at hlo hhi
  have herr : z ^ (2*6+1) / (1 - z ^ 2) ≤ (1 : ℝ) / 1000000 := by
    have hden : 0 < 1 - z^2 := by nlinarith [sq_nonneg z]
    apply (div_le_iff₀ hden).2
    have hpow : z^13 ≤ (1/3 : ℝ)^13 := pow_le_pow_left₀ hz0 hz3 13
    have hpow₂ : z^2 ≤ (1/3 : ℝ)^2 := pow_le_pow_left₀ hz0 hz3 2
    norm_num at hpow hpow₂ ⊢
    linarith
  have hterms (j : ℕ) :
      (logTerm n d j : ℝ) ≤ 2 * scale * (z ^ (2*j+1) / (2*j+1)) ∧
      2 * scale * (z ^ (2*j+1) / (2*j+1)) ≤ (logTerm n d j : ℝ) + 1 := by
    unfold logTerm
    have hp : (0 : ℕ) < (2*j+1)*(n+d)^(2*j+1) := by positivity
    have h := cast_div_bounds (2*scale*(n-d)^(2*j+1)) _ hp
    push_cast [Nat.cast_sub hdn] at h
    have he : 2 * (scale : ℝ) * z ^ (2*j+1) / (2*j+1) =
        2 * scale * ((n : ℝ)-d)^(2*j+1) / ((2*j+1)*((n : ℝ)+d)^(2*j+1)) := by
      dsimp [z]
      rw [div_pow]
      field_simp
    rw [← he] at h
    simpa [mul_div_assoc] using h
  have hm : (mantLog n d : ℝ) = ∑ j ∈ range 6, (logTerm n d j : ℝ) := by
    rw [mantLog, Nat.cast_list_sum, List.map_map]
    exact (List.sum_toFinset _ (List.nodup_range (n := 6))).symm.trans (by change ∑ x ∈ (Multiset.range 6).toFinset, _ = _; rw [Multiset.toFinset_range]; rfl)
  have ht1 : (mantLog n d : ℝ) ≤ 2 * scale * ∑ j ∈ range 6, z^(2*j+1)/(2*j+1) := by
    rw [hm, mul_sum]
    exact sum_le_sum fun j _ => (hterms j).1
  have ht2 : 2 * scale * ∑ j ∈ range 6, z^(2*j+1)/(2*j+1) ≤ (mantLog n d : ℝ)+6 := by
    rw [hm, mul_sum, ← show (∑ _j ∈ range 6, (1:ℝ)) = 6 by simp, ← sum_add_distrib]
    exact sum_le_sum fun j _ => (hterms j).2
  have he : log (n : ℝ) = (k : ℝ) * log 2 + log ((n : ℝ)/d) := by
    rw [Real.log_div hnr.ne' hdr.ne']
    have H : log (d : ℝ) = (k : ℝ) * log 2 := by
      simp [d, Real.log_pow]
    linarith
  have hku : (k : ℝ) * (scale * log 2) ≤ (k : ℝ) * 693148 := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h := Real.log_two_lt_d9
    norm_num [scale] at h ⊢
    linarith
  have hkl : (k : ℝ) * 693147 ≤ (k : ℝ) * (scale * log 2) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h := Real.log_two_gt_d9
    norm_num [scale] at h ⊢
    linarith
  unfold logLow logHigh
  push_cast
  change (k : ℝ) * 693147 + mantLog n d ≤ (scale : ℝ) * log n ∧ _
  rw [he]
  norm_num [scale] at *
  constructor <;> linarith

theorem logLow_pos {n : ℕ} (hn : 2 ≤ n) : 0 < logLow n := by
  have h := Nat.lt_log2_self (n := n)
  have hk : 0 < n.log2 := by
    by_contra! h'
    have e : n.log2 = 0 := by omega
    simpa [e, Nat.not_lt_of_ge hn] using h
  unfold logLow
  positivity

def θUp (n : ℕ) : ℕ :=
  min (1062530*n+150000000*(n.sqrt+1)) (1066450*n+37000000*(n.sqrt+1))

def θDown (n : ℕ) : ℕ := 935920*n - (66000000+2*logHigh n)*(n.sqrt+1)

theorem sqrt_up (n : ℕ) : √(n : ℝ) ≤ (n.sqrt : ℝ)+1 := by
  have hs : (n : ℝ) < ((n.sqrt : ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

theorem theta_up (n : ℕ) : (scale : ℝ) * Chebyshev.theta (n : ℝ) ≤ θUp n := by
  have h := Chebyshev.theta_le_psi (n : ℝ)
  rw [A357741Chebyshev.psi_nat] at h
  have h₁ := A357741Chebyshev.S_le_U1_7 n
  have h₂ := A357741Chebyshev.S_le_U0_7 n
  have hs := sqrt_up n
  unfold θUp
  rw [Nat.cast_min]
  apply le_min <;> push_cast <;> norm_num [scale] <;> linarith

theorem theta_down (n : ℕ) (hn : 0 < n) : (θDown n : ℝ) ≤ (scale : ℝ) * Chebyshev.theta (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Chebyshev.psi_sub_theta_le hn'
  rw [A357741Chebyshev.psi_nat] at h
  have h₁ := A357741Chebyshev.S_ge_L1_7 n
  have h₂ := sqrt_up n
  have h₃ := (log_est hn).2
  have ht := Chebyshev.theta_nonneg (n : ℝ)
  unfold θDown
  by_cases hh : (66000000+2*logHigh n)*(n.sqrt+1) ≤ 935920*n
  · rw [Nat.cast_sub hh]
    push_cast
    have ha : (0 : ℝ) ≤ 66000000 + 2*(logHigh n : ℝ) := by positivity
    have hb := mul_le_mul_of_nonneg_left h₂ ha
    have hd := mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg (n : ℝ))
    norm_num [scale] at *
    linarith
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hh), Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) ht

end A357741Log

end

section

open Finset
open scoped Chebyshev
open A357741Log

namespace A357741Grid

/-- The primes strictly above `a` and at most `b`. -/
def window (a b : ℕ) : Finset ℕ := (Nat.primesLE b).filter (a < ·)

theorem window_union {a b : ℕ} (h : a ≤ b) : Nat.primesLE a ∪ window a b = Nat.primesLE b := by
  ext p
  simp only [mem_union, window, mem_filter, Nat.mem_primesLE]
  constructor
  · rintro (⟨ha, hp⟩ | ⟨hb, _⟩)
    · exact ⟨ha.trans h, hp⟩
    · exact hb
  · intro hb
    by_cases ha : p ≤ a
    · exact Or.inl ⟨ha, hb.2⟩
    · exact Or.inr ⟨hb, by omega⟩

theorem window_disjoint (a b : ℕ) : Disjoint (Nat.primesLE a) (window a b) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  simp only [window, mem_filter, Nat.mem_primesLE] at hp hq
  omega

theorem window_card {a b : ℕ} (h : a ≤ b) :
    a.primeCounting + (window a b).card = b.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    ← card_union_of_disjoint (window_disjoint ..), window_union h]

theorem window_theta {a b : ℕ} (h : a ≤ b) :
    Chebyshev.theta (a : ℝ) + ∑ p ∈ window a b, Real.log p = Chebyshev.theta (b : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_union (window_disjoint ..), window_union h]

noncomputable def logMass (a b : ℕ) : ℝ :=
  ∑ p ∈ window a b, (scale : ℝ) * Real.log p

theorem logMass_bounds {a b : ℕ} (ha : 1 ≤ a) :
    ((window a b).card : ℝ) * logLow (a+1) ≤ logMass a b ∧
      logMass a b ≤ ((window a b).card : ℝ) * logHigh b := by
  constructor
  · rw [← nsmul_eq_mul, ← sum_const, logMass]
    apply sum_le_sum
    intro p hp
    have hb := (mem_filter.mp hp).2
    exact (log_est (by omega : 0 < a+1)).1.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by exact_mod_cast hb)) (Nat.cast_nonneg _))
  · rw [← nsmul_eq_mul, ← sum_const, logMass]
    apply sum_le_sum
    intro p hp
    have h := (Nat.mem_primesLE.mp (mem_filter.mp hp).1)
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast h.2.pos)
      (by exact_mod_cast h.1)) (Nat.cast_nonneg _)).trans (log_est (h.2.pos.trans_le h.1)).2

theorem div_logMass {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    logMass a b * (1 / ((scale : ℝ)*Real.log b)) ≤ (window a b).card ∧
      ((window a b).card : ℝ) ≤ logMass a b * (1 / ((scale : ℝ)*Real.log (a+1))) := by
  have hpos (p : ℕ) (h : 2 ≤ p) : (0 : ℝ) < (scale : ℝ) * Real.log p := by
    apply mul_pos (by norm_num [scale] : (0 : ℝ) < scale) (Real.log_pos _)
    exact_mod_cast (show 1 < p by omega)
  constructor
  · rw [mul_one_div]
    apply (div_le_iff₀ (hpos b (by omega))).2
    rw [← nsmul_eq_mul, ← sum_const, logMass]
    apply sum_le_sum
    intro p hp
    have h := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast h.2.pos)
      (by exact_mod_cast h.1)) (Nat.cast_nonneg _)
  · rw [mul_one_div]
    rw [← Nat.cast_one, ← Nat.cast_add]
    apply (le_div_iff₀ (hpos (a+1) (by omega))).2
    rw [← nsmul_eq_mul, ← sum_const, logMass]
    apply sum_le_sum
    intro p hp
    have h := (mem_filter.mp hp).2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast h)) (Nat.cast_nonneg _)

/-- `b` lists the consecutive cuts of a finite grid, beginning at one. -/
structure Grid where
  n : ℕ
  b : ℕ → ℕ
  base : b 0 = 1
  next : ∀ i < n, b i < b (i+1)

theorem Grid.mono (G : Grid) {i j : ℕ} (h : i ≤ j) (hj : j ≤ G.n) : G.b i ≤ G.b j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (ih (by omega)).trans (G.next j (by omega)).le

theorem Grid.strict (G : Grid) {i j : ℕ} (h : i < j) (hj : j ≤ G.n) : G.b i < G.b j :=
  (G.next i (by omega)).trans_le (G.mono h hj)

theorem Grid.pos (G : Grid) {i : ℕ} (hi : i ≤ G.n) : 1 ≤ G.b i := by
  rw [← G.base]
  exact G.mono (Nat.zero_le _) hi

theorem Grid.pi_prefix (G : Grid) {k : ℕ} (hk : k ≤ G.n) :
    (∑ i ∈ range k, ((window (G.b i) (G.b (i+1))).card : ℝ)) = (G.b k).primeCounting := by
  induction k with
  | zero => simp [G.base]
  | succ k ih =>
    rw [sum_range_succ, ih (by omega), ← Nat.cast_add, window_card (G.next k (by omega)).le]

theorem Grid.theta_prefix (G : Grid) {k : ℕ} (hk : k ≤ G.n) :
    (∑ i ∈ range k, logMass (G.b i) (G.b (i+1))) = (scale : ℝ)*Chebyshev.theta (G.b k : ℝ) := by
  induction k with
  | zero => simp [G.base, Chebyshev.theta_one]
  | succ k ih =>
    rw [sum_range_succ, ih (by omega), logMass, ← mul_sum, ← mul_add,
      window_theta (G.next k (by omega)).le]

/-- Integer cumulative bounds for log-weighted prime mass at the cuts. -/
structure ThetaTable (G : Grid) where
  lower : ℕ → ℕ
  upper : ℕ → ℕ
  zero : lower 0 = 0 ∧ upper 0 = 0
  step : ∀ i < G.n, lower i ≤ lower (i+1) ∧ upper i ≤ upper (i+1)
  sound : ∀ i ≤ G.n, (lower i : ℝ) ≤ (scale : ℝ)*Chebyshev.theta (G.b i : ℝ) ∧
    (scale : ℝ)*Chebyshev.theta (G.b i : ℝ) ≤ upper i

def lowMass (G : Grid) (T : ThetaTable G) (i : ℕ) : ℕ :=
  (T.lower (i+1) - T.lower i) * scale / logHigh (G.b (i+1))
def upMass (G : Grid) (T : ThetaTable G) (i : ℕ) : ℕ :=
  ((T.upper (i+1) - T.upper i) * scale + (logLow (G.b i+1)-1)) / logLow (G.b i+1)

theorem theta_delta_sum (G : Grid) (T : ThetaTable G) (k : ℕ) (hk : k ≤ G.n) :
    (∑ i ∈ range k, ((T.lower (i+1) - T.lower i : ℕ) : ℝ)) = T.lower k ∧
      (∑ i ∈ range k, ((T.upper (i+1) - T.upper i : ℕ) : ℝ)) = T.upper k := by
  induction k with
  | zero => simp [T.zero.1,T.zero.2]
  | succ k ih =>
    have h := ih (by omega)
    have h' := T.step k (by omega)
    simp only [sum_range_succ, h.1, h.2, Nat.cast_sub h'.1, Nat.cast_sub h'.2]
    constructor <;> ring

theorem ceilDiv_real (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / d ≤ (((a+(d-1))/d : ℕ) : ℝ) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_iff₀ hdr).2
  rw [← Nat.cast_mul]
  have := Nat.mod_add_div (a+(d-1)) d
  have := Nat.mod_lt (a+(d-1)) hd
  have hh : a ≤ d*((a+(d-1))/d) := by omega
  exact_mod_cast (show a ≤ (a+(d-1))/d*d from (Nat.mul_comm _ _).symm ▸ hh)

theorem lowMass_bound (G : Grid) (T : ThetaTable G) {i : ℕ} (hi : i < G.n) :
    (lowMass G T i : ℝ) ≤ (scale : ℝ) * ((T.lower (i+1)-T.lower i : ℕ) : ℝ) *
      (1 / ((scale : ℝ)*Real.log (G.b (i+1)))) := by
  have hb : 1 < G.b (i+1) := (G.pos (by omega : i ≤ G.n)).trans_lt (G.next i hi)
  have hb' : (1 : ℝ) < G.b (i+1) := by exact_mod_cast hb
  have hl := (log_est (show 0 < G.b (i+1) by omega)).2
  have hp : (0 : ℝ) < (scale : ℝ)*Real.log (G.b (i+1)) :=
    mul_pos (by norm_num [scale]) (Real.log_pos hb')
  have hp' : 0 < logHigh (G.b (i+1)) := by unfold logHigh; omega
  calc
    _ ≤ (((T.lower (i+1)-T.lower i)*scale : ℕ) : ℝ) / logHigh (G.b (i+1)) :=
      (cast_div_bounds _ _ hp').1
    _ ≤ _ := by
      rw [mul_one_div]
      push_cast
      rw [mul_comm _ (scale : ℝ)]
      gcongr

theorem upMass_bound (G : Grid) (T : ThetaTable G) {i : ℕ} (hi : i < G.n) :
    (scale : ℝ) * ((T.upper (i+1)-T.upper i : ℕ) : ℝ) *
     (1 / ((scale : ℝ)*Real.log (G.b i+1))) ≤ (upMass G T i : ℝ) := by
  have hb := G.pos (by omega : i ≤ G.n)
  have hl := (log_est (by omega : 0 < G.b i+1)).1
  have hp := logLow_pos (by omega : 2 ≤ G.b i+1)
  have hpr : (0 : ℝ) < logLow (G.b i+1) := by exact_mod_cast hp
  calc
    _ ≤ (((T.upper (i+1)-T.upper i)*scale : ℕ) : ℝ) / logLow (G.b i+1) := by
      rw [mul_one_div]
      push_cast
      rw [mul_comm _ (scale : ℝ)]
      gcongr
      simpa only [Nat.cast_add, Nat.cast_one] using hl
    _ ≤ _ := ceilDiv_real _ _ hp

/-- The mass at left ends bounds the prime count from above. Right ends give a lower bound. -/
theorem pi_prefix_bounds (G : Grid) (T : ThetaTable G) (k : ℕ) (hk : k ≤ G.n) :
    (∑ i ∈ range k, (lowMass G T i : ℝ)) ≤ (scale : ℝ)*(G.b k).primeCounting ∧
    (scale : ℝ)*(G.b k).primeCounting ≤ ∑ i ∈ range k, (upMass G T i : ℝ) := by
  let v (i : ℕ) := logMass (G.b i) (G.b (i+1))
  let w (e i : ℕ) := 1 / ((scale : ℝ) * Real.log (G.b (i+e) + (1-e : ℕ)))
  have acc (e : ℕ) (he : e ≤ 1) (i : ℕ) (hi : i < k) :
      2 ≤ G.b (i+e) + (1-e : ℕ) := by
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · simpa using Nat.add_le_add_right (G.pos (by omega : i ≤ G.n)) 1
    · simp only [Nat.sub_self, Nat.add_zero]
      exact (G.pos (by omega : i ≤ G.n)).trans_lt (G.next i (by omega))
  have hb (e : ℕ) (he : e ≤ 1) (i : ℕ) (hi : i < k) :
      (0 : ℝ) < (scale : ℝ)*Real.log (G.b (i+e) + (1-e : ℕ)) := by
    exact mul_pos (by norm_num [scale]) (Real.log_pos (by exact_mod_cast (show 1 < _ from acc e he i hi)))
  have hd (e : ℕ) (he : e ≤ 1) (i : ℕ) (hi : i+1 < k) : w e (i+1) ≤ w e i := by
    apply one_div_le_one_div_of_le (hb e he i (by omega))
    have hr : (0 : ℝ) < (G.b (i+e) : ℝ) + ((1-e : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < _ from (by decide : 0 < 2).trans_le (acc e he i (by omega)))
    apply mul_le_mul_of_nonneg_left (Real.log_le_log hr _) (Nat.cast_nonneg _)
    exact_mod_cast Nat.add_le_add_right (G.mono (by omega : i+e ≤ i+1+e) (by omega)) _
  have hL := A357741Rank.prefix_compare (fun i => ((T.lower (i+1)-T.lower i : ℕ) : ℝ)) v (w 1) k
    (fun j hj => by
      rw [(theta_delta_sum G T j (hj.trans hk)).1]
      change _ ≤ ∑ i ∈ range j, logMass (G.b i) (G.b (i+1))
      rw [Grid.theta_prefix G (hj.trans hk)]
      exact (T.sound j (hj.trans hk)).1)
    (fun i hi => div_nonneg zero_le_one (hb 1 (by decide) i hi).le) (hd 1 (by decide))
  have hU := A357741Rank.prefix_compare v (fun i => ((T.upper (i+1)-T.upper i : ℕ) : ℝ)) (w 0) k
    (fun j hj => by
      rw [(theta_delta_sum G T j (hj.trans hk)).2]
      change (∑ i ∈ range j, logMass (G.b i) (G.b (i+1))) ≤ _
      rw [Grid.theta_prefix G (hj.trans hk)]
      exact (T.sound j (hj.trans hk)).2)
    (fun i hi => div_nonneg zero_le_one (hb 0 (by decide) i hi).le) (hd 0 (by decide))
  simp only [w, v, Nat.sub_self, Nat.add_zero, Nat.sub_zero, Nat.cast_zero, Nat.cast_one, add_zero] at hL hU
  rw [← G.pi_prefix hk]
  constructor
  · calc
      _ ≤ (scale : ℝ) * ∑ i ∈ range k, ((T.lower (i+1)-T.lower i : ℕ) : ℝ)*
          (1/((scale : ℝ)*Real.log (G.b (i+1)))) := by
        rw [mul_sum]
        exact sum_le_sum fun i hi => by
          simpa only [mul_assoc] using lowMass_bound G T ((mem_range.mp hi).trans_le hk)
      _ ≤ (scale : ℝ) * ∑ i ∈ range k, v i * (1/((scale : ℝ)*Real.log (G.b (i+1)))) :=
        mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)
      _ ≤ _ := by
        gcongr _ * ?_
        exact sum_le_sum fun i hi => (div_logMass (G.pos (by have := mem_range.mp hi; omega))
          (G.next i ((mem_range.mp hi).trans_le hk))).1
  · calc
      _ ≤ (scale : ℝ) * ∑ i ∈ range k, v i * (1/((scale : ℝ)*Real.log ((G.b i : ℝ)+1))) := by
        gcongr _ * ?_
        exact sum_le_sum fun i hi => by simpa only [Nat.cast_add, Nat.cast_one] using (div_logMass
          (G.pos (by have := mem_range.mp hi; omega)) (G.next i ((mem_range.mp hi).trans_le hk))).2
      _ ≤ (scale : ℝ) * ∑ i ∈ range k, ((T.upper (i+1)-T.upper i : ℕ) : ℝ)*
          (1/((scale : ℝ)*Real.log ((G.b i : ℝ)+1))) := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun i hi => by
          simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using
            upMass_bound G T ((mem_range.mp hi).trans_le hk)

open A357741Rank

theorem cdf_eq_prefix (n k y : ℕ) (loc : ℕ → ℕ) (w : ℕ → ℝ) (hk : k ≤ n)
    (h : ∀ i < n, loc i ≤ y ↔ i < k) :
    cdf (range n) loc w y = ∑ i ∈ range k, w i := by
  rw [cdf, ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · intro hi
    exact (h i hi.1).mp hi.2
  · intro hi
    exact ⟨hi.trans_le hk, (h i (hi.trans_le hk)).mpr hi⟩

/-- Put `y` on a grid cut, or in one of the half-open cells. -/
theorem Grid.locate (G : Grid) {y : ℕ} (hy : 1 ≤ y) (hy' : y ≤ G.b G.n) :
    (∃ j ≤ G.n, y = G.b j) ∨ ∃ j < G.n, G.b j < y ∧ y < G.b (j+1) := by
  let P (j : ℕ) := y ≤ G.b j
  have h : ∃ j, P j := ⟨G.n, hy'⟩
  let k := Nat.find h
  have hk : k ≤ G.n := Nat.find_min' h hy'
  have hyp : y ≤ G.b k := Nat.find_spec h
  by_cases he : y = G.b k
  · exact Or.inl ⟨k, hk, he⟩
  · have hlt : y < G.b k := lt_of_le_of_ne hyp he
    obtain ⟨j,heq⟩ : ∃ j, k = j+1 := by
      cases hk' : k with
      | zero => rw [hk', G.base] at hlt; omega
      | succ j => exact ⟨j,rfl⟩
    exact Or.inr ⟨j, by omega, Nat.lt_of_not_ge (Nat.find_min h (show j < k by omega)), heq ▸ hlt⟩

theorem cdf_prime_bounds (G : Grid) (T : ThetaTable G) {y : ℕ} (hy : y ≤ G.b G.n) :
    cdf (range G.n) (fun i => G.b (i+1)) (fun i => (lowMass G T i : ℝ)) y ≤
        (scale : ℝ) * y.primeCounting ∧
      (scale : ℝ) * y.primeCounting ≤
        cdf (range G.n) (fun i => G.b i+1) (fun i => (upMass G T i : ℝ)) y := by
  by_cases hy0 : 1 ≤ y
  · rcases G.locate hy0 hy with ⟨j,hj,rfl⟩ | ⟨j,hj,hjl,hju⟩
    · have hL (i : ℕ) (hi : i < G.n) : G.b (i+1) ≤ G.b j ↔ i < j := by
        constructor
        · intro h
          by_contra! hh
          exact (not_le_of_gt (G.strict (by omega : j < i+1) (by omega))) h
        · intro h
          exact G.mono (by omega) hj
      have hU (i : ℕ) (hi : i < G.n) : G.b i+1 ≤ G.b j ↔ i < j := by
        constructor
        · intro h
          by_contra! hh
          have := G.mono hh hi.le
          omega
        · intro h
          exact G.strict h hj
      rw [cdf_eq_prefix _ _ _ _ _ hj hL, cdf_eq_prefix _ _ _ _ _ hj hU]
      exact pi_prefix_bounds G T j hj
    · have hL (i : ℕ) (hi : i < G.n) : G.b (i+1) ≤ y ↔ i < j := by
        constructor
        · intro h
          by_contra! hh
          have := G.mono (by omega : j+1 ≤ i+1) (by omega)
          omega
        · intro h
          have := G.mono (by omega : i+1 ≤ j) hj.le
          omega
      have hU (i : ℕ) (hi : i < G.n) : G.b i+1 ≤ y ↔ i < j+1 := by
        constructor
        · intro h
          by_contra! hh
          have := G.mono hh hi.le
          omega
        · intro h
          have := G.mono (by omega : i ≤ j) hj.le
          omega
      rw [cdf_eq_prefix _ _ _ _ _ hj.le hL, cdf_eq_prefix _ _ _ _ _ (by omega) hU]
      constructor
      · exact (pi_prefix_bounds G T j hj.le).1.trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast Nat.monotone_primeCounting hjl.le) (Nat.cast_nonneg _))
      · exact (mul_le_mul_of_nonneg_left
          (by exact_mod_cast Nat.monotone_primeCounting hju.le) (Nat.cast_nonneg _)).trans
            (pi_prefix_bounds G T (j+1) (by omega)).2
  · have e : y = 0 := by omega
    subst y
    have hl (i : ℕ) (hi : i < G.n) : G.b (i+1) ≤ 0 ↔ i < 0 := by
      have := G.pos (by omega : i+1 ≤ G.n)
      omega
    have hu (i : ℕ) (_hi : i < G.n) : G.b i+1 ≤ 0 ↔ i < 0 := by omega
    rw [cdf_eq_prefix _ _ _ _ _ (Nat.zero_le _) hl, cdf_eq_prefix _ _ _ _ _ (Nat.zero_le _) hu]
    simp

noncomputable def total (n : ℕ) (p : ℕ → ℕ) (w : ℕ → ℝ) (x : ℕ) : ℝ :=
  pairMass (range n) p w (range n) p w x + (scale : ℝ) * cdf (range n) p w x.sqrt

/-- Bracket twice the rank after rescaling both prime coordinates. -/
theorem rank_bounds (G : Grid) (T : ThetaTable G) {x C : ℕ}
    (hx : x ≤ 2*C) (hc : C ≤ G.b G.n) (hdiag : x.sqrt ≤ C) :
    total G.n (fun i => G.b (i+1)) (fun i => (lowMass G T i : ℝ)) x ≤
      2 * (scale : ℝ)^2 * rank x ∧
      2 * (scale : ℝ)^2 * rank x ≤
        total G.n (fun i => G.b i+1) (fun i => (upMass G T i : ℝ)) x := by
  let P := Nat.primesLE C
  let w : ℕ → ℝ := fun _ => (scale : ℝ)
  have hP (i : ℕ) (hi : i ∈ P) : 2 ≤ id i := (Nat.mem_primesLE.mp hi).2.two_le
  have hp0 (i : ℕ) (_ : i ∈ P) : 0 ≤ w i := Nat.cast_nonneg _
  have hL (i : ℕ) (hi : i ∈ range G.n) : 2 ≤ G.b (i+1) := by
    have h := mem_range.mp hi
    exact (G.pos h.le).trans_lt (G.next i h)
  have hU (i : ℕ) (hi : i ∈ range G.n) : 2 ≤ G.b i + 1 :=
    Nat.add_le_add_right (G.pos (mem_range.mp hi).le) 1
  have hhalf : x / 2 ≤ C := by omega
  have hp (y : ℕ) (hy : y ≤ C) : cdf P id w y = (scale : ℝ)*y.primeCounting := by
    rw [← A357741Rank.primes_cdf hy, cdf, cdf, mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [w]
    split_ifs <;> simp
  have hCL (y : ℕ) (hy : y ≤ C) : cdf (range G.n) (fun i => G.b (i+1))
      (fun i => (lowMass G T i : ℝ)) y ≤ cdf P id w y := by
    rw [hp y hy]
    exact (cdf_prime_bounds G T (hy.trans hc)).1
  have hCU (y : ℕ) (hy : y ≤ C) : cdf P id w y ≤ cdf (range G.n) (fun i => G.b i+1)
      (fun i => (upMass G T i : ℝ)) y := by
    rw [hp y hy]
    exact (cdf_prime_bounds G T (hy.trans hc)).2
  have hr : 2 * (scale : ℝ)^2 * rank x = pairMass P id w P id w x + (scale : ℝ) * cdf P id w x.sqrt := by
    have h₁ : pairMass P id w P id w x = (scale : ℝ)^2 *
        pairMass P id (fun _ => 1) P id (fun _ => 1) x := by
      unfold pairMass
      simp only [mul_sum]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      simp only [w, one_mul]
      split_ifs <;> ring
    have h₂ : cdf P id w x.sqrt = (scale : ℝ) * cdf P id (fun _ => 1) x.sqrt := by
      rw [hp _ hdiag, primes_cdf hdiag]
    rw [h₁, h₂]
    calc
      _ = (scale : ℝ)^2 * (2 * rank x) := by ring
      _ = _ := by rw [double_rank x C hx]; unfold P; ring
  rw [hr]
  constructor
  · exact add_le_add (pairMass_compare _ _ _ _ _ _ x C hL hP (fun _ _ => Nat.cast_nonneg _)
      hp0 hhalf hCL) (mul_le_mul_of_nonneg_left (hCL _ hdiag) (Nat.cast_nonneg _))
  · exact add_le_add (pairMass_compare _ _ _ _ _ _ x C hP hU hp0
      (fun _ _ => Nat.cast_nonneg _) hhalf hCU) (mul_le_mul_of_nonneg_left (hCU _ hdiag) (Nat.cast_nonneg _))

end A357741Grid

end

section

namespace A357741Data

def cuts : Array (ℕ × ℕ) := #[
  (7,0x80fdf3d78edd3970ddb3568cd93160bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c101),
  (8,0x807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241),
  (8,0xc0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281),
  (9,0x803fdfcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1),
  (9,0xb459ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45e2d158a44e25118843e1d0d8642e15098441e0d058240e0501),
  (10,0x82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a26819e6719a66196651926418e6318a62186611826017e5f17a5e1765d1725c16e5b16a),
  (10,0xc3708c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318ba2b8a22588a1f8721985a138420d),
  (11,0x94b2764ac8d90b1f63ac6d8cb17a2bc5089310a1dc3485b09a0fc1882302a01bfc7eafb9f3be07b2f4de6bc7782eeddabaf752e8dceb97722e2dc2b7f6f2dcdb6b676c2d6daab4f692d119fb3a66acc195b26642c718bb12),
  (11,0xe53c7388704df1bb3706d4d91af3586a4d31a3741677cd99872b64bc818d71561fc29826ffdf5bd7786ebdcdb876e6d7da5b37646c3d7dae95aeb1559aa151e9f535a5948e8d511a113fe7b4ed9cb3766accd98b2f65acad),
  (12,0xb24b10afcae9ad6ac3ab0a9da8aa77a64a52a40a2ea1ca0a9f89e69d59c49b39a299198096f95e94d93d92d91d90d8fd8ed8dd8cd8be8af8a089188287386485584683782981b80d7ff7f17e37d57c77b97ab79e79178477776a75d750743736),
  (13,0x8b4452625510b876c33e16309383ac16207701e800bf91f90fac7c83dd1eb0f3d7913c1ddd8ed175bba75d06e69727b8d9c3ae046f5b749b72da16c4b5c5ab2d41694b4499f6ce4666b2d993ec89639b17588ec3160db0197e2bdc5e3aec973ab885ba2d81698b38),
  (13,0xda56c675d1ab8d4469634539face5e6772df941c8a639f17588ec3160db0177e0bdade2aec1736b865b8ed75691b34d906c335f1ae5568eaf9555a97d4269c74bea4cd1d289f42ba03cf8e77f39c9bccd5a667311977cb3655728a934c92244f2078f3c71e34f187),
  (14,0xab8ea96a9269fda6c6966a46e8d1a21e83e9fd67ad9d9671e9b5e691992e606970657d94e64f692ce47190be3ee8eb636d8cb62ee8abe27188ce1f586e217b84fe103832208d814a0187f79fa57db1f337bedec37a31e557879de876c9d7d7521d13737dcab71ddc447045bdf6eb5b7b),
  (15,0x86ef0bf6142420c832b047a05440337f7efd31f6d3e687beef61de8c3caa7878ef3ddb1baf8751ae88dcdd395271d4e20dc0eb7b86ea6dbbdb4636296b8ed599a8334a6688ecfa59c5b32e65a4c9d990db1c162cec43985ab05d600cbebd7acaf045d5eb96d703adb45ac4b44165fac6e583caf395bfab31),
  (15,0xd481a603460e803ce8f9a332e9651ac8c78eb717ce246c329838f01a5f86bdb378b6ec1dcdab8656e2ed72da40b33b63eec2d57baae3759f6af05545a957504a9bd52e3a49b46e289250919fff3dba76f4e4f9b8334d26544c1d97272c2a54149fb92eb23c243647e98ecf1b9a33345e78ad313ae23743f2),
  (16,0xa76ba63ca50fa3e4a2bba194a06f9f4c9e2b9d0c9bef9ad499bb98a4978f967c956b945c934f9244913b90348f2f8e2c8d2a8c2a8b2c8a308936883d87468651855e846c837c828e81a180b67fcd7ee57dff7d1b7c387b577a78799a78be77e3770a7632755c748773b472e27212714370766faa6ee06e176d506c8a6bc56b02),
  (17,0x83ee417f60845024a803b3fa95f9aefb0c7ca2bde05eb80f4027923bc241ddb8ed2b75beba749d054e6857271b8d11c350e00f6f3cb7399b6aad9c76c1e35ad1aa5ed3ac6916342bd9e6acdbd662432b5992ccc7f96347314998782c25e607f2fe817c8abcec5dcaae90571deb7a05b29ad4216780b27a589b2bfd55d6cad79561faac1d53a2a89d),
  (17,0xcff9e74033427972bca24645ab1d258bbfc478e18a306c980a5bef5decdaf10d75dbb99adc252dbef6b5fb466598f6c767612eaf56d70c6b3735746aa6bd49b6a00f4da5a5a4523be8d35444aa0ff4feda7ae53b329c7b4dafa6915325a98174b81a57c529c293d34963a46f521698fae4754e369b194b8ba6c554a26b7116887bc43632174709be),
  (18,0xa3f328b26a1a2281f39f59a78e19d1926ff09ae12672098b125e709688e55de946864d6c924fa4518903e63ce28e34a34ca8c3262ccf8a37624f28843a1d318656e158c847120e0382922069480b9dff417ee85f8087d1d5f0e97b58de9e4799ade2f877e31dc2676319d56c74861ceca72e09c84071411c1ce6fa79bb746e13db5306c85daf036afd5a8ec697a5a2eb),
  (19,0x8140f00ac9fdb53f4307da06f978def683d7ca7a1a0f278de181bbc2f76aceebab1d3feba15a73586e50e1c6dcb8746701bedea0dba19b6dee6cf6ad861dadb23554c69e7ed24f5a1a333d5a66ef2cc68995eb32615640bcc6ac58a87b0f77613d2c11957f75af97b5e82abbae574b32e41d5bdbcb66a16a3e2cf595947eb14bd60142bb2a56c6aac52556332a78c54576a77c94c992947b),
  (19,0xcbcfb94bb723b963c0cc6177895fb0d2b60f42c08857e55af73f5e3babb213739aee1f0db96ab5e0d692d6cd3b5904ab0c635f0aab91ad6852abd035530aa58ad4179a6fdf4b9da928751bb7a24e3424f2800c4f7049dc033943a6e15cd3599952f307925ca0cb0ae9505727ede4ba948efd90d6f1fa023b2c46e3e8cc67178de2b24c4e6a88d330fb5a1b90c2f7a84fc30815a0c6cc1169),
  (20,0xa0b1d9f8e19e6c69d4cc9c2f39b13a99fa298e2a97cd196b9895a7e94983938a7927e99174a906c98f6668e6218d5f98c5ef8b6028a6328967e886e78776c8680d858ca849a383a9782ba781cd280e187ff797f0f47e2897d4397c6037b7e67a9e379bf978e2978072772d47654e757e174a8c73d507302c7231f7162a7094d6fc876efd86e3406d6bf6ca556be016b1c46a59d6998c68d91681ac675dc66a22),
  (20,0xfd67afb9b9f9d2cf80d3f64aef48bcf2cfdf1170ef615edaecebff4ea52de8a96e7030e55fae3bf3e221ce0873deef9dd5addbc8fda39fd8adcd7246d59ddd41a0d298fd11aacf9f0ce261ccafdcb3c3c9cb4c85cec6f12c587fc4215c2bd4c15bbbffcbbea02bd461bbee7ba994b9468b7f62b6a82b55c8b4134b2cc5b187bb0456af056adc7aac8c2ab52eaa1bea8e71a7b47a6840a555ba4299a2ff9a1d7a),
  (21,0xc7cdb63317b13eb1872a4c2320e068befdcdb7c2fabcbeb5db406e84f37183fb7728db12bed36b36724eb24c6d8845abf1d35d105ad4b4d60856ab61353444a86e2d39e329833149be9a3b3fd14562858eb407d59f1bbcefd6e73703377e89aa484cc5e261d412ec07964d6ca9e4650b672641292157c886224013b1dfee8dfbd467d062fe8715f7f89ffac48292203190e2ac8620242965210eb706959825c740b7e602132ff36f),
  (22,0x9d8a9e71b259b509668da6991e9e6022796f496578a194d2664f10d92b7ee46b6390a5123e79d8e99b6365b48c95c22e5a18a991a2675e88a3a21eae386b53e1702b84cdda0f72f82ed5607fe881139e00a517f4095f96637d7429f24197bae3deb36c79eebde4457783591dd6d476829dd6add74d5d1d006c732f15c977d718e51c30096ff371bca0c6e5e61b65806ccf0db02606b455daa0a769c13da404f6842999e15466c961983b165557d92761),
  (22,0xf8707fdab5bf4ed93ccc38f1775bbf03cee0da7b175ceab04fa418de75f2396ec3e419f789ef4e0e09f7d215ddb2f37081bda90c7640fcd779f357caed46e4b4bb26d16da73fc5ace77e334041cb8cd3286d0c8ac531cfffc5d63f11bc3c30a6b06a13c048b6fbae6bd90faf0e33bae312e63f0b83ededbc16b5a436d169bb312fec7377b08b0ebd2a1ae0c46b3411ab9686a97bfa929ae9fda3a6c59a965b4a46a2e8cfeba2174a83c409fccce7aaab),
  (23,0xc3e45f85016f047e55fe079be64cd7a1642eecf9dd2f8eb90cbd6f7986d9bcada91f8b3db1165290ec541358072faecebb5b22b6b158ed58eaba9e6ab5164669dffad327e7a521db47ec168b316d0d264a07f4f3eb7d278ea54e8da79bfe1135c5b267268cc5936979d312d13da55e274a349e935bc924a07e451a6c81f6c8f38f51c69da34caf4619308b33d7146e3624f0ac42180874b9d0cabf215884c237f4837f7505216e068ea405c257fce96fdcd19f8009be8db1),
  (24,0x9a7597995d289846b697323d961fba950f2a94008992f3d391e90590e01b8fd9128ed3e78dd0968ccf1c8bcf758ad19e89d59488db5487e2da86ec2385f72c8503f28412728322a882349281482c805d737f74647e8cfc7da7387cc3167be0927affa97a205879429d786674778bdb76b2cf75db4d7505527430dc735de8728c7371bc7a70edfb7020f26f555e6e8b3b6dc2876cfb406c35636b70ed6aaddb69ec2c692bdc686ce967af5166f311663827657e9164c64b640f546359a962a548),
  (24,0xf39489f1da4bf02330ee6f32ecbe4ceb1078e965b0e7bdefe6192fe4776be2d89ee13cc2dfa3d1de0dc7dc7a9edaea51d95cdbd7d237d64a5fd4c54ed34300d1c36fd04697cecc72cd54fccbe02fca6e07c8fe7fc79193c6273dc4bf79c35a42c1f794c0976abf39bfbdde8fbc85d5bb2f8db9dbb3b88a42b73b35b5ee89b4a439b35c40b2169bb0d345af923aae5376ad16f5abdcb2aaa4aaa96ed8a83b39a709c9a5da83a4ad64a38267a25989a132c6a00e1a9eeb829dcaf99cac7c9b9007),
  (25,0xc00fbfdf59856f5633d780210baabb15cac632e021096d7442b56e5eda127b6cb7793633249b056b2578b44ab76297593a06ab639dd51638aa3dde74f8966a69419d2b2d4a90e577461e67a1e726d06099a7e75573cf7149d5bccce1f0ce6c89b534118798f119cbedb5e5b1ed72b6be894a623c9cc2064a311f23046a907a05c7b9db239bd0b1ad9508c6be345b678229bf3112e8e7887ae3c3c18c61a343f0b318a84a63641daafe0b18fb03b19f80ed0fc0017ddfc6a42fc67977d4ea9be3593dee250af551f0),
  (26,0x97707c6597621954c87a50f5d99330516489454911bbde4051218f0eb16382bd48d0910a3024018b0ac0e28393c8913a7a206b1c8723aaa18b93b853ab0611233183589f609a89a817d5ee0249137fa8d5dfb043a7ddaec1f3d9ad7c13899ecc90f7a52971e5d2017897fcddef42676e3a41d82f247535761d182a0738d5c9caee4271eb419c471b3704f0f9be0c9c6eb8b0db7bea96d2810db187866b9d1a1ab66e06a17b8da55c666897d819f67c7671d6459988b565a84a193bee1643875d8e0a0062cdd498869c4616853582dde4),
  (26,0xeed1797b47f80eb715a3a71787e81d71b99e010e4d593b8cd86be1999477fffebde694937355e7db4487b66d9b5d82b25f5a8ab0d51cfaf4e6834d219ddf4271a0cf21a7336a656cc342f32b05b9c9514ef1f8f2ec678e0314421ec3aabd7091df2c0e6c0efe2216be2cc62f34df8bb7ca8ee8a108b8d6456de1ab9b63978ad3ba7fb3a61fec97fd0b11c18abf6a24ae9b416b578f5ac2378eababbfa9b49e6a20201a74e91a987b39a4f132a8f16eaa29c62685d497a0500167cb3c49e0bf1673b3f99bd01466ad4be999c4c662159c),
  (27,0xbc4e92d75f15dee694dedc2a146b7057df6b72656d1bd0ad993d4eb1e263b613ed82bd7afbd7102bface43315754986a9ca7cd49e940a809e2d4db196e96a778523e8b5a3527154453d46840df5cfef93a9ebce3f3b395f271fa19cdb13269a484713260532606822cb82f0595f3ae329c6dae4f546c496459b91be333216b2d63ebb6ac754fdd8da6f65194b8e62e99ac45546f489ad1e711664ea1eebd8436243b85cfd8309b9ca60faead417e13b820e56702446a600df02bfa77ae7e67d1afb04a25f279c53dde1797adb87ef3f8f11e47bf83c218ad),
  (28,0x947aa15936d0d2926162691579da904fbb68f49b848e4590e8d4341d8c42c7c8b441f58a47454894c3648852ef1875b6c88665ab58571a85847f605838ed04829ff4f81b2cb580c75047fdd80c7ef559c7e0ed847d29f947c46b9d7b6516f7a850dc79a69b578c9bcc77ee6f37714afd763c7bc7565d047490aa873bd07c72eae54721a404714b161707d6406fb12776ee65db6e1d0416d551816c8e9706bc97e66b05cb96a437c169828d668c2fd06804c866747ed2668c68c65d238d65195af6461ccb63ab8bc62f695b6242e83619080e60df5d8602f7bc5f80d955ed373f),
  (28,0xea265f8e87d400e6d7245e534071e393e2ce1f6b1fe05c6f6dec515add309f8db9f07bda10490d8845e5d6fb427d574f05d3f162dd270950d0f281dcf77245cdfe77acc8876dcb151d1c9a4658c8364b6c6cac9fc561dc8c3fb7e6c297aaec1365d7bfd7917be7b426bd216bbbbca08fba7515ab9228d5b7d26bbb684ac5b5394aeb3f0432b2a990cb1652f8b0231b4aee34fcada5c8eac6a828ab31788a9faa6ea8c6099a7939c9a6635bfa53543ba4094ffa2df7cda1b7c66a09228e9f6ea079e4d2959d2dbfc9c106009af506699dbaf398c456d97aef9a969b940958a227),
  (29,0xb8a0413dba88612d810de969737edb3719f35915e95ec3a15735f4e485ae6839b5695c922afc4a715571f83a983053d427a0929c76af54bdc82aa4c0fdb51caee8689b36df428bea5a021264cf7f35867776fe9397e40a9ba2896cd43fb9a65bd98330b1a4897443844b18ca3e54838d5282442893054acc8fd2e3a43c54af1fd45478ee4df846f0b79a337f57b17c020a8ae21b1c4f2f97e23ae52b0fe5f9e86fc28943038a2a144ef4308443f2833238cc12202ca055e0b500d95af7f838283f4dff71f6d87e6f9a3c357bef4223d871f05e8bb4a0f2a1f937874b97bbcd0321db03806ebd2886),
  (30,0x9193a012422d4378f84e18e3a013ad8d7d94fa31f2c3e8b7d9f622a017398984e63a222ce0787934f561a74a2985a8c0e212d853683c5216a0b578dd81e857de03f1ee480124b7dfca71277e42e3e9f5769987c7a0911ee602407ab7a345e76353d78fb9b2de07fcc37745d9bdd9b531975964839d30329c73ecd045cc695be72495bd1c5e770570abd515bf7d1096f14269db929e776d823b45b2eda106bf5fe39acc7ea76a6f5ae1a6b872068ee3cfda0bee76677290999adafb265fc41f9950c5f0648b3db98f52c5f631f70b189ade3e61b8c801841d6de605731117ea11a15efa998d79389f95da2ef5573e3b69),
  (30,0xe592ab0b8fc76b6e253ff6f82e44dadf211177762fd12dbf9b6a769a94d4d8ddc51f5d501b9d5cd13935123983d2c7794f4523215cfccce2f394e17accdceaa72da3de1c9f7a7b72223d9ac71cdee316cd719c44c6a470ba00f6c1862483009b1eabec9e8c2f5be0d0bc1792aeeb084a3b96efe76e07947fb6d008cad6107a1b43a8ee2cbcd565b1ae6e66c1af547af2b858ab7b5ee1acb1b2f2ade09ecaa40d5baa42ee3fa7d8cd7a9aa03cda5797a3a91342a7a322bc7a87ea2fca0d4752e7ec1d169e8e85b275ba95b9c50cfd66cd404d9a1b35de640da8997ed9a6e5b670c695c7e09652dfbd593a9ebd64a774a4),
  (31,0xb504601d677770cec9d59595898b16eafefac9b5d607ce6b5cc510561c14f3aaff7b4f539208daa25304e53b156d9a632c5e34a0a0bb28f65a6ad157f6bba1888d5f40c68b227d0048f4f0f77ce9cffd9f337c59b066b1f1a74cd760c99897bac32f055d1a59be6564aaf3bca944f45b72684007648da8e8c896963b902597471e3fc14a387014bc68d00c28c19d24f1636e872287b8fe44920f23882b1fe10e67cb1e18f9b06c2a5582a8458af1506d0ca7209e73e840c6759a80a1b4e2ff70533dfb411983ef504137d056bf4f844dda5ed043743d30a3007983147cf14cecc5df2da35bb78f4817619f412ea870e71d1ba7ebb9cd9d59),
  (32,0x8ebb27168db802808cb6b46a8bb7397e8ab98e6b89bdafe888c39ab087cb4b8586d4bf2f85dff27b84ece23d83fb8b4d830bea8b821dfcda8131bf2580472e5c7f5e47737e7707667d916b357cad6fe57bcb12827aea501c7a0b25c9792d90a478518dcd77771a6a769e33a675c6d6b074f100be741caf097349ded172788d5a71a8b7ed70da5bd8700d766e6f4205066e7804fd6daf73b56ce84e946c2293046b5e3e756a9b4e5b69d9c02f6919916f685abf9c679d483d66e128dd66265f0b656ce85b64b4c26663fdeac863485f2262941d1961e12257612f6c8a607ef9635fcfc6995f21d1e65e7519095dc999c45d1f51de5c763f225bce5f5e5b27b065),
  (32,0xe115e044df7d35d3dde7715cdc548d9bdac48557d9375360d7acf28fd6255dc7d4a08ff3d31e8409d19f3508d0229df6cea8b9e4cd3183eccbbcf730ca4b0edbc8dbc621c76f183ec6050078c49d7a1dc3388083c1d60f09c0762116bf18b21abdbdbd8dbc653eefbb0f31c8b9bb91a8b86a5a28b71b86e9b5cf1393b484fbd6b33d3b6ab1f7ce0fb0b4af8daf73dbb3ae354e57acf90359abbef69eaa872413a95187aea81e1d6aa6ece14ba5bdcf5ba490e3ada3661a59a23d6f7fa116df469ff265dd9ecfff789dafa8539c915cb19b7518dc9a5ad924994299df982c576c97180e2e9605ba9094f5590493e6e60192da5e0591cfbd9590c7013b8fc02589),
  (33,0xb17a8f3a581c2a0eabbe1882d5b7569bcac7f487755a30c5faa83c869b51b4be49a7a7cd38d33bb3f469524ad09483a26b3a2f31c4ad0e5a11c2829605313f03ab6e9e603bb0cea057bba708cb543360f631199ee38724c6b5f3365f04ff192d5b71ef959c2668ca46424664dfb3f7724e609b89169200fc8308f0263d6bed3d1cad69128d5446524629d6a822d5398bd14afdb43895cc05f4431ad9361daeeaef0cebb7d08581bb7bc247ab25e0e7aa4cf055f622981c26ad5406b69b0dffb39eaefe0949557e1e075bbe9c86609f156c78af6e7e79a7a93cf93bcdaa126de3612462eff9c22e772307703b255ca85d5cfcfaae93d68ea73caf82c397c5e281c89ff89ee2b175fb),
  (34,0x8bf0ebf922bcb609389f6919e623f0548088035f6a61c31b50e86173b77e148f1b6484320c3f20d08221d8253b8952059c6544807c27a99fe4b824b7eab41061f715180a7ce0ec8c9eff8c6b87b1d12769e8f62fe9795f9b539e20cf68477a870079db3cbec275f779ca9d4852e27744ca226dcde5eb7f72a7d2f7dc75e9eda7108f6691c0eef1846f6ff6f55ba968e056ddcbf655b45520196c4f3ace1ae2a54ac6ac754909a815d9d96944f8589a2175ee167c8121b19c2e942a66508e159965b2b3b64de58cd9909cd6b563715f0e58af34a5362098de95855e3ae260a6d2b3d7fdd5e405f491b0717a706b585df054bed75171a1c5c9c6df896fd123845b4d551256a9e41895a02f8aa5657e2f20),
  (34,0xdcaf8aa336c7b74b0d991072df60180dfdd67dcd01753e17a76d375b347747d717ead07891bd33bf84674cd8640b1f3044686fca9e9904324bae272c7c174203195b1b47c4eeabfdf0e247be2c2261b1ef03166f58bf679c8c2f83062dbbcb30bd4aed71c5afba08450b2e2da0923b76724c3ed868a08bb4cf88142ce1d0138b2414c8f2c3f6a273afbc5044ab9f4fd6fad4071bf2b0178d4baacd9002aa65dcf05a8638a89a9cc74174a6024144e93536544a3a9949968a01bcefa159655e280d1ccb29f1194daa77c31a8a9cd204c5e6ed52e319a9a9744a66079111986b2ee765d59ce429643aea9254cb72839423f9ede4c5c0c33920bf4812440b2b4f8ffb8294e3bd861678df288bf233c3419a),
  (35,0xae02735d5598d0967aae334e97d52aae110a9201a1e54fda132fa9af09a4cd2c6b68e1a460d945d466cce54688384ba9d073ec5759fc3b4a633d43460e2760680394e31d3ffd9b47b725f345b93a46645771724bfff591d96ebf28cd2bb3de076532773eac9dddc75392af7f523234a596ea4272f696c7cb1757b8e917c6cf1b1d46f923236820c45c7381588a910f255132af4516226eb7c7c3d1d3a1e86ad62e6d0b71bb52a1318517e41ea81f1b82e5a914b03f001b1604302069c010dde537f3918decfca438a69f5b30ca43e44853347ba6ef17cf58cdc9c5e79e14813c8518551782e6e0ceeea874dddd9ee4bef3ad23a72274cedd5e2e7f59348dcca0dbdb392b914d2718789d8ce172d4021bfb3019b3790c5314),
  (36,0x8934a70b8883b8aa058744327e8864e9b70f855ac24848468a3dad83783d04e82898aa84819c89ac980b136fee7fc78f9207edf905e37df9366137d147e9e47c31661e17b4fe9eeb7a70072387991bad5378b50221c77d9da2c77700401da76283122e7551aa6ef747ca939873a92abf872d72c42b7206ab09f7137a4611706a1598b6f9dfc0666ed3550496e0a1df266d425433e6c7bf531c6bb6fe5966af36d1ce6a313ef2f69707156f68b101c8c67f2edccd673632ec1667aceb3f65c0beb65650800898645091c82639a7011362e59908062320a544617fc1a1c60cebca0a601ef90535f707487e5ec32ce565e171fde55d6c4b3795cc2acb9f5c1a423255b73097195acd004c85a28249be5984743c658e1ed0e958408cf6e57a051dd9),
  (36,0xd85f395e9d6d660e7fd55051b1bd3cd06acdd24c7ad39d0cea9294cf538cba4cddb209bfcc655fec9caf245d35c981cd802c813f22bcc6a8af178c53fff8d6c3d9dedffc276486a3c115378f9bfb6a7bbfbe5a94638bd00f902abba9d11deba5518420b902ca03db7b2e2003b6655bdbeb51a3343ab3d163ec0b28ae9916b146bff7eb004e2eb4aec54e3efad87fdcdfac4ced7adab14192f9a9dd7cdd9a8a9147daa776dc0fda646cf9b9a518eb2f6a3ed2ae10a2c38acd4a19c07181a0769bec69f53457c09e31ffffb9d12c7b729bf598e8b9ada6fe1a99c148f5d98aa207fe9794f2e119681bc811957079ce49461273d69353c149b92484474c913ead4699036f84d68f31221da8e2d275228d2b048bb8c2ab67158b2c39b018a2f8afb2),
  (37,0xaa9bb3b1e54b2f8fbbaa0c98a88d4e02036a1a5d1cb3a252525da16a8de7379e544a1fe8ffa12a4b8aad002d76e9e7b8c95d0d3b855715f9ca43d63e4dc3eba3fa69b5d61c132aa28ef1983eb076b4b9522f422585f44da12a0e9da4993f8bb32dc976096af6478548fe321b0ebf438fd17a964c7662e558637246355b198f577168bc811fe34565242ab227392dceb11a83028e87dbaaf91437280746617c05ac2d09f9d2475840b751a5c18ddbb99208b6b44870282a5c1f8056a5cf13fb6d168a1fa191b87cfb411e0217cbc7833e3decffc29debe48814cf433b9928793c2cec2bc3007c6f5de16074eeed5901d0175d509fa63a7f8d1fb9d0aabbc3ce6af8a9b572865a99638db360e6dc39fdc96ee035f20d36f4f6f16eb742ab5975b6f2b4ee8d9eae02dd),
  (38,0x868612523a164751d7d849f520bd20eba1fbac82bf72ff2a0748408df80e65c478dfff1517357f13f55a5df8b4f0f2b7d482605c9f192bef487b82d66f89ea8a5cbcd79c3ef13a5e39b6ce69780b58c339dcc5935e87658fca345d608755eb74acc42b7dcf63b9699730699251dc8d707456716665a9bdc26207f786fcc142235bc0465c036e378f4581b5bdcc15e6ca8c21799af8de7a0f6b1f97e869a97466373699bfc52b5a370f6d7f681ddb3b119d8349a7766a520cecd97ab0feaf6531b982f591e7fc04863c39213498c39c16f2625a97814586a014baa60f6b71319811aab87c5f97de52b97ba93c8485e3dfb0ced764b7f6805ce8fb504d71012cef15b98cd6c616bc9fed835a4d5ff0ad66a5afe035906a1abdd6193fbbe957c481aac55c949f21b5686ef379557a757abc),
  (38,0xd4247e2c634a8d4e142d124e42cf73ea4acb9dce30239ce732e722521cb46153a83275412f34c86692522f1beae4e80c59174bc5310ab00a6fc2c696db630593d0cb3c005d399f2faa4c20c4bd4f0668baefdd4336abaa20b3cc6e53cc5243b7febe8d8adac2bab4eb564fd530ad06e98c71b2d4a5040ac63fd630cb04d93944abc35ebb81adcfa772b2b250540c8ab5abf87aaa88e8bc00a8eebb334e9ef0113ffa68b7a4bce957464ceba430dd1bb68c1b087c9a1dec4604e82e38021e9f951147fa79cd5157f9d53a5709e70d8037309b1a62e61668031f7c098e92c209e5f4e302a696bfe4034656b8c1ddd949e6dda7a4e42629869284ad5a7e45eaa1f8a9072869df63db11133d8e67de247a3595430ff8c6498d1222d96cbde68a689be92625b5417618873cd126e1df03b2df),
  (39,0xa745f94b9f4c2c8b325293a2e5368d1dea83ff6a294074e0142d9b3b9c6811f116264f92617a0e9e03d1e94f39c9daf1ce6f2047a9bcd569dc616999466b32130fb1f75e25da2cc177cb2ae67e609544da0eef286bad647a4ca2fd8ba490ec851c9911446fd332019bdfe123c1d54fa5c701d32bc88d01ceebd518039746b62c0e64b0bc5039a1d33890c99881110278baa5a1c72d79e8c313b3459b8533d4917f0883f9a3aa0d4770a53c131b7bd5c8176b3ae8301174b6571fe8909ebf3f5d43803c7dd47041d4f9dff6865df03494383bd95f558ae7a4c49415af2dc7baf2de247164b8bbdb6ecba576dd830e0cec0b664b1dd4bdac454ba2d5404f87387674d0ce56b4c3a99c79587094388b4bc454704944c1cadefacd8819bacbebaa6b6f4ff4ab66d226f293ed8b8941f11ae5e32d9db56a1a486e),
  (40,0x83e4e946d982f5719bae8207acb7a1811b97854f80312ef4ef7f486ffc477e615796a27d7be2c4c67c980e8ce97bb5d7faaa7ad53c1f0479f63810467918c8ea08783cebcd2477629ddfa97689dc4cd475b2a4450674dcf2fdba7408c5b17d7336199fe47264ec0d8371953a43e370c701917a6ffa3f49a36f2ef0c4946e65135f546d9ca47bb46cd5a180466c1007d8556b4bd4f3d96a8906477469c7994c6569078b80826848da662e678b83845266cf8466566614da9c15655b83b9d864a37d584d63ecc514806337588fd16283356fef61d0595ecd611ec20a9d606e6d25c65fbf5866df5f118188a45e64e649f15db9846dbb5d0f59bb065c6663fce05bbea102595b180e9e7a5a72aaa84059ce72fa94592b65744458897ff7fb57e8c06c3d574924bb5c56aaaad373560d50a66155711429bd54d5f356d6543bec2aa6),
  (40,0xcffeed00cfce8549bbd0cd0e541ab6cb9a0740a7ca285e599dc8b9549a57c74ce54048c5e30b9188c47bc2dcc2c317067927c1b4d1c65ec055202c74bef7ed1bcdbd9d340d15bc44f08131baef1e012fb99bb81e3ab84aba7188b6fc209c4db5afe647adb4660724acb31e7eec21b1d9495ea8b096624492af55c56dd8ae176eb20facdb59f058aba1830f52aa69e5fd0fa9347eaf03a8014921f9a6d0415a04a5a1636275a474ab4dcaa34a1535a3a2219d3ab4a0fb3f84ba9fd6f8426d9eb4c3a9729d949df6519c76836c679b5a7055d99a4061038a992851cd0c98123f109696fe2532f795ec009f8b94dbcdc82c93cd89252a92c12f353e91b6bc7d7e90ae2d89508fa77eea628ea2ad389c8d9fb512158c9e931b098b9f43fdcc8aa1c46ac089a611184b88ac26c2ca87b4022c8886bda01db185c8fd644b84d616d427),
  (41,0xa400eefa80516b9581cf286be0eb1c74113ea3ed79f667b8df34f2289982ca7496e1172d3810ce288e9aed1be88fcce9e98b0f262f223dc632f4e73d8889693e25cf9cac13f5b8c651cc2dbbf726cb09fee89259e7e9abc8a8185a96e41216fbf3d1e84cc5b4f8e3e4c0905469e051130230ee748145167a035f0b8a403482b444a29929496212fdf77290ea903d1da865ecd3e6cc2b56b5746611e26c3d6b07102e794582994817e540d6154425a0302edea78ffadefc27a7eeedcb4113f04337842df48e4e65eef880bf6e857b5ec8578cbd3f6546b2de6818dc4a4f1872040f277e84dbe33bb874cb9351d8d9c1a95eeabf9fb0ae748ab4f3db39db8e7cb1dcb9414a9d4e428d59b1f71454b2e25b83bd1ce495beadc5b84addc163f9736e1762a76ab6a7c068e71b224279128d787f697f46b00527aa5351f06735b1a5f4a02cd0d17b42cf71),
  (42,0x8150e8bf31601987d84f77f7d004ac3dfa5621d73d7dafb4e1e95f32e0a50377be8ee96a2dec1fd7e5b47a2895d1879e52b2ce565786e93508b9de4facf00376bad025ca9d78cfcf481750d35b6569d0e2c32b547365adb90ddca50a711ce71c42235711c3d651658070287d82801bd736c1fb86e92aa459adb727a2710b6d029371651b0f2a0bceb6b782444aedaad414955369f34849611a4cbacb6806873eb536e19ed91902bb66f9f97fc5598fc0a7e2f65855f334b59334334ad164160919d598d8146a45662abe42529987e2f8dc386146dd8bff98258ff55c85fe6e2c909d7ce310824f5e8be199fe17780e3dd3f5d35c7fea2d723231e86d5be48437e116cf6b4285f5a9804c6d8567ce2520a25950386bf5962b840502e580d0e260f55db4c22ddb56ce753182d58c36824de55945d0756153e3f09156545eb55c5c54f161abce5532d6e205d54a59a6db52),
  (42,0xcbee1bf209f29ef698ad2c90c39104df1e7cccd944c634c418e1f13339c12f0c367974f243081341575ec0a48d7efe2fd1b28e465bdeb81faf6ef24ac10e7fbb3c509a4b6e7a17a393ab896d5b70eadd1ec6cfc6b5faee2c506d2c21b3d9eb368775449ec88aede746b0df4f0692abe78b7232fae5f539659eb48af132a4abe863d0a82aac1183ae4a97a5efaa5ea11aaa3e43a71524cfe8e979727156ea4b89580c828e361068c7a26491b0b4684f6e9a9d5a018fa7498e7bd9380cd09dd5b15140a72dc8282409b9a9839c026a0051b0b69967918de8661442fee9d973c8018bc258a7a93c1c9519470eebe502a4b3d1492fdca0d58a47cba5333190e9ed179a23f8b47f8118edd94968ae3768c5f77d8cd8a556da62f63b329be8adb0487a3a277ba50e0088e497b90961fb032a4cc86f544dad661800f46a97850cf23b23e106d84525f832b868503e08f57dc067),
  (43,0xa0cc413c34b3f509e983d27a19bda9c7ceb34eea67c9c48d6cfabb365a2d4c826684d66aa174c7dce1a8eb97e5daa54e52da422c1e9a5700f351deca582cb95df93a263b5191252cb0369b24630ccadccc841f8b8f9a8f7d8f817bb1cf213e5e5635d97595b1c63ac33f0fb8b7681e859714f298aae8225f789f329c442208dd6e878c64f55af0d2c95a5de61687be0d784257a7edb3483be68b5887059e6de3f3e0786ddda75c07af3977b9800bc30c22efe469009939f8f1cc54613eaba09f5a27c73af88b30f72375ff1e9eac582d47e3ce94ee046278f56f3e466f033a49ffaddcff1072583b33a0e81067590489bd0ce975ab6be3dcf9b99677fb98a3be3fea72438745a9ee2e8243a741c2985677b5b7ecc78df326f0e7bf020adc89b2f0d25b5f2945d52365aee1a1b76bf07c3b1b6d6590539761a9a7b339d334d45c2522668e8e28ebc2d054d23df159db5260a70b358c0a2e27),
  (43,0xfd939dc57bbf78e7196b0fe7f85ed7ba7c1c1a4bcbcf675898d707e96c217e8bfcbe7117e05f8a04f558abef8a99e96abdbaf60d899fb09f723f61753d8c5d332e8d15f5c7b7ce5555e1697961bd7eed571f31d860a2e24874ba4abc15b3b5142b7c56c20c7d6ec053ffbc0dbee7edcf9fb4be5fc8f9b634ad7a141eba485e215cd5c22c5d1afa87c2542e074af2e622c3689f0e09c2ecfc2354bab19c920087bd33349e05f4165af4bf6090c9ed5aee07190fd78a7a871c4add714062d4a3a7797c442677bc7985bc2676b6305f117bab7e00e7d7f924bec02dde77f7acbb40d4caf037ebe792dd5c462147cb96589731c37029dc4c13edb1ad7f74ddabd6e52704b4315dcd77965d46a635e2c6957a4d7f58316ade0b4af22967d0615bc9395df2ab2a390c916d5b7b4775e8aa3826d3a09520633af25a9f40f7e22a534fc79de2ca57109adbb3488952c41ea8c69a9ce1550f92481f99),
  (44,0xc7f1a329b2ac6869e5fdecc51e2caf13bc3b8496aa87c254efee70dc0f41b9eadcbf95c7e7fe4be39f03f500bce09021d06bb89a314dd7ba3524a5f72b8e3106ab07b7936200a0bb646150d552b4fb253e426b3b28e48b62b26c4be9c8db12859e64f9afe6b40ace2aea7562b68dad6a3c23d6eac2f61d7548aaf6c330955a9c05c21b6ca88c28a432ca75a24b8d23a62a4c679fba4fc9bbfda8a3d10ed7e95a2a7a1cd4d6a18050c4958a05b17e95159f37f36e0489e16df8c1a59cf7d883d8d9bdada9c5499abfe22364599a6eb6d94a988ff2d61bc977af4becd89667ed900f49556d9b8cc09447b5ae689933a7decb7c922f2ef5eec9125c552999901e3d918f78f189447e778e14c610ed18d12cf8e1538c12ad66f298b145c492b08a17d8e86c1891d1ffe60788242e4aa4c872d0092bd0863793a209c8543e449bd78451ef60d1f8361b1c3fde82732855aa681864ffde8c809b25aa6817fb1a64e6b0),
  (45,0x9da79e30c2f4e44b093ab3a6db4af3fa3b34a5f4f5d5d993ac97f7e24c124a9db4a65c41684c2ff2bfc28e2a5794edc0c7ab249efadc6fc024b4b850a16d23909cd3fcd90bf9f8f5eac7dc68a1f4ea3acf807c7a91b61917d5818caf87c665dc5d80cf01cca2ac9eef08d9136d542046488bca198316c3e22f8b1a5a1b377d47da70bb23e3232684e61b3f0c541fa684e81960c14f047a6f042eb504b4f812b28d893f40205202374dfd5f23ed4a6fce129705b77d8b043b6953e538a457035ef130ac7570f5c81781d417a04ecce122bc93b17a46c1e12dad5371aeee206296d17698275f0183ae06ab1e3b5d3ac2960b60e82d86ecd5e7343fdfdbf8b9395b993555c68bb17688ce1a9359b12e7007bfd5284379e2c66310db9c98c3fb4edb53b80293f6ce2c106ba0b60e87c59be9ad6313f9b7ad52bbda95d069d45a86eb0348a1ac955d1a155b5e81c2cf2fff8734266dbe9fa7f9331094d7241d959ef1cbc98c95f3fc1c45),
  (45,0xf89eb6457e37b6da88f6fafd46c7e18927e6bc3756a38f1a43fc8f83f7f6c31211f3b8e7a4311fdd912c5b6587eadbedf4da3f498c263c5539e28872e4b1cbcb7f06a46e444587b209f152f3a49dd384299a36d39bee3a1e4c03dddc212ac17ee24a8f9fe076ae5785300bb25880ba749d7a1f3a7019eb0d396a83875256e34e113a627812fd5bd1948520d36e80c00baf6973a78c29fb559a4e1ba0fd7cbb29412319e5205f4c35af2346225d5a98ec9da97a6ac5fae7fb66be249b9fa15f70cba323310983985a488e9c06c512234a5f8779fb31bef6d04463d0378b7481480cbb05a852cd95cd90cc19e5ae183ccd0f136e24620cf33b5c5cea2922da3de3dc82aeccd0600898163dd767c18ab0abad3487b57b574da885eb8b1b25aed359e06370517abb634ff7a2d53f392d216ea52396f5eab502b164ae17a6e45e95be052daae0c9c129221ff0790f46bb8b51d3ca23529ee8635087545cff767fa8f8e65693d8fcd44f65),
  (46,0xc4091cd955ef0a94c276c7bc143ca98f20aff9398d745dbe887ee75d9af4ba40a39bbbbd7157df202ea0829c8a25b92f6a994acedf7cc63c821b6915af76abed51789f7547b3fcc3d5e796cad7eaebe06b17182f01c7ac0bd6100712aeef767d62e6b6c76607c68ac767d2f51faacf575ba1f7aa0676300432a3470dae5cfa79f4120635699bbad533e4a540be167a969052d5e8b5ea2eacd9bcec2870c0a7955ea09d50abbc5e7de6cfd3d489e5828b1dbce74e2ac84a889c1b37886b366bff28cfbbf99e65f76be1a633bceaa36397b9832fb2ae5a9829b45c6959485d02cba5213c73387e93774add95f249ae360c32e9161b64463ca416706bc19f8f53ac56a29a393dcb5473a8d4d11ca8606313217743c48b4dcbb8fea22943804296b8955bf9c54a221719c6941a8764d34ec7ae19bc040f205857aed09339e122250d2d7e8397f361ba220aa41dc57f681bbcd4a71560341076563b7fe6621016f1fbf8ab98dde7e179958c855f4caa9a93c5),
  (47,0x9a92b59213eb32f421c1db4e618da6e4d264ba75e3ee576963c059822752a5682f0617a5071b2518cec987c1b4c9c69204827afbd121f6cca4561e3fd0adfbe6f4777674bbf298deb4c3801f919d34205ea822fa7268393fc575e160379689ef891637ed11ea32b9bd221ff1c153cb1c382c56274e68610657913b90a39fa8721ba10ad3bf11cdc19dabc06bfb824d13b4951302c10100edf201d66b4c491bfc62fd046ce7ea4cbe29780fb7db930b8a9f36a3b19f173dfbefbb80eb7b16cbb95728f46ea1447a41e565ad2f04f3c3e8c6a9a0877a256631fbaed92423e7cbdd7c5d8e1c313a8da9715a7b7446b4571cfce6e72fa78b45ca87ea6f35438e8ecfba57a7103333344fae06c074350b5bda92264feb374fffbad52c6dd7259753ceda1f70c6d5a5b126d50f634b5c28cd39caa6ac1e300d170d4001d910ea9a4fe69eb679344041cc6c2d67c2c7a81a00ce0cc8656bed992d5b1cec232c8ce7c53c764d9345e6160c84435285bb58db134e8a79b15be4fa610f),
  (47,0xf3c29c672a57e41014174ea3c1426ce3d81774e251e1818eceb116cc85dd679d658ee1fa647479ca0973f4e0097428e644b02fd2b3c945398ffd338c0e01bdb5770b3aae1fc32dfce176d3f43bc6f80392bef72912a33cd46d89d8c16fb8d985efcc6267aff60081e5eb59cb770595bea76c19bed5dd36aeb97af6da3d623bad60741b7c43abcfe779c21d13d3cd7bc6777913980d65ce62d32a5112caddae4923b861d54c7b7452ea38d8c9954bb070f13928794154e1bf938ceeacc21c35593a31817790116a7efd776a590d95f01343c12efbca96d2cdb2b76a5c876202ae7fb24c64385c568bd39d42b75dcb3aec096c21bf26eff6d319417e57fd9bf0caaea3db23836348a5b61e9458391dabecd6b2d376d73a2d133aa0ad379cb02bcd57fa3c99c21aab136ba1e7254c7673b213aa85af4f0e1c34e5294b4969297e72aeec8fd2663912be2aa3a13caf34a544f04ceefd6e8544ae90267d0162430c1999f0978e38b593bd172c94ed273281898d6a4dd6adb8306d),
  (48,0xc034253004a4bed72e0078cfbd7cb0662470bc24a7e2b1ccbacf0ffff3b7b97be44fd6c1b82b206c5282b6dcbff75b01b590be9ad231b4471808798eb2ffc7f9e3d1b1baca3066beb0781a750d0daf37b498886cadf994732399acbdb5e4b498ab8414d48f01aa4cad317664a9177af190c9a7e47a12594ba6b3a69892c3a584fc903a93a458780c7b86a32e1527a0c7a205d00308f2a0dfa4c719399fbb8fa330a69e998ccd9b6d9d799883865b9c5baf08f2579b3fcca8a8009a25edb42b59990e0e83af9597f82b760aef96e440f0aaa295d24b5f86ee94c24735173993b430ea464492a804fe6673919dbff7262e90955e6084528f8edcccc4bf8e8a37d464f18d876c1610b68c86763696f38b8752e0de818a89fec5db1d898e769c826a8894b721c10a879cbd186fc986a6854948de85b20c82dd3b84bf4f9989f683ce4b676dc082defccc5e7381f160addeb0810573f71394801b3398ba7a7f329c891ed47e4babc410167d665e4ad7b17c82b1242f217ba0a15c360f7ac02c046884),
  (49,0x978d38abcdc3cb3d0829b7dae55a36e3b09bf28b32da57ada934c3e9ac6fa492067b45442644dd17120c0d205f3c7986e48f29d5661764c712f3edb0d5a348f48f6bc3118472268562a8b25216c14fdc5143fcc5a4ee24b6a1cd3de9106931763bc9873d4d35402dc323e15659f62154fd7c9255f08c3c7b9316b83718947f7dac141718b37df20657b8bec88501554f021e8e7fc10bfd6bc43f6c8c4e9b2cdf7cb297977a2fa1c3c888ee97c2b1157c43a3da4d05383ea1e9a7251679e0f3171098c67e78aedad976843be9df081a285dbe8bc64ab78ec445644224b754baf5dbd823a3b5c820e325ce8d15489c58e5a2a313b51c7200daf22e573898ef6b85c21c1916a250ee0df3096bd10776ecdaeb16123b70240f092449b4f30947b73cd8ecdad929f36bb1809ea6133576fcad2c525a8af545a1ce2d2d6229d4de368abab82bf2e33f6d09bb09d59cc3bfd68058cceb2a96108365bb8ec997a1b2816d03dab61912dd280a89ac72ab8642f6562e08e60f1673116846a3a1d985eb24e27beec1939a7b5521),
  (49,0xeefed40cc256f6a6742aa5797ae7841c6f333d3e48d976c07e84985d6f9b7f351e408aecfb9404200adef5c6c280799872e1c46b5b3b57f0154201b7c9b7a4e13922f57b9fed16eb3a5db6e2a3e3881ecefe222855bf6150c6849781ad96da6281afd54571dd62e169e11d4b695fb49070960179fa18808491fb3cf48fb09118e66e8510d94847316bd1e5841d95cfda964197c97787c09c066404df89616e71a7a3a0cc8318a6be2b84656c3cfe2f05d0561362f4d9209f042d7f00ac577f59c397077dbe50e0318f855e7bab377845eee810021ea917497311648e0b8f95b8bf89b5bd4c2540397ad9703e115c156a21ef9bae9fb3c83939513f5940e7c1acdfec4f6d9c10d4f5ff7d3982007aebc656a636b56bf92933a6f6b110938c06a35616c1147ec1a9d4d40dce5cd4503db3561c29db94a5499d74c7cab419a72a5108098661851f267c8ef8228aecfaa9052d4327940b4961a06e6dcf229dcfa5931c64b4278a7bdee3ec93a158bae8fbd9beda592939dcd69457d6bc8266e5c990bc013144b052bf61),
  (50,0xbc725a50503beec70d571cfe8b9c87d9b57ebee1dcba948a95b7284419fa752d76ee687db76b4918aed122a2cd26cecc6c74b2042fb3a6b92c303ead8088caf801089249e6b905b40e868bad050c039b0b2af2ba5bacd73aa9301320029aa5753d07f21fa829cf9a7ba5e9be1f8fa6dcfa5c95738b766692715a696d47a371787c365c68922e3f83821a1221446b156a7ff61a0faffb9edb0bea79c1676ea82d7e7339c9c4128e23de6dffa631cece9a659630acfb265350db0fb469836ed9c7fbc65c8a44957fdc96102a715d78253fed7c5e02993f1301d257ce4b9255c9179c91d9e2751804643444ec0b6898fca25b46025e3b145463148f8dc1de7aa30fe3301f9f597f68bc0f1ca947922b0cd44711c489c7450890366233479aa2e3c87d4bdf938de21b7881eff97685e942c01b6d613d8866277d38404b9de57d820c5421bf51fe82270a314e73e04eaf032942e80501af1522c5fd9c8f5180767e7fd3b05f6f1f6689e1573c47cb61c58d7be9ef4ebcd6dd667af2dd2c41da1e84e8d4848b87935fec20e6b9e167b27178d2),
  (51,0x9496da536fa3f271225c0ec38e49f4d4f51f88c8b99ef84ba15906b2987652ab1ec9e929eb65239826ecb12ffc6af0dc03d5d88c5d70a3e159916bd2f91b0faa298636852c9cc4b32772923f0886cd85244ea30eea4d58ee86a19fcdaf5984ec2c582aa4876b84988f4741d43074fa2e10572a0ae322c44c2e40e5b8f7aeacc80dfca176d074ffeb9c35c82b9fc35ebc3c3f83f1366cb224ef7d41c30d08372f8bcb0b9a7029edf22a4a8b32bd4e2b60669c179bdb9fefaf84f1c162d4375f9e014e8917368bb95a8aa9023b7652f428f2a90eaf83fa304601d29b461654f1b9e98340808e97300bc04a0e12e45fdeac98711c5827703399db8496249eea3f6fc66124105d4ddf6e195afee1b8c7c399d19036b4ef6cf69b06ca3380d08942d7bbf3d8853c1ac6887a31379352bd6bc2ee6369969a15785e0d1adca7e274fda06231e2ea35b3adc6a53dbfe669fe540e04c2cbcb23d9cbf0594b2438fd2b7323a6fdfebdad63be7c1eb57fcc612c7460f75d89564fce4de8b0d1855db0b4860f1c5a9b60d8c08384e41430d7e4bfb300b0baf72bc39b51da),
  (51,0xea52e3859fb5bd152e650292ef9c0c1ce08be1f2afcd1daf519e3bf26c14da05c4434ec6ac4ef821c5b12b2c4ef77b7c92114ddd5aac82b242db79190ac63cf368e6f759f739ec56c3eb6495bd7242133ac825ab3b09a6292e75066b690c5fa694c4b4fb2e5ed11a3ac635de79f3d2a466e9af3896832801c56657ac6b8c057cb3bb86fe5091939575853cd6321716c18ed0263784a3d31634c58762675ca0f8841803c026230af2a3dea82360ad8c2b113cbbffc09a3983e97d3ef0a5188aef5157f770e3dddf6dde41c180ba98879d0a665728b7ddee3a1adfd5756abaf4db53af40fdc91b55bbe107e5376824ef727481acb2e1cdc0639d8c37426339c1b04496c3b0ed75e091cdd922eeb71b2c9cc3e1d645a466f9724ab52034b949315435ed2013122a3987a4a967053d9bba907c72a682fcd433c214aa9564c6e0b690a1f971a5e0517f39491cc1fa1d683ea26f3b41615d1b6c37a7e33bab58c75cf35a0404a9fe9d4ba04592601385c1482e4f1a6c49eb004cfeccfc770a05ecc98e16096a0a532f979d4f6e37e5ae0d2b727214ad3478aee296),
  (52,0xb8c35c46839bcb773e76c24438b626d3a006f50b4dc1c905e0e8b393bdf333a18b24db3865b354b109f90f63a3aafc88a5b890f7ae89633fa6f42ad4c7f982a4f0ac11db4903e19aad9723d9a8c8a9a34068bdc3da86f41c4981b7a73d7252a1ec1a60dce1b94109a4e0512f5abb2a3b4f7a50862ba28bbd9ac8c7ba1649f35d410ca03f98a261fe89f1ca6139d36d9dfbc3c396a709cdcedf338fd09bc020ea3c3729aa558f7194ac998c926efde0f9875c9adc029d9760fb15d2c5b964e231038c45953d3e0c79b9e942e488095e9a93213ee8fa85f92161dc87605f910ce1a82c8ff900587178c7938f000aac42da68dfc6902303918cfa9ebb5d4568bfaa87fefac68afc82fe1efeb8a002aea29ab389059cfe4a0de880cd5faab9268715d2a55fea586208fca54577852d0a3b4708c843b3ecfbc8b7834b2a64f54e9825cc9dde33a181701a231f58980851822df93e7f9bc0d0ec8457eb41126975267dce0622afaad7ce99cc979c4e7c06d224a47ae7b25a3433f7497a460d39b163779680d21ae50a788ba01a2dfc977b0c3476250276d773d2addf075ffaeea9a7b7),
  (53,0x91af4ee09d8f0485366b4810eba3e80b0b8a82c71d36cf90537d98d987cd544aeec64bb3fcf113aa2e609782088db1535667364793899f0cbc02acc44529791fdb25e1eb45cd044da90d6d83693627885c22b73c75e14267a8a2c8a68a0f78c00ed997d05dd891b580da82010bc89504fc08a814f9baef600aa9807c7ecefe83e5cd6511c7e5ae648eb5e2bebabe94c4bc61f246d23baa284f75f1309a62d77acef91c64a7d3cf800360a0711e44a723e7edbaf06d95500c247775c87db7c0adbb41e8aab1c7a9d6b2911908b12e9adfbc76f6f97402db68750dab9981d0a196e49c97c5caea20f8e31edff10604270c141c95bf38b7fa44f8d850f9bca51727648e2dcbee55dff1596d970e031725fb6680a9669e749b02a165e85224d68cb9673562c6a8397f581fe3b4e11a6b5bc509a408c354c6cb6d08712e6e90c167863c38897c0b3652357fba171983e99a6e65f0caacb1f4725e6649e5bfa43ac2b1f3d68381d2c18cc92707e2e88c4fc5fa1df66c61cb5cddfab5c308ce74bb4bfe981a60abf06dcebf74edbb6e8725f0ca8dc24b752f300b3501e33176d2f5299729cba153688d8a9a),
  (53,0xe5be53820d440f20e9a0677273f89fc27b0a2203c1c79f8172fc0df4b80355f3656edb0aff433d7b708e2f68e515db527b9201a94dd90702f112a4b6bbe7cebe14ff757d6f09fba89ba8e2899d5e6c5d2ef8ec253305e8b84a81277bdf3fd14a5cafa539cf58524efb5ecd03e00eb4bc5e5c7d317a42aaf28784081b087b915e322e3a96ec742bc510cbf262ec7a8a47b09b11c6fac239739861a28f8ef21cc1aaf1d82e180e025a915fd7712fbb8c3a1f6c237b27130d3af55bc3b578779ddadd72cb3a2df9dae649077a9e3897082aabf98fd3b6f2cc9937fb05ad3519a230dded1735388cdd21662abab81d8e7b1d03862aad0bd846b0df4817bebd3354ffbd8f55c1d1d7d25d2facd28a19d16a955cc619c4005b6a984d823933dd5257bd01522d3a7f8b89ccc3385363e030cb0cde9663c76a2891d48d89234b3ea0a341c23ad8694d10cacae7654f683cc2aa2153f13f9da4991741d9eacac7ed6e4ccec64abe0fe79a71ba261fd009936a509d9534f39a3883fb531e44c904185d960be6029f9f0bb0f12dece5638a41995e45c17ffa51ca6a1b907405ba4f180113f0bed2573680644aea),
  (54,0xb526ccff0f72e2cf779b1b221f7b29755b5087862c54c56367c6bcb011221c0cba8abb45dccdd082dad9410ae8cb8feb163a9be5335eab20006043dc5ea7a539c6f4198a8b4d09c8195c69e0a0b818e773a652614478b27a94919f5c32e1ea3f892ad94ccf68b3b77928914aa1a7459fd5c5968207182749c2b9f5e5b54312cb678f406ddd00349d1db572f988fe7001cb33c20319ae536124b64a2672fee5ad0a7498b4bfb4800c7a5e7dfb328dcf8968c3546a5ecb655eb7e4258e47946b7a1efe76724d7805b361624925271fb817a724523214abf1019041010065e5223cec62639f9558e370bb6afc87a34d35be9891fe8c34770ac3a0722cd7a252b1cef8a39284afebf2e24f8cb9a6b9718845052654ce5e1d366f3ba45628657f3aaf2531e1590262b79ccd8471da44e422820e058ad3e137682929fbcc3b4ca0696390e623cc80ba2b36684591ff41ce1ee4f007ee8642f9cafc9f807e8ae929d27d1d327ed9f42df0e828c6c91f27b587e52065971e9e22fcc207ae799a302d391571e2f5a079827d277e230e9826ef5dc221edb541ac763069b3b84805d567504ab052b7484c40b470091cec4db68b4522),
  (55,0x8ed64c259379591ba5ec8bfb18ee3345dd00305d1c5e8e5de6f4ebc8ad3f06ba4c0ab13afc403267cca237674e764082c3f28f6aca255486ee639bc7e4750bf2d0b2a0ebce1418a7836780c420a52856a59838324d6b56bb393046d7788f2ecc605294485f830fc02fc9ddca60dc7f76808769f15efd1e28fe61d0cdf6a5328a6776bbe6292fb63fd7d7be29d8647784af60360c2079249e8896e70f76ec3ca24e294134c878686fa3a05a4aef1ba5693e6e51dad30abed6c1abaee9e622019da75073e26b79392e86588214f7fd5cd7f2f029a3d6b947293d254c9e71be5586222052e1dfa463541be1c08b173d13f6037ab96db192c276e8d0742858170db889faa3a238db3f4134e688f3b61b91d42bd7ae6b72a9c261f4eed55f292adbf149a7b786674432b3496c7263c3580686e982ee0de72cf61f98e1cf5a99bd2e67e1190b331ce6239e526a65803251a0126ac98fd2acfc82fd9043bbc8161f631ada0625d869f62a6dc7372eaa8c3e77f4e90af818507a036579a43048a9abf6e6aa5fe1ff3c123e42be67d2e7db9a817a1c3ef62f8d9aeedb7ed88a01a5d310792b48860b90fa95d6dc4656f7f53f5727cf2d9c832872f9b9),
  (55,0xe140af075f8d3bbf4f6dbb1fca67784694e99bb9e6e3f3a6ce1660ddaee2081114d63b2c145fe7d23ab5f57dcb28f32deb270bf57b13eed4c9002535c58ba68d559f39c267471c4b9e3c3b3e82519b9c44c58ced007830dfb799ab1145d37001b2f8eda5e53cd66538c3f41abdcec901f9537f8b158f2a0c2a59df8b18aaa5c67c00ee2616f5ae7727fc35da1373dfe9d83f5d8a7cccfdf026aedc8ae525df9e85006585afbde1d376cd3c51791226a6ece4baeccb1478df813dcef7233506477b88d6cc44fc2116e7cb3adc824cad7c69d17bca77da53a860731a3cb35f51ff13c72b64334d7f134dcac3592b244aa5657ca9cf51257b4ae566ff8d2b9115a33d1a57e2512af7e8174366a4d553c9422b10d3a971bb3c96e1df507c2d024e1ef69c328152a607052eeaa607fba10a4b02fd73b5f57470a5b5f27d4f2897129a55bced509ac1156e584fa010d1217ae5d73ddc6702f06bd677369617fe1cf4e5791b889c06b9b92a98b821de334f06849b0af8e657efe4d579a5cc24a419f08be59734ca69fabb092c44853f6449aa5446b516651c4ca0183695c6f8a92f64bc484b93123d6f13da0132a438a27af07693c7edbe1de4c729),
  (56,0xb19c503d275139b059d7d70bcdedaf19a8eb4ee5e3addbbf52f1be21aca016ee7f75f9ab66aba5ff76f4aa2f7968e7dd9aa8fa7c2e0ffae6a7c7aff3a2ee3aa69710bf1257a9a5689a9d092263a43c49a15e6723a31219e7086668a1ea07900f9a56a0c40ec581e00d9fa02bb765b8569e7e5a9cad9f6d9d5e97b32b7bcd9c40df3f8423c79b252d8d22f9c49a0b7eee2d9f0898f3cfbb77bcc597de1c5476e36096ca611f367fb995b89a884be64f94a8c502ca741c939add0837c4fd928edf187fff829184c7b9ea35fb907c93790cdca38f763ee8c254b88e71c6a21d8c678d6f27445eb35a8c6e5d74e803c98b6f65df329fe78a723d34c383898976e02d2089de887d4b85c5871387857c021975c7868f6e6b63b81f859b1f90c16c6184a88c471ad4eb83b7b16918d36982c88bd71a772281db18772a9e3c80ef5434f5a9d380053c01bf44c37f1cccd4583d037e3603a9146f6b7d50dd81c0c5c77c6d576599471a7b8b6e613f39e47aab1f86af585979cc67ed38165c78ef44b16ff9277813b2f52c00777739afdf7621257661389c83d106758a4a5daca3f874b4e25960f9f573e0fdcb20be16730e99f3723663723db417d8e44d716e4982cc75bf),
  (56,0xb1a2bc2ec50000)]

def smallCard : Array (ℕ × ℕ) := #[
  (1,0x1410451050451456),
  (1,0x4001145101044144),
  (1,0x4014104410500504),
  (1,0x401411440040051),
  (1,0x961205a043105041),
  (1,0x8b323cb661144a48),
  (2,0x14855444444508551055214154411001),
  (2,0x558155d0986585551551506464494844),
  (2,0x968a67285f66955e5dd516019b614a55),
  (3,0x85b2dc8d968988865a4da6534994884d23112944494516c8),
  (3,0x7152ee4ea8e432b71352351bb1a8546e969b84b69a6294d2),
  (4,0x8466567365443776636563246763457247457235345254465533272426433354),
  (4,0x8a58a6959989658997958a778759669598873667964855763776797436573556),
  (4,0xbcdbbdacabbdbfabddc9bcdacd8899c8f97ba7c7d9a8bd98b7c89b87798888a6),
  (5,0x952cea4e71a462f93dce8567383dd5751ae851cf9498f9320c83231635d472d88725ee6c1eb631cf),
  (6,0x8607db7de75955b71a79875661479961c6576936965995db49771765565a6105536d45944d74904d55526573935944ce),
  (6,0xc2a9acaeb9a2ce7a23a269a4927ae49a88e8a27a2292296386689e8a49e06e18e386285c82279d79f6db79d79d75d5da),
  (7,0x82fe1c16f022bc76fa0bc6cede3e78e9d4174e59406eed6bc62ed9b36cc1a336ec9b3668bd92a72c572d68b1a2d4ecd6ae66b99a25aa932d),
  (7,0xc982ce1b98715cb37ae5cb3672dac34ed58ab4a8d5b152952a562b4c9f4a5529b567c599325cb9f1e7498d323c19b061c9830e2bf9705cc4),
  (8,0x929191948d948c88979489938e898f7e807f84888e808082827b8e7a757d727b837b7a7e6e737a6f7571746e756e6f7268786b6c715c7470646c62606e64685a),
  (8,0xe7dee5ddd6cfe2d2e8e2ccd9cbd1d3d4c5bcd3cdb7d2b9ccc9c1c0c3c1b6bcb9bbb8babab4bdbcaebaa5a7b3b6aaa9a3a1a3a3a995a09caa9898a0949fa0a19b),
  (9,0x11085c5df10287c1a0b0b80bd9dafc733f1c30878395f5017239dc8f0)]

def smallLo : Array (ℕ × ℕ) := #[
  (26,0xcaa1e6b2a879acaa1e6b2a879abaf3612ebcd84ab6569ead95a7ab6569ead95a7ab6569ead95a79c402da7100b69c402da7100b69c402da7100b68d9045a3641168d9045a3641167f373a1fcdce8710cb19c432c6710cb19c432c6634668d8d19a3634668d8d19a3634668d8d19a3562ce9158b3a449548a125522849548a125522849548a12552283d5e894f57a253d5e894f57a2532231c4c88c7127544d49d513527544d49d51351d8b788762de21465c7451971d1465c7451971d0cf97a833e5ea06d5c381b570e02a4e6c000000),
  (27,0xd57575baaeaeb730e08be61c117cc3822f987045f30e08be61c117cc3822f987045f30e08be61c117cc3822f987045f30e08be61c117c333d7d8667afb0ccf5f6199ebeba4125b74824b6c55dfa58abbf4b1577e962aefd2a201c854403909fb2f873f65f0e7ecbe1cfd97c396f93a12df27425be4e84b7c9d096f93a12df27425be4e84b7c9d08e6982f1cd305e39a60bc734c178e6982f1cd305e17ef80c2fdf0185fbe030bf7c05f6996dbed32db7da65b6fb4cb6df6996dbed32db7577684eaeed09b55816b6ab02d6d5605adaac0b59543cd32a879a),
  (28,0xa4b8fdaa4b8fda9fb6b2b9fb6b2b9fb6b2b9fb6b2b9fb6b2b9fb6b2b9fb6b2b9fb6b2b9fb6b2b9fb6b2b9ac188c9ac188c95cf15695cf15695cf15695cf15695cf15695cf15690e4f4e90e4f4e90e4f4e90e4f4e90e4f4e90e4f4e8c037278c037278c037278c037278727db48727db48727db48727db48727db48727db482556c182556c182556c182556c182556c182556c17d8c8047d8c80478c6d5c78c6d5c78c6d5c78c6d5c78c6d5c78c6d5c78c6d5c78c6d5c78c6d5c78c6d5c741221474122146f60f696f60f696f60f696f60f696f60f696f60f696ababad6ababad),
  (28,0xdd5da0edd5da0edd5da0edd5da0edd5da0edd5da0ed818a45d818a45d818a45d818a45d818a45d818a45d818a45d818a45d818a45d818a45d2dd94bd2dd94bcda48dfcda48dfcda48dfcda48dfcda48dfcda48dfc871bc4c871bc4c871bc4c871bc4c34324ec34324ebe16b1cbe16b1cbe16b1cbe16b1cb8ee95db8ee95db8ee95db8ee95db8ee95db8ee95db8ee95db8ee95db8ee95db8ee95db8ee95db8ee95db3d3fafb3d3fafb3d3fafb3d3fafb3d3fafb3d3fafb3d3fafb3d3fafb3d3fafb3d3fafb3d3fafb3d3fafaec7ab9aec7ab9a9bdd39a9bdd39a9bdd39a9bdd39),
  (29,0x9fc6753ce7c23c273e11e139f08f09a2c287cd16143e5d85b65292ecc894976644a4bb322525d991292ecc891d0f0bc8e8785e4743c2f1e195948f0caca478656523c32b291e195948f0caca478656523136bc3189b5e189903e44369caea1b4e575083103d841881ec20c40f6106207b083103d841881ec20c40f6058c82702c64138163209c0b1904e058c826fd63f8f7c01b5fbe00dafdf006d7ef8036bf79532f83ca997c1e54cbe0f2a65f079532f83ca997c1da9d558ed4eaac73fc62bb9fe315dcff18aee7f8c5773fc62bb9fe315dc550c40e2a8620715431038aa1881c550c40e2a8620),
  (29,0xeb322dd741b62e3a0db171d06d8b8e836c5c729f1bb394f8dd9c48e388df50bc76fa85e3b7d42f1db8b92aed9692e56cb4972b65a4b95acf01c3d6780e1eb3c070f59e0387a71410dd09ccc966d82def2b12de995896f4cac4b7a63edc07f1f6e03f89e7df5c20d332e1069996fca092d7887df2bc43ef95e21f7cae5893dd6d02884b6814425b40a212da051096d02884b3a32bad9d195d6ce8caeb6746575b0c77c7d863be3eb7b41a75bda0d3aded069d6f6834eac54335562a19aab150cd541f7c6aa0fbe354ad459da56a2ced2b516768a5d4eb452ea75a29753acfe33a9e7f19d4f3f8cea7),
  (30,0xb1c50832c71420cb02f35deba67243ae99c90eadc2265ab708996a772e67a84952969ad954da523c2328e46691a3919a4688012b1a2004ac681bf5afa06fd6be7b80ab79ee02ade7544cc79d51331e6f0bc649bc2f19268d5a1898a83c3662a0f0d98a83c365640629959018a650131809279d3d243bd0aa8f65132e3d944cb8ddba8de376ea378ddba8de314dac28acb92aa251081987bd14f21ef453c84b09d5212c2754832b33f60698d3881a634e20698d3880227915fa7caa47d1c4a15ee6761a7b99d869e86039c7a180e71e86039c78974375e25d0dd771724d5dc5c935771724d5dc5c935771724d5dc5c935),
  (31,0x8875b9dd0f3ba17e1b1872bc2f74f048517552b06d25f860da4bf0c1b497e18292c1d3037909360399e1a40084ec67f3af456f9751d39ef9526a3df2a4d47be549a8f477e2d1e59de39bbdf77e777beefceedd62875d50f1c6ba382af8739d1a82e3ee1fd5c7dc3fab8923c007052175adeffccc9bab7959b6ee0a576d0a748ada14e915b0e4d9db5b414f26a974f22d38d4d01a3d8c15347b182a68262010ceac86819a1a68f33434d1e66869a3ccb6f1d659067881b1a5a0a1634b4142c4fa1989838444a3009a53760134a6ebe8bd36d7d17a6daed5f2095cdf10a0b824d9b57049b36ad3cf2df5a79e5beb35c073566b80e6ac71420c),
  (31,0xd43f8021a4ea9a3b46419d0e855dab4cee2ba699a34519b3468a3365a93610c98b1b09914f51471b84c3be2ff1601c355c32386ab86470643d30dfe646ebbfcc8dd77dd585b6f824b295db284b4b8c1869b6fc121c2d87c4795a9f4481b37de53f637b6086c37721dd7ff09d9af1e924d5c7e893ab580abdd561bd9ba9061a37504f3daa9d2563ad257945aa3d14edb4270ca2a816be33cfbee1f39ea0c1293d41825277108eece73dcbb9b2f4beb365e97d66cbd2facd97a5f59a53e693313b0cbe5f0a2f84b06816e937d58712546021243bb01e4877603c901509631e77089e3cee113c6c4a20b8bd769d315fd60062898a7644a6ebd6),
  (32,0xa71c6cdda537405da4be10eaa352d1fca1e7e303a16f0387a004b6259e9aba659cb883019ad6b9fd996db69e980502c5978ce1849624ce679534f7c994bd27bb9445731e92670f3a917811d89100ad9e9100ad9e8f9b21588f240d988dbf23f48cd169a28be3e67a8a7ff516891c52ae882f70c086cc6de88656327f8569f1cb8407e277831c0f1f8230730980cf572a8059bd767f6ebeec7e83f59e7e0eabc47e0eabc47d24845e7bc59b5c7adbe1ca79f25fba797db8c677ab85f676c2a16c764e49c375da0ce874f1c9287409bbbe723a0e5671526ebc70debaae706b20916ff7a0916f10d5276e9d89ea6db728be6d4412fd6beb22c96a9284316a1fc010),
  (33,0x82312e6ec0b883c3601c42a3affe24f737eb1b3ffbf38eecf9f6ca0de8f8e7b9627af5ce153d3b476d9e6df6306f0f485f077fb55cc3b7ed97b1d8fe852cea84d57674456add3a031c559cc269d74e39c6a227111192eb82a13215bd61badaddb55d476e1e36d2b6d05653db2973b2ed7564f976aef53f8b5391b6a5a5e0c99ad179af886801a616b364f6ad99743109cca2c1acf6499ae86b1d0938858d8c4b78c5ce0bfa61ef23b1309ab10c181ef2390be8d700b5f08f5812f27eb9a977522584ba3779505c63183c2db68ee216cbeb314b5e492fa5a3a49122cc1383e1641feb4cb0a0e56c57d633132b8f7e4795c7bf23cabdc574255b14250aa9bc534d52047bb2a80f3a11),
  (33,0xcda3a87265c3e87f329e8729991cbc024c751f6016300d16eb11b97761853085d6c1cef338601e52de2fbb6a7957bc3c936bcd655e15e06ea066e8e96d2370ce83adb6d73535daa3bdba6d1ff1d7765e162a5b1a463e6580af9f1abd3b936d5d94975cadc150bc561a1502aa994c8b551b16134a812988553855788a9704403347e7f1a0a37056885134a4622827545213f2d64989e4eafbdce41ec8b670036ff33679120599f59854cc98cbc9660b1e27b2dccab8a9663fcc14a8f3183250687dd9262c2458919050364825e45ae3c1e19f11c8a42078d82e47ec680c12762cf42e2d1577c03689b9bfb9449c657d21ed8fe8d0d6986c685f3cef5429981ca211c98621066331ad),
  (34,0xa1bf2a9b2828dcdc49f4113b227a4018e89d74f4e62704d90629b3f6a05a6806c3bd9951505ca60504f2896d715b5256f61df49481060264eb8b9a192fe9d7b24797b32490aa6489a3dbc69778e7a114d634fd0ec28c908268e2de477838a1c2599624a0398f883427b3e1c7680d7862a1a20e15f1299f8443ac5720dcdb06282a35547205adc28180be4cf09fe1b93097e724d625f577b5a17c6c49719f0133b057b36026c5e99d7db179767c7e1e10411027772dd9e1dba627a875d719a61d4aed8d67480751edce43901d72c3b54adc974ca6b716e323c9c1fd87b36fb2d8d3dbb11a2d86d9216769b2901bf96c1c198a5aed8f0866aeaaaf79a904a67869540b459a3ba01c46845660e59e71b900),
  (34,0xfe9809f13f3fbb13dfb40f0687e5788fcbf7c5ea30fd8b7f369f44c3e867cb67c595f11de7e17beb09403ee15b4117b1fe3e14ea9fecf8ba4298313e6e1c358795c67d49e3dcf740787fc593ae0218f38779a45a25dd1efa85f6e2f3cb5d9d44ff675fe229ded68ad58a353513e3cd2f9983bb4756b536d0b1f9e1b3da83935ce2260cf331b73374cb4af6fb324a8360fc7e358fb31b95bb67c556b8a070fb21953c2ef2d42b04f4c256c0403805ef9ab11e0bd260160eeef5b571ba9d2e586e4448e32b73d71146d7e793f5b4da831f6cd3ea34cb254940e6c299e719af87f4f26b917760dacbc7ef0eae7a7fbbaaa4ace0ea6aba8eaa86a0954a9d341c52a6303bf8a944ea18aa3f74c08a8a5074de),
  (35,0xc93f8accf8fc26fcd71970f634e25854dddc3a0c1eaf84392efef02b05e47df9decad4bdf29938778df083aeec9ae6f25cef1519eb8bc762516ec21f8cad8ff0e9eda98f8abfb4244f91365e0c0fa6c571fd05d7f7ab5bdae826ffe35a9ebce06b0bec822d591b1f35a991374cb510a9405e9c1b3a53d3072f4dda50302e5f47a35a1fe89511d09d0a4be94ba02bd87a13daaa237275fc20244e4d806f49b7e2bdeb34513bace65144dabcc0af3d679732b07cf2c07e781e54843f61c9efeea5a929ee5beb2378fd8d6431d9c0cc7dfd2b378e471f5cf1a7f7dd2e31c3d2dac5c7c3c918af95a8b313e57885625281fdec41887b52872b028850c6fb4c6614333244c1fa51b42832755d7b048f10066059f8f58c0319518d),
  (36,0x9f25eb4749dd67acf19c916bfd19b56bb5fd9a44d4819990a8f70397daa1b0f96b507cef95b8187d794e3c5db193d2f836a92b8409f691b1e7e16908366d228f918fa9a8e6d88b338d90253418c9ecb0c98bd5cd4a18aa884b0389ad9e35188bcea8a987a4496cd86a9e4d9f85c3b043c84bfa1f368401b871982fe0445d82226a8878146f6ff7804dc1fea7f68a49eb7e5bdd6847da8cd30c7cc42779f7badfd8af7ac9a7a0779d1a222179016ffea7809c14337708575e1761ae4189757cb309974ad370ca73f19e99e72e7382e372220574b714940a5b7084534876fc95f9626ee7380406e3659b4a6d993e0aa6cdece31d6c10e2bff6b431bc736a92d98d9699e3732b68bd4ec656834808a7677af73d966a44880565e140c0965281a4af),
  (36,0xfa7bd7a58f87f1b728f6c23fa86f53003eeef35e91ce6f197fe611efd1b59d4ee4081bf2ecd9c433ceac000637e92508ba5e77fcce85e60f755ede46ac46d5e2db5e3cbe14c39f8ddfd256169de58b0a8ddcbfd6777dafd57ebbd9846ded7d7f6d554fd654950bfd4e6d9847d34523fdfd1a3b3cd7d00cf6fb7ce6c11bf7cd09f0535cb9338961ca318d1c1c8b0ed252c7455451ec5eebba64c4647c456c303f7deec1cd20830c06d120a6bef88c876bd653f85bbc1a8d43bbb03b5b51b9af2054eb846237f4b6dd6352bb58979b0db42b7e167b2d806ea8b1b82f8ccb06f70eacaf12616e0adde96d34acb5410a3ab81dea13aa4472f4da9302b46ca81c1280fa6e980505a5c158820a48f2e760a3676b418a23fda539a1187bb54a02e61698),
  (37,0xc59c7d83f621af6b5270b6a7177182d2f0680c00391651df6a7517cef5d3d06e777f375664bab02c2aa5cb6277d3ae060bf9c16d67a8542b56b160c95a21b351dacc022670b6370cf875b0658ba91d78ee8f7ceb784dcb5359499d8e9ab426ee0755033598a2a3402f5174f7feb10ba663e79c5d29c7db0ee8fe213fe9460880cd4a1bec3b56505a8eddae7dd5d0d313cc29e1e49d4d5629e4e14a8299a6c979a68d341a17ac298f9c3ff14be88a58325b0e25cad2b4139aba947ddf1c249b3099b0249a55db9522b94a9bc907b156fa47a4942006390955f5d1a97840c28c5ab1db8c5a227912629639ab631285bc69188526a3e243c113c9ca19c7f2d850b03fbe9a848cd1cda41be95e1660a213df5f02f203e3980c441181bfea965285fbd8b3cc6fc5916431),
  (38,0x9bcb803f866ab3505b19999c926c6626bcbe4097855ecfca59f90603a9569019b965144422ab934a6b117e4931f30a391407335b640e9162c18f343fd70638dbb06ed8d39bf054e306a6bc0e8b1ae3c6b2281dcc960891be7a6ce207296f118723362d4618c9b1a31854a45d69611945cd7b8374bc28f209f02e79c818ecd6382029d633ec7fc007d569fb6369d7c7de0e8eff1f3bafd4cc7c18df4921eceac12787a5434ede9e611587ce789e21fa29df1862bd576d7c24fa5d7e9847ce753923b905d191b2b75738fd6a285caf8b4f5d71eca46599c440440137049f2a59dbdc1b709b6ea4fa1cedb788052c36d0e733c5db123bc2ec6b94381ae1aaf9170236a09c74109a53f60528688562013d9f44e0a486717a043219962703ff65aa4f67ad936bc0a216427536c298e27aa7c2),
  (38,0xf5c4205013d046ef3c8f2628ffe2bc2ce8c8b6eefc0c220bb565f3c82eba266777ba80d233e6e870427fdb9ac429018e4faf4d9438d96a98abe1b30a7323803dc2b42de7ad8b43f73531aa1fdb6118729f679eee127d87188774f5bb34d14bd55c91b44f4eeb950ebd2429e3faf432a3b46bcf4cd7963f373d63347cc669a33ff2b197ef57c960f9f1472029b2ccdc69ca99f23153d1fc5ec3e7c9d90b09a48bdf0c1020fb95efe7873283be2eb4ef46f3b891d37bb9f33b552e8f052b84b8f92ac202de93fcd66b65ca5f646d42f1dec9b3cc85615ec9e4944ceb13a428342bfe2a81cdaeae91f2deb6066eaf7ac268c399eabc5118a6a9b947812aa1cc2838fa769957d5e986c4df77a4d84b071e8ee10de63a2815ffa6e859dc0fc3a0536b290e7c5d547619df826b0567336a2add),
  (39,0xc1deb70e4180f50e4ef6fc91a05b6dee1d89116bc6f7c92ad764c7a28d2e79fbe66e5c464deda4b74a0ca3096bcbca1f92d22c9237a59a928c318b205be480d619d97fdd6be3b59416d725ff5079ad07cd47cb57b56dc4b2aaee2ab2454bcb524caa8409f5f2f4e531b31ae97a5f358dd267d75118a3991b884944ce8a9802850714a64500efa03c89ef5bdf84b3ba177224272f24f9154dcfbd361a9a8715ca5532d7a3886661550436ccb9de8ccdb96228a88b72a24fabb2e4fd3fbf9ec96c96126991d2a1d5b721744978b63f05d9fbd4762f46ded8db86eb535194d2fc6b22e9bd09ee45547b09ae89b41fdd6b1184db57361f3778f59c36cb91bc385dc2ba13f09f9fd33ca1035e9c6941920a881a8225e278a90285764732017ed34323fb86f31247e9411c658fb4dfd1519f2e2415533de463cd62),
  (39,0x73e60242bee622d7b05dc9036b537f8b38436a470a584c5f0dfb89f2441bc245179f371e7cbc4e6d71c25808d943f88e57af6869050358d708cbb6a62c0a779d33e28811ba3b257e4f7414902676e77ab43ccdcd5c524e6b97d141a6572a18a920c6481b453acc7760a93178c2b69a3cf12c3b9b2a61a87dda00)]

def smallHi : Array (ℕ × ℕ) := #[
  (26,0xcaa21b72a886dcaa21b72a886dbaf392aebce4aab65982ad9660ab65982ad9660ab65982ad96609c4058a7101629c4058a7101629c4058a7101628d906d63641b58d906d63641b57f375e9fcdd7a710cd2dc4334b710cd2dc4334b634686d8d1a1b634686d8d1a1b634686d8d1a1b562d04158b4104954a212552884954a212552884954a212552883d5e9e4f57a793d5e9e4f57a7932232e4c88cb927545c49d517127545c49d51711d8b84c762e131465d0c5197431465d0c5197430cf981833e60606d5c801b572002a4e90000000),
  (27,0xd575a6daaeb4db30e149661c292cc385259870a4b30e149661c292cc385259870a4b30e149661c292cc385259870a4b30e149661c292c33405786680af0cd015e19a02bba415197482a32c55ea2d8abd45b157a8b62af516a20269d4404d39fb31f13f663e27ecc7c4fd98f896f95ef2df2bde5be57bcb7caf796f95ef2df2bde5be57bcb7caf78e69a611cd34c239a6984734d308e69a611cd34c217f00642fe00c85fc0190bf8031f699ec3ed33d87da67b0fb4cf61f699ec3ed33d87577862eaef0c5b5588736ab10e6d5621cdaac439954436b2a886d),
  (28,0xa4b9217a4b92179fb6d599fb6d599fb6d599fb6d599fb6d599fb6d599fb6d599fb6d599fb6d599fb6d599ac1aab9ac1aab95cf36695cf36695cf36695cf36695cf36695cf36690e514f90e514f90e514f90e514f90e514f90e514f8c039198c039198c039198c039198727f978727f978727f978727f978727f978727f978255895825589582558958255895825589582558957d8c9c97d8c9c978c6f1278c6f1278c6f1278c6f1278c6f1278c6f1278c6f1278c6f1278c6f1278c6f1274123bb74123bb6f611016f611016f611016f611016f611016f611016abad366abad36),
  (28,0xdd5dcf0dd5dcf0dd5dcf0dd5dcf0dd5dcf0dd5dcf0d818d18d818d18d818d18d818d18d818d18d818d18d818d18d818d18d818d18d818d18d2ddc0fd2ddc0fcda4b94cda4b94cda4b94cda4b94cda4b94cda4b94c871e6ac871e6ac871e6ac871e6ac3434e5c3434e5be16da4be16da4be16da4be16da4b8eebd6b8eebd6b8eebd6b8eebd6b8eebd6b8eebd6b8eebd6b8eebd6b8eebd6b8eebd6b8eebd6b8eebd6b3d4219b3d4219b3d4219b3d4219b3d4219b3d4219b3d4219b3d4219b3d4219b3d4219b3d4219b3d4219aec7d14aec7d14a9bdf85a9bdf85a9bdf85a9bdf85),
  (29,0x9fcb8a6ce7e82a273f415139fa0a89a308d5cd1846ae5d95e2329362db949b16dca4d8b6e526c5b729362db91d444448ea222247511111e1f42c8f0fa164787d0b23c3e8591e1f42c8f0fa164787d0b2314103918a081c89926bf436aaf5a1b557ad0833c958419e4ac20cf256106792b0833c958419e4ac20cf256059061b02c830d8164186c0b20c36059061afd650b27c01cf8be00e7c5f0073e2f8039f179534893ca9a449e54d224f2a691279534893ca9a449da9db7ced4edbe73fc7acb9fe3d65cff1eb2e7f8f5973fc7acb9fe3d65c551224e2a8912715448938aa2449c551224e2a8912),
  (29,0xeb4305cf423929fa11c94fd08e4a7e847253f2a70dcb95386e5c4ad077df5fa676fafd33b7d7e99db8d5ff4d97717f6cbb8bfb65dc5fdad0ae98d68574c6b42ba635a15d31a72dd18d0a925b66de167b2b3fff1959fff8cacfffc63f31eb71f98f5b89fc3d2c216d39610b69cafcc4d297898dbebc4c6df5e2636fae5a8e4f6d11c5bb688e2ddb44716eda238b76d11c5bb3aa7d8d9d53ec6cea9f636754fb1b0ce800d8674006b7ceec15be7760adf3bb056f9dd82ac6dc235636e11ab1b708d4228546a1142a34adfd79a56febcd2b7f5e68a72f9945397cca29cbe64fe5c5367f2e29b3f9714d),
  (30,0xb1d9094ec764253b042e5fabab49e8aead27a2ae0d0baab8342eaa7bc7cfa85b63ee9b2046ea535294e8e8aad8a3a2ab62884412ca21104b28200e0ea080383a7bc12459ef0491675843529d610d4a6f4a1ba9bd286ea6912e0598b745de62dd17798b745de567a4e7959e939e504be309287bde643f38e98f726a963dc9aa58de8b5c637a2d718de8b5c63180b008ad80736254120287c8ef2e1f23bcb84bbdaa612ef6a9833621c606c34a981b0d2a606c34a9802cc525faa49157d25f0fdee8caf77ba32bdde884a627a212989e884a6278a02545e280951771fccb9dc7f32e771fccb9dc7f32e771fccb9dc7f32e),
  (31,0x88898e6f0f62ee161b665194300f36c852a6ec306f7d47e0defa8fc1bdf51f82a54bbf039dc93603e2b8ec01154767f4cd500f997dc99efd9f853dfb3f0a7bf67e14f4999b39e5e0a2cbbe7a31977cf4632edf67aa5d54e53eba3ffaf073ac8c3ee40c491dc818923b899aeb77060cd40df1ce8cdbaf12d1b6f529176d188968da3112d1b11c88c35baf61a6aa4e7c6d3a82a6da40dd35b481ba6b683339d0cec663f19a4d7683349aed066935da0cb884bc5909880eb1aba955635752aac511e17d83b266ab00f5271601ea4e2bea23d917d447b22edb66be5ce9d3fcb83a13d9707427b2d421aa45a843548b37057c966e0af92c764253),
  (31,0xd463a77ba5321b1f46cfe0ce8678b42cf05bb3d9a79916b34f322d65ba54e6c9acf5c59192a3271c09d63e30f9f10c3763cb986ec797306c44275ff625aabfec4b557e14a112f8a228c5dc1eac9b8dfc0736ffd3332d8f2deb5aadfe7eb39af4e963b4b5cac3e9154580d313caf3ab2b15cb66c9eb5efb6ad56f5800a920efbd508488ce9d8f38d52648615a3eb015d42a3076681cf9724fcb3f719eb94f673d729ece7772129ce7ff6609b47235d368e46ba6d1c8d74da391ae9a6b8ed931699f5a5f669584b11de0a939380352571effa441154748822a8e902a72691ea182d63d4305ac6cf141f8bebf47316261b2228e9682c4b0ed1c),
  (32,0xa73b9a28a55604eca4dcbb1ba37130b5a205f5c3a18cfcc7a022625b9eb8190a9cd5797e9af3479a9989f5039820f5d097a8bb4596405bc0955051da94d867fa9460995e9281ccbe91929dba911b2084911b20848fb548428f3e1b028dd8e4518ceaf6498bfd3f0d8a98fefb8935124a8847fe8086e4b060866e5bb28581e818841f8be7833384f38247b4e780e64fc180709d777f856d6d7e9a72497e250f577e250f577d3ab5117bdb7f327af192087a07dc0079931cc077c0881c76d77252766301df75eeac0e7506360e741df608724de2b871660fce70f241e9707e8fc7700af7986f23fb806eb097c16dca053b6d56d6a16bfd9b646aa4b13c6a31d3bd),
  (33,0x824a8f7d40c52071602283a7b001421e57eca5be8bf453c305f72bd9faf9181a057b0dadc9bd472a375e73ddb7af1233db4781297013b8a5f349d95a166eeab234ff745be5b9ba0e531adcc7f7cfee3c857d37126e8bab834e71f5bdb78642dde00d796e33680fb6dae1e75b2eac5a2d77faaf96b03d9b8354351699a631aa2cd1a1d17a68158f9f336eca5a99790d8b4ca52b1aa64ace00b31da123298dd80c3cc5f3b7766201c42130a3ee03d82387044beb1944c5f1afa87af30da54577993106ba5ab26d5c748e33adbf2ff6d6d038790b606e2f35a4b4963acc9a55f96462ee34b0c219be57e6b3592b97aaddd5cbd56eeabfc856155c14cb9aaa3bdad55243a598a82e9b5e),
  (33,0xcdcc665a65d8116f32a88e079921b5628c7796ffd63146c6a712550d8b857d93e4c1f55174603159cbafc4dd1337c0ef159bcfbb470de198518ae97cc9cb7117771cb6fb5e3b5ab5a99dad28ddcb366282157b1c77fb2d81c5f0b6bdc61bc75dd9a5a9ade3a1a0d62b157beaa1b54d951f4051ca833c2aa5395d1e12978705dd482896bfa3908e7fd144a596e82f3d5293f6c3ff89e6ddad8ce515327a707e38c936b627089a13e0324ca7db96e612988af2e07fa519681897eca9dd656650dccc4b2665e1cd91acdf10c8340a4423c8e3b451cc203858d9e9d5fc68e903662d612d5b15ae0b2789d4b031c4a9d06061f43131b0d9e2829860df80c42a6826461230ea4906965cee),
  (34,0xa1df1bb32830cb86c9f6089d5a7abd693b9d94121ce70c8f4a99b5e19eae68808ddc996fa08e660c89a5e96f4eaade576c977f949e668e24f2d981a931bb2be6480b2de990c7056863e2df77c8e9644be6356ce73d8cac5636a2e52ecda8a377e5ea250cde38884f20ed61ce18c758644ad292165aee25845de004a0e35dcac82bd377520614581e80d7d056dfe80aa157e8b5cdf5f5db18f57c84f2ea9f0758f267b4e6efa9e9fe8ce2798e9065de1636ce4778a8ba79dc0473de75ee765f9d50bc2eb74978dcc5ce9f340572da75d6dc9cf7b267184ae969c256bbe36fc8fd0edbb6977816da7ceb61b2e63e146c3187201af2e55806affdb3e1a958e0ba6968ea4e5a40d2d7a685a0f3bd9ec3d5bc),
  (34,0xfec97ce9ff4c04e06fb71c50ebe63a7d25f7f61a10bd97782dcf47bc8b1fcc24daadf14cda927bf6b4c2bee4416b7fb2b698d9eacdaa15fa4df48e7e70ecdd6b9679953ce409715b388acdba3e04d568977a522e65dd4a317936edae99fd9fee8c5f608b28d4d6b4d046b53f7dee6d322e730747fb1619d0dadafa73e4ac645ce4ac66db32577ececb72d2cbb25460a1bc80a908131c31d8e3c57d74967104bf7f7c31574c2f058c975fc065fd7fafa40c254bd4b2fdceef895e9bbac1e1b0ee4d62eb6b7617fab2d876d77bb4fe1d62ecdcbdddab277b2c82c3251b0cafaa8b0d2b9a0d8b1acde8bfcaaf01d902aac6538eea73183caa88b42b3a9db8261ea65107cba94d0f4d6a417aa27a8ad0dd84),
  (35,0xc965a97f5900e30f8b1a0763e7626afc79ec3c5e0d058482e277b0342bdeedfb017da1be16b4cd17926b4ea2ed2955d5dd00c59c5b8dfa34956f07fd222d989fae4daaa3e099b446a9e2f662506ddec5f96764d80877e33aea3c76c35ae0fd186b14278f255a20fcd2a9b1aa9e7514b1a0e69c9b322ed31717d3fa522a386f47e22ca1e89cdad05d0b4387a9a04a9899b3de7a665676753031ce5c8dbd79b9c12b2d348c8d09a658a4a994c1997cf2974fcef6d2c41b5dda54f7362949fe301d292bb2de8b23b13ae96438d630747edb35fc8e629b9911ab61589a32306a4d45d541fea8b143b595141ad986a259265b9c425b696b87453014b0ca3b661e149a595bc2071cd1d8340c64e104c19df5206040564403e0bb1c),
  (36,0x9f432741d9df37da249cae375e49b735102d9a613b5099926c079497f69eac696d0d277295d3b7c0494ff40a7693ee4421792d35bedf91ccd60af909e20e698fac201218e87e6c698daa5d19f8cb8d94df8befb8dcb8ac23c42589c72a74988d64d36187bd7ba0d86c2ebcc885dc8f4b284d853e2c841a4971b831668417823aa8737815f0ebcf8065ae64d7f80692f47e73734337dc043d057cdb763cb7bc51bd7f7ae09e02479e86d2fb791816b1578203c93a771ea5a1e763108dbe7592bc0be74c31bb407407626c272fccd384723777ea4715e8cf8c70997d0486fde685f66efc1901b6e4b1b7a56dade42156cf35355b6c254390c6b57582ff6aa6f6d5f69b2292a068d118ff068483284c678e8868b66b7b39ad65f4892d9653b41e1a),
  (36,0xfaa853403f8ab438e3f6ee1ec9ff55ba0fdbf389e279ff1c304505effc70cd8ee6afada4ed04024a2eae9e5e2ce94eaa738e7a929148e63894afae4939e4cae303f6210e1748fe22dffa6d772de8089852dce76b99ddb24a259dd9ab79d99d81d9f3efd67b1981fd50d2134fd36b2641fd1c970ac7d03270082ce9145492cd2ee8cdacbb7f28c2ca560c15ec8d52bc95c769562a0c61284360c48802eacc3274370ac1f037ffac08fee8f0bf1b2a7ecbd8799d1cbc3cafefcbb25a9830b9d0daeafb867a14fdb6fea473ab5aa81875b44c4afb5b2f89a870b1d8927f0b08f9c590af3251c8aadfe5329aacd4cb09baba1347e7aa6393100a94f1c822a83ad4d0ba7080e9dba5dfb47dfa4ad565afa38560e8fa25d9db47a1360cc4ba04bca8c5),
  (37,0xc5be5973c622bc863a70bf023bdb831554fb3c0248b1be5f7ada02fef656192ff783421c07bad04e2a3dcc61ed2d2e0dfa28e56da6a8afcb58a620745a3141d0f2cc7dcd1f363ae3a7fdb0840b3c8d79e0ead96b7fd407e359856a8b5ab601cda3d511f358dea3b556f774fba27f37a680ce5fbd2aad9294a905422687464139c39a1daebfd6d0688db6727e44fa5653cf9da1909d68c7d22ce224982de6d03fe28f344fef31f9914836ce4bf5d226a25b77b65792b75a40329497e550749bff6174a4a0c1e12522ec53cb89094757d547b12b5d2a396d657291ac93bcbe8c73669eec5ae6b5b7629c5202c312b624afd886a77439c3cd095b9a1a26edec30b332b32284a4417b341ca378a720a7dab525031fe1fab80db12959bff5eb873dfc32cb68efc85e013f),
  (38,0x9be53c576e6b199295799b32fe6de62d0cbf7c979e7498425a5cbce349581c513fe51a6a56ef9362dbd92e49931b31391589457464148fa8cd8f4c10dea6393a5984e8d51428b7e30c7ca0338b321425ae2879e52c38932c9a72620cd823cf8739caad9e19236fae5856091a63e11ecff027838abfb76e0a47a38a381a486182e02f3b74f17fd57928e5fbb8a06357df6104875f40f050077c2dc01d3ded3dbae9b7a68cfaf25e66342b1978b278d42ddf693821176ebd2a711d8393c601754cf3a9b5d1e06e38173a3646ea5cb46698f171fff0ebf5c48ceca02705cfde781be0d5c4a86eb7c3a99db7d2b18536d20fd3e8db16d689bb6ba686eebdab41cc4886a1bd84b3da5872ffbf68973624a99f8bc010a67293af91599a862f7565bbb0ade193b0c323a643877c7358e6bd8a50),
  (38,0xf5eb412563d0e274238f2893202d3c36818091ef222e8b77b5fd87d0aebc80b05eba8a2c1902e8956ed62b9b57d335ee51f9ef74b8e286343be1d738d89780cd84e5fde9e8d975773e0f5154db84582e73682b0df9cd89459229f5c3da9c9fd57eeda59f4f740d6ffd264849bff43b0f5b7fcf6e4d979f37c258d65cc87a209f72b9ca6e07c9818ec71f20ab3a4e3c6bcd50fef15bd06f43c4078e19cf0a22b89fec121655902fef4f531abe4d9e90a2f43378ae0bbbdbb590ee9699cca7b9174cee0edf0bb9bf3b67a63f736d4a54bdf9b3e9e0f6d6ca5936db6b1573b3de2c055c9a55aecb28b18eb6781480bac42c16daeac352bf75a9d51f0f06a23ac1a79a78513cb5698d97d2d1a4f36610068f4ccbde5a29c207026860818297a06dd72bde7cc644dd59e12373db6739e2fd3d),
  (39,0xc1fc79408d81302e0502fd071e42d5ef06f5b0fbc8c7a00b1768617bf22e812452f1dc54862845b7664f57df6c03ea725ed29c0de2fd9b701ff9fb221417bf761d445e822bea7fef36d7337d0aa0ad229a8dc957eab279f2ab58103b654c9dad902a85abe1fab4e8708f592980d17def5274a7b95ea3b28fe70d45011bc3c2856b8eccad01b745e559f0e8833193bd2b77f52735431aab4ddbe4fdd69a9f3d0d293307a08fde61b45df23cba9bfc0a1963a0febdb2a53b713065030cfe9149781c165691e987f7b521a1c4ab2a3f6040964476e2f10cd8dcebcfe4f19797d0b5e2ef3d7024c55f696e9289c9d9256711b007c52a1f8d43cf6c37760b4d185f15601a50a24110a6e10898604dc19c6d122b823a8284a302ae74266601d04a900bfc28cace17ea82c8082fb75ed43f5f3319652ebdee3ce356),
  (39,0x73f78c6856e645b0b4edc948a9016f8bc1cb918f0b69ac5f9dfda92eabfbc67c2ed7f726dca513ed8265ba1fd9650522d7afaa122e73595984b5d6a72f651bcd35e5cecc1a3f25c80e341c82ffbc678a816bf4cd7bb32679980f9abf732a9493b436491166b66c79496c0c18c681ea673133c5a5ad61b77917f6)]

def piLo : Array (ℕ × ℕ) := #[
  (25,0x895410c4aa08625504312a82181b2f2c0d9795e84752f423a97a11d4bd08ea5e84752f423a97270b6b9385b5c9c2dae4e16d7270b6b9385b5ab3e62d59f316acf98b567cc58cb9eac65cf55b8d5cadc6ae56e3572b71ab953ec3ea9f61f54fb0faa7d87d53ec3ea9f61f5312c8298964144aa02a25501512a80a89540544aa02a255014f423927a11c93d08e49e84724d59f1c6acf8e2dc6a996e354cb71aa65b8d5326258c1312c607a11ba3d08dd1e846e8f423745b8d462dc6a30f423507a11a81e8466000000),
  (25,0xec8298f6414c79385e9c9c2f4e4e17a7270bd39385e9c9c2f4e4e17a7270bd39385e9c9c2f4e4e17a7270bd39385e9c9c2f4dd405beea02df75016fba80b7d59f3d6acf9eb37f87b9bfc3dcdfe1ee6ff0f71974038cba01bebbe2df5df16faef8b7d77c5b71ac4db8d626dc6b136e3589b71ac4db8d626dc6b136e3589af79a6d7bcd36bde69b5ef34daf79a6d7bcd369f62234fb111a7d888d3ec44680ddab406ed5a0376ad01bb5680ddab406ed598964ccc4b26643d4bb21ea5d90f52ec87a97625504312a821),
  (26,0xa40802a90200aa03773680ddcda03773680ddcda03773680ddcda03773680ddcda03773680ddcd9c66e42719b90989654e625953989654e625953989654e62595394c5c5a53171694c5c5a53171694c5c5a53171690f536643d4d990f536643d4d98d24a7234929c8d24a7234929c8d24a7234929c895417e25505f895417e25505f895417e25505f858388a160e2281b2f9606cbe581b2f9606cbe581b2f9606cbe581b2f9606cbe581b2f9606cbe57de26a5f789a97a11db5e8476d7a11db5e8476d7a11db5e8476d76414c5d90531),
  (26,0xcdfe2a737f8a9cdfe2a737f8a9cdfe2a737f8a9ca2d9b328b66cca2d9b328b66cca2d9b328b66cca2d9b328b66cca2d9b328b66cc65d0bf19742fc28c7cb0a31f2c28c7cb0a31f2c28c7cb0a31f2bebbed6faefb5bebbed6faefb5baeb5e2ebad78b71aceedc6b3bb71aceedc6b3bb34a3facd28feb34a3facd28feb34a3facd28feb34a3facd28feb34a3facd28feb34a3facd28feaf79b06bde6c1af79b06bde6c1af79b06bde6c1af79b06bde6c1af79b06bde6c1af79b06bde6c1aba9212aea484a7d891e9f6247a7d891e9f6247),
  (27,0x8950ad50ed141a1da28343b450685809570b012ae0e622bc0d840681b080d036101a06c20340d84067fc878cff90f19ff21e33ef03917de0722fbc0e45f781c8bef03917de0722fbc0e45efe1bbbdfc3777a106caf050d5de0a1abbb2035276406a4ec80d49d901a93b2035276406a4ec80d49d161b6ba2c36d74586dae8b0db5d161b6b9383a170887b4e110f69c221ed38443da6ea033add40675ba80ceb75019d6ea033add40675b2dfb0365bf606acfa46d59f48dab3e91b567d236acfa46d59f48da39d733473ae668e75ccd1ceb99a39d733473ae6),
  (27,0xbae046171f0966e3e12cdc7c259b8f84b36e20a4adc41495a942d4b3406356680c6acd018d58ac36eaf7078f5ee0f1ebdc1e3d6c442ead8885d5b110bab6221755d04aaa9b8a574fa16c697a31ed2f463da5e8c7b4801b6690036cd10c780a03105b40620b67924734e309a69c6134d38c269a69e53ccc489c7989138f312271e6244e3cc489c796a92412d524825aa4904b5492094c1105298220a4b63f5496c7ea92d8fd525b1faa43c3adc87875b90f0eb71e11b523c236a46906538d20ca71a4194e2ce2ed459c5da8b38bb512a15aa2542b544a856a),
  (28,0x829a77a829a77a81a684680b291780b29177ecaad27ecaad27dd6bbc7ce2cac7beeda27afae9f7a06fa27a06fa279130b279130b2781f1d0781f1d0772b221772b221763727b763727b75432de75432de744f34a735b3bb735b3bb735b3bb71734ba71734ba707f5446f8b5d36e976676da37006da37006caf7a46caf7a46caf7a46bbb8586ac791269d39d168dfa9668dfa9666f7c3866f7c386603d15650fdf9650fdf9650fdf9641bef06327fee62340f261401fd61401fd604c1f8604c1f8604c1f85f581fe5f581fe5e6420b5e6420b5e6420b5e6420b5e6420b5e6420b),
  (28,0xb9df346b8eb44bb7f7556b703668b60f781b4279bfb4279bfb4279bfb333af3b23fbafb14bc71b057d38af63e05ac8807cab94154ab94154ab94154a9ac328a8b8418a6d0604a6d0604a5dc707a3f491aa300a2aa20cb40a024d7aa024d7a9f30ea59e3cfd79d4907c9c551269b611d69a6d28b9a6d28b997934b988541197914dc969d5ad95a968495a968494b576793c185092cd93f92cd93f92cd93f91d9a418ff1c518efdd608efdd608e09e7c8c220c28b2e1ec8b2e1ec8a3a2738a3a2738852394875e42a866a4c5866a4c5848260f848260f838e6bf838e6bf829a77a),
  (29,0x8662ca042b76e6a13d390b08f5d768386fb1c14985760a4c2bb033e37080ab2c8c0189aa1fcf51c6fd86a087d556c4beaab625f185eb2f6db1367b6d89b3d79c8c5e9e6664f217648779dcb8bb91ea19d8bf97aeb6bddf74c2018b9e70a45cd506e0e5b4454726029f38f318bdc5b0e4cdffca1b6f0a610b74834adb859c76d95117f6c2e94eb5605829a91ae6ad3998686952c9fb4a964fda363442d0bdb0a676ae7333b573999dab9ccced5ce666f0ef732fe8029960c23ec91e355632135db1539f9186cd488c366a446139589305faf9982fd7ccbf96da65ed77b8af2ec175778e29ebad3247),
  (29,0xc5468e861af57ef0b92e1b82ed9cec008e515fc7766af88412979663a2bacb3e7dc71b05addd5ec16c0f22fb58d992da0fd86accaf041656392ab237d1d5827fa52bd700d55dc415baee20add6ba1152b3e8ab15718878aa9854d54d2332aa0da04f4d912f5a5d4a70d2335f528fb31af45f1ae9a18af0bd04b81127e8c4fd3c6a53c9dbb3164e63a0666f4d42536b2b169b5958b4d32b4da63de0f730072b7970fa80cb4ad7ba52b73772773bae933fe574962f6d64747f9d21bc1f58ef632ec701227e362138f1a1cab28c945d245d0364e2c99d23146509a89b88d2c42553661b730430cc5940),
  (30,0x902370223db1ebc8e7889be37fa4568ccda2b632429928bd9b14a2aa3107893adb5623038988809ed3e1b63ff5865f077a15ac5cb84b421da0f00c1e82cc3f7e0a3d0d6819b532e01a99437fb37015fbf1ed97e088ae5f63a4b67cd79d95f17693c7b69b409e9d70e379becf79e5135a57850e52dde67c1c76e2fbfdd6c83ef74be1ff5d01cab2738d3235ca6505c725c455dc78935870ee5dd9c0dda316f8073fdb93e1cb6e128b1db56e5cf6ce19f89b0aaa9f6b73b5bda9ff1486a42c915a817349694ed999a25f91e681debe99d9bdd766ecff3198d82cf66360b3d941481864c8240d9138ae56397372d8c74fc7),
  (30,0xd5f0857f50227c8d314ac5b469afccd038d29b3c1f8d1cd99f6432fbc346cb38172f2728a93c8993ab71e9520ec6b1550717e97bac44f76ab0a92345c136a0e6ff22d52bf11beeaf68f4acbc72e3b2ec13e29ba4e0286e750253b8e01742ddc8abbb5c7428ad1655d7b3a26126cab9ba4b17d7fd2bf4a629af589f4eb992b3eacb9c59aaf17504aa94e4faa3a7f55a870047e9ee43a0a6881faa9744a90a4dd38c28eb1268a3325092880589aa10d71128065fab9eab93ae75ea96a9c49b8226e4b0999adbccf6698750c98b6ee3260f3d43974903265b3c299956120be51b4b9c93b639024bfd0f792484f06445d887),
  (31,0x9ec93aeb3baa8b7272914ec4e05ed439b17e5d133cde73264bff08cc0ec45297850fd52ce538e65580a5f4a361a649359c1e9254594de4829471c88b2e9a9003ea7b1de2eece3870071c684c75e8c71162f16fa437e2930c2a44bb5d6588a145410f5aa1aa1b5f6d3431fb145852cefff08ebf15a0efc068c156474f82141611020347ca0036bf13f8cde027e44465cfbd195e1f4c74f03e3d6e6c7ba567caf525eaa9e76ffaabcb10251786e10eeefab31b9dcf481fbb33d5c075b0b48eeaaa7279d1ff11d39d5279f72f358c2e43bc6cdc42dc5eb81afe636fbc02f4dec10f75baa6463b7088cb16d3ba4acd9c05295b11ec4eb5d79cb4),
  (31,0xec9289b9d6862cb7a754905f4245977e6f93f73cb5398eb90756f1717633c1e17e7593c09b02677bf837b6ed74d95dc222ab7b5a56f9b64252626bec2aa4d688e2b1a9f8e4e34dc008469010834d0ef9b8f9f40522338c8dec6652e3b4cb74d3f5940dc5bb21e9cb763c33e4ec69286b98b0023f711b6747e17fd641c20bb6ab808492f2fcbf5285f2d2ecebd0aeb8f77b3f022ec120495ccb483fb8c119536e695496d888d785a78a147b3fd4d11655bb68ec485b2b58077c43af1b02e55b97234ab3d86b8d5c41537aa94352b5303820ea0c9400d39f2d5ba668e3e74b26daca9203e57d1c68231a2990f2f434a34ae82c4951cfc01950),
  (32,0xb16e87ecb05c1016af2b194faddba399ad062a0aabd53360aab37c60a991c535a88e8d3aa75d96c7a65a5ebfa55726d0a4726e06a35ff6c9a27b3deea1a5c4ada0d04b829fdc53629e9c1d7f9d7a66be9c58b0199b64b80d9a7fff9299aa86a9986a510b9794d8089663e217959da8ae94c82fd793d4381692a3427791cdc98990e9112a8fd69a5f8ec423a68e0d29df8d2871b48c15fb258b5f017a8a6b09f889b4105d88c018ed88091f628705e88e8602b1c5854bb84c84857f6483b00710827f120a81a999c08101dfd2804ae6767fd0eae47efb72a87e7237a87d8d7fff7cb807c67bf1cf007afdd7e57a1920397971665578ba6d427803742d772dfc3d),
  (33,0x857a764e423f6e06a0e2b86ad053d0e5181d0abfac07228c5dfffe5be2fe44f87e7e63e0d33ee1e2595f3d7a6ccf840ddd07b5a33c53d3abcb35e6f9f7baf1c2c6d57839a797bbc156151dba8bfeaec0aeb6b7546da7f3a47ef8d9cee991e8e5f7928f724c6dd038c319781c3d55abee05e37996f876020376fd2475b8842654dae35c646ca3d398b60d4ba45adacefecd52b835869e66674b493e5d09a21ebfdacf922a736702daab3325efd3597478c36ca638ef764a0eb7631e9889e58cea55e8c525b47961fa5e85b0b4c156d82e89ea4c061d7455fb6ef21af9309add7a17dfe8bbcbb95c5d5ca0aaae4f032556fbaad9eb707dd245af312d02d25abe6d66cb71aab2440177),
  (33,0xc86e295fe38017b8716ffd2e5893c7322c34ebf2061037253b02fc28e57f3a9e64be9a13985e8a9d23aefaf7dc57575c999b9b00983dc3f876dedd754fe36c77323bb5291e09da0b517d2cbb52171634adcb4b092f35fd7b89c5ceb900f97b5a6ac6acac046906d569b75cea6a851bd50f23492a775df455331b24869580a635488c1e3aa33b345c511fcca7284777bfd403548619f35e8c44f1956f827480ce1d37edb3179b02de95cd1a8167e64e59fd5305d1b049723b3064b140c276549376df285286199353c7a4c92fe66c6457249e120efaec08f9abc2fc75b009da3726998b19f795e08c2def8c45a49a4d229b0662f130ebd6c88aa43a543e69450e1bc036b30c816369),
  (34,0x97252b17258b57681953d3014e50f70ae39345f554a49d11e4091804a23e41e4f3d38f947f6c23ace47898dc7347d6333d9d068beaa9d3e2c7330aa8a3bdebbe255c8573886ac41761e181afa86a8e95ee172f300384d3fef660fdb869e831d944fe097bda90816af9ac6026531207fb85f209fc33452a7e281439df5b51a727c8c59881ef27b0637b077ea49e8e6857e7982a3d4de2f199e077f9f917ddca12fcc7669ae91dd66f45b874cdf44f9d01edc70735489a85ca57b18d71f5ceb39c47207697061b4929bec95c936f06c9aa5b902325c6d98cf121b34a48456c2704a9dae495ba96acfe9ec9a89172536974ff4a9a2ca49686803351c59d0320ab66bf2a3c9984e73dc65737f8dd938a878a),
  (34,0xe4459141b8b214b9fe15a5489b801c182dde9537c0774d9e5a3dbc4ab333693c3402d8f04eb7f5e7401b1d636a23df535f9036d37925ef348975f23d0d289a6f3d45ef28cdfa5dc1732223f88cb4c21c0f27d40f29c8a585d5f1d85df38c628d9c1313d02edcc3affdc4b0981ffb2c1204206aff9e906cbeaf06372f5d9a169bc26eaaa2eb7c33d0b9bd4f0aae24084e1b757837f6d8f59650b504c7ef2cf7ce897b29b2ca6ac5b7fbe3b066f10aabd14cd51ae2375a9eb4162000abe79a552aae9b34ca9abbf1a2a2098686a76c1404e9984d95ca53f78e4e90c32d38a338fd852884dc0bda11ba272a8070d3159f05e763a783866e99d0eac272701e7aca9b177106267e60f689901b64b660a1a1f6),
  (35,0xacc29c82f57589867aaa5f8fc3d4c1bdd4ea8695b68d4eb9265e69909cbe2d29bc9662a43452a834628f50fa87e9699ad07a992a49fdcfa45b3d9c94776772488d94e5c451b59bc85a3d735a8b495e6789096c4c735139497e3629072da9656b25782cb674a765982f93f4e335925fa26d2a484a6e8cc881f5f6b901b5c3251e78a8f023938331a46ba5e8978c8a4566d17211b98a2a9858b944dec349188cd570290ff74ed4e1c81bf61c31bf0292856448c83090a828e20eb7672741685d29581ff0ad93024006d8201394ff43fbd5e4a17ea16d31efbb65b8e9f3d9b9debe153b8d57b5c97c72f50a60f55e75744433c7c58e9978233294ceec9268c1da5ad02d3aedf26047524e5744e8a66c995ce525c52b9672bf27),
  (36,0x82faf6ed9821ec98fe814b304408070eaf0f7f9e45acd7ed24c7927e0cff5177d359612f7c6d6cef07b904bb0e7ab8e280779f67170979279c52778661f4ea779eea44276d5cd3b2760bbc33e754ff7441749cc664a73d3a96cf7310447e47261d7ada7199aec2470e959f857026e91ba6f67544526eaf5f7bd6df85eb756d3e81f296c868d3496bd91485e6b25e3d526a758f29069c3528086913f1dc86862a93c467b1609dd6705d008f6651ab723659e7add364f8a255e644759cc963aa15546630ae8dd462604c60461b2d3e696110cb784606fb70c55fd45aa845f3ae647e5e9f89e995e042d90f5d63193795cd514eb15c3c949ce5ba7e45305b05dc05f5a74fbc4259e41b856594b9b47558be8b1035826fed83578e7ea1856f50a702),
  (36,0xa636b4467a514589b1a3f406f69a2d5bff01a1b98415fa09f42df59f806ff559e6a36fd39d55e93479c439831d9b33336609a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a19a411e1a1993ddbff2983f5df1c97356fd3496490df479553240859450d607293571c1bd925e56374915fd84dc906ae27a38f8068bf38e9e831a08dae515da8cd317cc68be2e61978b0c709958a10cedb9892c0d4ad8851c7d1e87637e377866e889a18595372d784b909c2a83dfb85fc),
  (37,0x80dfa3c7cbffe55fdd5fc79f25ccfc83b870c7d6390d1b3e4503cdf9eebb2d38cf5b094be07a000e4973c964778e9e15d3180cef0d7f43476b4678abbaf363588dd45d6a440e8992cfe37380075d1395c0ca749c7b95feeae24bf424870623f33db7ce548059bb61bbcacdc31a356e6d5750d80b64b9275cdaf6e3d9e2d63c1c54f6a61da84034d51b78a9a3c27d7fad0709c31367814bbd5336765a8a598693acd0cace229da64b51375532022ac2c58d60511dcc5539d39261fcb8fd1b0a86e139d8298c02cabff969ebf5f546b39b2f56a55c2d782a6c8f4bacb9bc5d5cc22ad232e0fd4e6496df92c6e2b5bc1e1315a3ef5e9dacd07bc6f56410513acb0d098cf457cda032aab9a03bb1d5a6e0a15cac08233da556daca09aa6a8813895103315bea75b197b5),
  (37,0xc78695b63631672c62f1349bf85186fb08428c227cb6f0606bcb3e1afe1a34e857c75f2ec9bcee8a051ddd234358ee97ebb541723425030b7d9d7dbbdb4c557d26d566dae7b68403d725b2e5854b1d8d68b07fac1e7f62415e8bb8985ae13d6e08d671f6dfe6aed8861e5551b2ff93a963eecf6541e29fce29c5affb674be666618a4d1ae494d1daa84bb28a5f1214942f8632dba062904a14fa570845678d491a9d3a42a57f19c0f6c9294d7fb51b2a67c53092b31ca15a6797daa6a134b690bfda2572d7d28b298ce9cd493c36171c495f70b0b646fd72b8521833ffb38fc5a39ebc765b3fdca374bb63d319b1ee55f8be3f045245784dcade27fbe6219121e04b4a881d7f8d743986fc6ba19178e2610ab2a81e18471a15fcc1c5c5d99e0a8f4a4b70381e0725),
  (38,0x9a3d983c1664ca297fc9827c70ffa5c8183c6b961ac98df65455c82c194136dd5064c469909192132b64de4459c78a29019e66bb63c82862e48e278762da34c6b4afd8c3bf678822d1fc0d948a571fdf122599b06838878eb747a1e2e00760869fb3c40216dc41dad84ce7b77aa0f9dfb730830217224e087f3b46c813d863bb201732f6857f7d9c2905fa7fce7cc7dc55d7c8df3aaf1d677c119be72dece7e0d527a63cddf35e63c74e1d78bbe2b461dfa86b03c7719c5bb45d92b707a7757d5e4969d2c53240f73e69f70c1cc755ceba725574566dc63bbcb6970c837295dc011aa6886f41f8e085ba037942a6dc1175279b40a90e3c6c43efaef9ae20664486acd906da9a84af9bbc695ac457d5a2904100e67ee9e83319ce372cde6685ecacb9974a9403465222c032991cbabf85),
  (38,0xee2a71be9fb238dad86eaf4cb5a0ba578a31e2e7ca4be33798eac436be4ac4eb0678c8293d83e197acfdef80458ea54de8dc21b7b742d04c7fdb8ce5b49368449357ad897fb5edf5c8598a09d5ad5e39cb50e96f2afd2cb651223457bb97d9cff4f8510f3a2fcba14cd26e936972f113c14cca629b79c724135a7ccc7a7f1c477193bc6a4cc4f6c710870e89ebc34c24efda5bb03fd62898bfb077dcaaf99595279bd1b103b0aef4bf0968ba8eace48ee52c34772b809a4880adb29b0012b58ee7ded6d150163b1b31b4d4abac792d0314b0b03a5eaebdfd94ff9ae4f20bdf6b483b8359abf4cd9b56ab2ae146aa9a2aea33aa1f2a5961a758a913b698da9a1b6a516a232768fe253737a2dc7b2c3a87032f2aea0a89330d67e491fc009e7de2d19a75ad911509c593a954a6d29ecdcb),
  (39,0xb7b130b91f6ce830c956d4e49e0615a002c9011b2c9aa11dd632a3203dac18785486d798bea70fae032a260959adc94d62aeb2a6970d541dbee7da95d8851575071370a7a9c59a3377d2fb1765e8a4d72dbbad4775bab4ca8a7ef6044d0c3a40606a06ffc8e573eb52ce05a791f44a714e9b1600a99c266275313632607ebe683450c89cc8165efdc97fa52279b2de747927257bafd605ca76306bec93eb048ce925d6d0b39e47b623e6cc878b277288ff6f720f11dfafce4ca3819dba4346888ec2e18c1d6efe1b1656d3a89e28ec2b05e44a5c734ad885e7185530ee5e51da61a2438cb9c2d0006edd84b949906d07a6c8b1460bbf41cd9c10683e5a7812c8bbaab0099abd1ddfdbd985d9bf495cb0067db84c080ef9bd398eadf0199cc9d3d98364f1b7a5b25d2cef30ea831c1e2d6cd6d2bbf25fdcec),
  (40,0x8d9194735c8c9d7549b28baafd1a028aba85b03a89cb52c4f988ddbf10d287f1c762ae8707688960861ea039f985376b44538451c753d1836db22057828b286f0a81aa27f09980caad6ffe7fec5943d17f0fe3c0bd7e34ed3e877d5b1516287c8313c8697bac2c1b5b7ad716a4b37a03160e8b7930e224dc785fbe56b77790628ec576c21137d375f52596647529faecd5745fd380b773970b8f9972cf9fd25772098de5167144d3629e70816ed63e6fbf5ceb3b6efe9c2c366e3f2a2dea6d81048d886cc428e1b86c0895a6606b4e4879dd6a953eee7369dd18794069268fdb0d687143a01c67bcd4ef5c6709fce2606657fd7d1565a791bca664f858eb736449f24071639cb99c9862f10ccbe162462b9bf9619c72ee7660f43fb79d604cd27d3e5fa68835fe5f015f59f15e5db31ae75dbac59e3b5d18f30e0c5c7839d2e3),
  (40,0xda1719f383d89f8202fdd72a741abed5b846f27bd448402f75d2dab68142d16fa5419ad006ad4cb8cea080c6a0cd3cc07d1dcbdb68a9d7ca7c19284dc91f844c72c7c54ba340c66d0eefc5c51781827cc3c3e861f0c272f6f459c123f138fbbfd72f074fbe8d091aeebd44c34d00bbfeb65a2dbabadd8e4cb97935e742b839baae1ab6fc68de63b5c13c99ccb48832e69db35146f5a0b21c75cee8b0e95f83faafb8b917ffae8a22a13dad5d3c1a45ac32bab08cab0a3e5f19a9e367e667a8be906a5fa79c10381ba67b2addc8a55c96b968a43f973fd7a32484ccdaa20b5d2ebaa0f41c6ba19fdebf71f99ecb4327fa9db9a473f79ca9df5e829b9bf1b0079a8fd767c299858e4d51987d1343699776624a2596711c799e956df72a23946c93660c936c9152ab926ea7498e9172197b6890779d7f638f7e775fe68e875db703),
  (41,0xa7edc2e441536667fc0ba96b7441d6949212ae098a375738573d12e1dc1a4e8512f2e8b5405e9bed899f1b92139bcf04d97f32273e768fc0737d7560b039adf4edb7bccea61625ae63300f14392f8a1ced8296bfdfdcbf4ade3a7d0ca52ea772acd277562aa6c92bc7f9620c8dfec3ffce43144ca30f1f97a5aad28ed46e42e5c6ef445233233a9e65d9717efc7ac398b06f17861450bcff1a4e24a7b01525107ba68f338753530598c3353450e22160c442c05093a9341e583b8e28452416b19c58d207d433426b022a7cd635803720408d3fad2ac1bb9f9fcd6dc64fb4ac804387ccd0b0824bdfb2abddc5ec8399938ef499d0ea54797a596d90bc549b4e8f5df65f7145cee165865bb763e3fa61cbab95aec989d2a17c39a4e7bf270cd273182381343928ef9ae69c6347d98a0e1930d673a70076ded46b7a33bd74a1ba1bf33b9adb914093e0),
  (42,0x814800d329e01a63716b37f8c9b0e7e5fac4efe6d87dd7421a2f5f3fb03b5847c27b5b1715ed4878260f7a7df79bae9e6aca64e6f78d9dde82bde027efd6e6773b6b163a1d9b955263a75a28bcc251d36089565e740f2cd4465cd1df2ba007281256781dc6f0941b8b70f878f1869c0d8242aeb6f74ff31e75bad50b78296df6d211cc1b4e650d5b76c7db36e885af0c04c7096b0991a6881a945e31fba699a8800d09a3934d30d0683058a18e19df4572d4466cb08f7e399868bee5cf656a7205dad92efe8583b640eafdaa918d89eb618662b785be029883687f99a6164fa1464d82f57dba2c6016e67a4857dc63582345ecd521657d78a8ca3b025d882cf2141739cfe70585c47687a6d56ea29613dc5b0adebe41169b8fbc97d59d2979e06564e04f10a5589e84a37a16018551751576e975048d5b607cef7e5642ab2b03156b8e5c89e551ac865ce552215970f2),
  (42,0xc70c15072d316d67977ebc46177449670c3e6f4c4bc1c007e7ddb01cadf54e9bf2791c1332f77af551d7bc980b3e526ed4e8c9775ba1155e91f6e344d5e371b7933de3a62d95dae6fddb51dbadc65acf98497247b2b099cba72c5f4df6de9b04bd3386c6bc71f833a7adef4abb866b31027c2e3ab9ace40386a9ce4f6dd2a94e578ebeea0ac56f74fa709b56987e97a97b03aea4ccf889c3a8ec5a6208ca297c45240686006dfc42a06a3ffba2a7d59123dbb9e4425c84b674cf8276239c2571ccca26c6301c6949a0df4f9a126413da0b6897fdac1b8fa5be0a16e4095f47e4685a53c9fc10f293f23d6600a4bceda218991f6e7575e643ef33c08e9002647076a3c2a5407e88e14876aef2348034655e8c2d4f050a22cf07a59068a4ca4cdb2a257acb558888725bec81a1e1e757068869e746954216db79747984d0c27e6720fb128365283095c5215a089f830020),
  (43,0x993dc3db217306c2865d2a5cc08562ffcb15f97ff8a9529861bbf12851af40f0a4ca7675941c9164f9987d91310f528cd206e79254de3cfc3b538cc72446d9fa98d53b665dc918c10c0f6fa2dbbbc1fc8453f81fddbd8990acb40111147f790cfe1ee36479f54367a64da4185e7536ff710a01d5f93621070422c61419c5b624328256f05b0c102ed4a833aa025f762b5f3fdd50a80717eded891f0cfc0916fef15f4aeb34b1a3e2a27ac1d07b7e65fbd68f553c6b3839e75b6a376dbc8299c63217834f6b6224eecc42f35a5da62c64372bae652402877501f7e878ae8713d46ac9cdc2afb8ffb95503eed4871e4c5afd36e2419aee271c1789f106c37ce6924c446edccabae3edc3c08373d1b58247130fb652335c5ef6be975f6decd65f901f45da9dd96c446b4e01b857c0690a44dd286d0ab19e45719e88096049b377dc5308c663ea301c3acb1d68ed7c99380020cb4321937c968e),
  (43,0xebfd481d0d5d4cdf193f23a34d9dc22c73a147b1816e5b46bdaa69c851f0792bf8a8095c5c6f08d01e35d6df9679b527fbc2b1a3ecb3725ce6648ced8dbd4d8cbd9a2412e185b0573c055835addde66cc6aa2ea0eb9bd3d6af30dd9a4d40947b3343ff40567fe7cc06abb34ce32ad95ee9999f6e81ea32dbc9877fa65087b08490c8b522fe9b78eb751bd2ab18120e48aa6257d24be94c35d1276ea1841992723ab02fb139bf65fb980d3762be297b8185179c448428a2ee743315e95d2d0e3fe02b9195a1aa296fb5839213eda793f57975ab200485b1b42bc5c278965eb61c019ec706a41398d847daac9b3af5fd2205f95c63f7d4d66b418bc4ff955ee3413e71aab499152b9531da740b76a1abfbf43f53a49142021a6293abf1f74a16889339a8fbcc4f0ecd16a89b9e1ca1bcd27ae5d414d00626ea7e48106af9cf3fb2c71459d6ea16dcd538bf6906bba6d4a43b4694d23a46ccf7),
  (44,0xb5c015ef3cab486ff62e65b35000cf887b21b20f2d0fb0e851cdd24afb794e8065ae88e198644ad5c3e91039ac319e05cbcab090194ecba9e265c71dba8bdc7305aea79b1d2875da67a6ea8469a55bade4924a43edcbe071a323f7d25e5a20af6a2faea0f3e0495fc9fdea715c299ecb4cffeb19db9cec02e99caa23f55559b9c53d5e649a9050d47c699861cfe998987db52d7739777164fa9296723815abf956f21de18a946dc633d40936e27495bd9270421a8eb917413a77f7907993d507b8f80c4d983f8e89a3cce618d942dd2a118ca05fffccc8bae37758468abdac379de89cec5d139688e1770d0f187f5c2587ec870b9fafd90862316d0496853c1a89ff28456b29737d8372d1de28c82907ae16ab81afa5c736f80d05a62d3c7ff28b936257f16414520e7e3b6e611e37d621595c417c8a34589fc7bb3c2e20337adec9274147a0b3a2fce2793918c03a478686262e8e7799149ec3b76cb27d6f61),
  (45,0x8c0406038a1458954918b4e288bb691c5f12699c5a7a288484d082ac43aeafe568f619d02d542f50b1894b42f884a61795a23c1e0b970c9da0b795c0997103f98cc62fc811cb9417bbc01f17c56c91fd849a83906fd0b32b83457dab87b3a943e6978d34a4defef33fc092f64c3dc427f7a51dfb2f58bcbf87bec66de2b6af15750efbb6428d73770f1d6e85b3b20f6f85dd9d5d884e4bb8e95769b43cb73e2a673ed2398d78904a99c9525443d8ae31f1fe338170cbdce317c3804bf5e1499bd21b83586edd115650d726dca33c6daeb686818f5491b14466128e2d72ce987f2a6add12ac73e35127888eca1a5b82cdf600d170c31c82e6803f1eefe5b3a85d1b95659a7ae144592cbdbcf2430c653e487b42bb247ec7d18a98f8a5c025c6c66cfbe89f5628b90f979db0f0e47182e984e4991cba0c123492d4d35feb47039f22fa30336ede57a878dfe838bbfdb88991d5d5ceed9c69ae5e0b5f98b170715291b42b6fb4d55ef7),
  (45,0xd7cbd0efd84eb2bc5510cbf5397220c0f9a6ed0759566d209ba5742be84fb2d5762f3cde0fac9a19ba421b402ccc6f08404b0658731b84c9f26c0831b5f990a8783bc7cc6faaededfee2d1bbbb9bcb113a47743c985f7f428566c1aba991c7a602ecf764b62fc4758bb2877b9091e9943bc80f5d4578dd9dec7bd33ee7e3b03389f71705b8c817b7799a5f307db1e970c6daad40b8ad354b67956e07eb8b294a75a202d8b056c25a5ec0bb21c53b95dfde90ccb8add12e2bbffd652b7aa417eadeedbec82154a80342b0aa92e4bc9e3bd40547bc271e9ba32f14ae54b91fa967baa4ab1e1b088d1c796b2f3a689d49f40e7742ba140ff33a046ce3658acf9939cf7052787fdc1d2453a1ea55931b9c0085dc1e04d79c6b3c1c667a19890ae731be19e4b3097d77c263e2cb68d99766025736bbe56112996d3d6ab293cae3848d3c9660c625382473c1aa202321a74f628228fd9fb7109dc770ff79c66637aebd4db7f19ee0e43e69),
  (46,0xa65a18eadfae94eb8b71662a41d9e1b94de8c09183aefaa1e8d895d96a8345498bbf49fbbaeed935a7a9fb0ab1be9d9606d99de67217ea04cd49b77c52a29aa69ad899f36a9960d04ae47a61602ec42209751103c2056592f704405295486adc7b92511af02f6199346c8d9861e492247e9c5c914c11f2f97a41451729e518f582d07262a398308f64868d6b028125ee31dbb0b55fb8b847c608b7a2a4ec0f359489a483ae173a22dbd4828aa87cb0088eb5a1b8291738e885f7ddda7cce1442a417962842b0460bf660d1bb4dae7182645f98d722060d687ae3a80a3da1ac3f5ff176ec26687ee95d7f955df83973b89267d34d62885edf1731f780507b862e41fe21eac4253650c79dd53fc0905e42c2f48783783a30d19045ddaaf31e96b769cb1024701d74022451b57504c24e583dd0eb6f460a07372517b3e89caac88bdc9271e54b96088dc483285ebf1705d9ca5f01dbe6f03c8e2e6edb3372d209b86fcc96c6b6d5dfdcb5c0db2853f8d5b0),
  (47,0x804851b0c49cfed54cc0dd3dfa39ec96807bed9e6b3340f7cda99f069c4f805bc68f63decb26100b7c3d2be2c6191a798462f803a4f164dc097319df87934ecb43b896276f24876450b437132eaf16c0885d5d2b708a2a4db9f216a60ec1731bf6440b10e4aa31be357dc63e5263027b865b2f14f5570088a6be4b8de8e01066635ba1b1508dfa36e3eb80afa36d0a337fde84d89bafc5e2a5ae4b0a353e5b56c7855cead6a2060aa80dcd2d21f7c8775a2cbf16a2ea33ff11ddc061674a845bd498cd303836a369979ba109a8fb29b735d1590648816a79ff6c7b4e844eac58cb7fbdcc80314159f09a5d61d890d9d748c25f28fb0d99821ef335cfa2ff08397a52b5f3b724a50a8bd2df71b05c177ce868d5f92ea8b14f6f695cb03bf86d02b8205792a59d6dc4c59c274ad69a4dbe9675a3672de1f82b335573c003563ffc884e882c3321fad74057cd9fe9dd14ae6c072313755a7db70a2652b04ee5a775755754e06849ea9c381284551513cc80a293a9ded09ae89d),
  (47,0xc5ec6daa0b9f892c40f874270d0895c757f60f83b5b9e51c0a1117f6c397ea7e3a9cd0ef8244a3c1e5de6038ca0557bb7a09315e7b746bad7a3476e3cf5722884dbda018e243ab6765a5737b36a75b09fbc36d005e2bec5959651be17766b195127308ab60c408f5866abcc42b56022d70110a65d51acd5444c2b855754e1bb1e86aa068de3cfad4ad6bb35eefa8360af7019b4e2671cbe8fa97c97bd6efe5269bcdee387a3b6853c2f514536fc24d54a860986144d2d03595d12ae29f55d9b9ca193c84cfd0da1274c34bb1b99ce108c1161649b133454ffcf340e47736c0a63f38c8801c4bfa3801fa2896edc6a4334d2bd1c903b73a539717af65ac9f23436fec092e4c861335723cdc6b8315643aad705d9c47f81e98fa3e8ef7761bfabb1c00bb1d343a342bc4e2fddc60b971a35888b251104b62d14692d9731022516f53a424c42c40dbbfe7876ce00328570d05ae7a6ef616698d9de154259c0e138ee83ce3030edd705d4d7fb32f60820c4f43b8c093bf8c5627),
  (48,0x98be2aa9f0b497b5c680c12896af2d24086495aa5adad85094a74d28dca393a600fbfe2992a672acdda591a89fcc9f3590ac850afd4d8fb21f6d04dd8eb96bfb44968dc2680d5ca78ccd106b90c68bd9622b04fc8ae75a6a89ef89f6f69737618908338a7566881b0e6f5a22872f84c323118645936fa747855d37adf50584766ebde99b839135e3367c82ad8ab2525881cb6a79720f80ead1f0995f800bbf080e747f2e2ece470e7e521ea3a3767d778c37e6f67c9e745c10c87bc6d56346837af0abd99fe97a1bf5ce2a6c7948b06f58047876d93c0d4977a66e058c0176d76c0693d77609d1183ae4753d9a307bd17472c57f1a9c73a9509b879c72e1388a5df9721a7b86050571551734b669709108a4f5426fce4e1ddc806f0ce551b0eb6e4ccb5c2c6f6d8dfe90b5d06cd07cac329c6c1442d716686b594fbded7c6a9fa04240f769e732cb27fb693004dccf57687a144bd6fe67c55f3d39ce6711e3417233665f9e839a1965ae8e9c209d64feb17224356450053c802b63a2879dfb68),
  (48,0xebd7304a9929ea3e9ad48ac5e8a8ca9f3442e715bad93139e58566b5c67ce3f7c9c34e43e26cdeb17c73e0e4a119001bdf5f0c9d64dadddc1c089e62dc5bcb5959f5dade156721ccd962f6416914d7ea68d15692d67469342cb0d500f2aeaebdd39000d6519ed2218f4af4abd0b599b283bdcf4c1bb9f477cde511181a12cc8075d3f7c6cb1e451d0720c9be7b0871dfc86113b64c57c7060ab3d09ac5ad5b968500c45702df5fb9c302fc320cf5c1b143d1492dc061d52317fdbf14ac796e80bdc9c62b5ea8bc811db2feffbb3aafc24628b9f6782d00e2b8b4731bafbab7749cbb0c0cb636f18bd58bb4fb6d2f6683b3c20c80b382b28acb30488cb155a62398d0b0229964f53daef1a19a6023adc2ba8f259aac95e143004cab6b11884fe5aa42486f8ec9a91b82269dada7f6bb7b03d6a6d3f05952afa5b31de9f888a49440728546a377548c72fba25c56d5d571a14343f27dc4a02c18db65909f16d1f3346f9e036bf005da9cf1e38e984c9be2358ff0a19ad45f060cfa99c85c73812d),
  (49,0xb624588e00f6da7442a5df38acebb5b0d85b164ee927992d6b141d9000ba5d807411de906ebb7505b509ed5b5c25e5d107ac80f331bd0655aaef4978be6a8b345926751520b9086e0a6a7e0bfad0686535eda126f742967288c2beed48fb0c7fd287a3605d32b56c512291adcc57284af55fd273b4028e08b913e9efef05edef54ef5a92b1662a73664cc6a61337935ec72c449abba3d664134cd7b6a96f8be629422a71a332f38e5635c399695a842ba9f4ac8530d141965235a597bedf2717dd91de69928c337bff47c8c71a15e60ba4247b7dfc0cb1f2ebbc3014a8e9e80ee088546d3aa1431c5a32c751e9ba61177bfe8824f38acbd179ce2444eda40b213a623b1821ef5010ffe2f5ba78b87136b007575c314abb42e6c21503699eb66108b3e1dfe7ae8374986952bc4148670d0b73a06ba3d3509f3019bb2f0633a7feea9a30662bf887ea734e55f8d34759874efab4493cc8017c80f30cd3263dd49d468b9b5eb4be2426698f3fc5514acca792acdf3d1ab3c2c702561d0dde217c3b7e8aed728f8f66b4),
  (50,0x8cb8fc08c66822f1315a5b1148ad237525353e27853c51b74588f2099c3954e2011911015ad87185c03984de18b7b8b64ed6854517f80926611775a23cb1c83782732c02c20a501c9df3be81b173c06f64a0341a8e418887ff0e7f4dca25fc4ba8df91957e366e711b82df56dc7b23bff7c81f2201f229eea7b1db1b637ad35e4a29429e7f9147ce3f1792a9e59e088de1619dd0fed577879e12fd341dae0fe52cf0575ea4980005e1d476e5d3671374528d038bd95ce2306b9ce1872c0552076d4dc7e513d7ba4d71338ebf582e9c1bcc0ce4ffd6fac26ea27a99bba9c28aa76c6e2a0b0fdd721b5abcf4ed4176cad28ba61a5dafc29e05f0236b356dd8a5935a9ede65fad3f69c2c888343eda42d619041566855270fa38fd9e80c97f396666ec781a9bf6998e7d8ba0a6f6588aa7c446d993624b5284e96429ad32153918defddfdbeaa62cf6fabd072988904e5d2ea16179e149b4cc583435af500926028f1dc5b9dd7e08c2e48f1c5edc9158cfa6178e0470b45d95d94afefa227573c9a8489ee85c513e179bcc96ec4a851bca4),
  (50,0xd98631869ebef603185d4dedfd69522e9e2e835481c55b665fd3ae485d310c748fa8db24e25d0d17e355dbe73d9b51b9c8cbcdfea19eae7033263867dc887cb3590069d64b2752a2ecec17c876277784d331c682074ffa0c5c04660e463b11a3791b8243c313cb93443630704296312b7c0709679d6f16fc89afd061e6bdd686dc657c6f2338c67217dbb457ce260e72e80140ecb914b8bd59447d54eddf250d578bfb63dfd1709406d40641018644b3c749db214b6ca3c98e08996b159218c58d16c094e04fb9c9aef36658c837eb70ea1fe3460ac95fb0da8a5eada9695c98c8aa40c2ca4e0aaa464c3b0be5da7f3a1245a5269b403fd215a0a5ae79e132d6e923b6e237cdaa371317e9fbda8955e0d7f3dca13bac70f708a808f2afec3149f0dcfe00af0277e6e1bd1c2b9ce78124a60126f5c9b30b7189ac8a6146f54666efef13d14e98b124bb60b6a5ea076e352bb96a0e39333cae566dcce72c9c9497c98ee00ae4e578da37ad49295bdb3f5ff2465d5591e781909aa794b09323e7ec433f7e18ea66ef32ca4236bb78f1e52c),
  (51,0xa82e78aaf20294e143e67d519a979f0b68920a5263b0165df6da3a8f3b14ab654518f4076e57a85c7befad503d02ca8c090b649f429be7b0e653c5b973d161de746b7580a4a7ce04e6f0998c89afa99e0d04ff33da7c2de66d26386dd597991cbec013609d8296d01c23fff2f2b9402bb7c73a5316bbe82b98c9e190e93273d92c256d84f5cf238695f9704924317eccc570ec7e532357d64c8ed083b5409e51bb0ac08db976338761840277c5f683f60ee528af9e1a728f171410c56619b8a246220b8dd01c415279d487ae873db4f78e9470ca56d47d022215a5457ca11dc240c133c4a74839b46f9bb3b9056d38aaba0aa074dfed951884078f73ce8e838011e5dba1c4cfe66c680e4a89f9598fbad65e3ebd72a6097ff7ca0e4b906624f790bf36825e1ebc54d76a2dd3d0ddeb73c1df79479b387509af0e9d489aba41de8ea02003e93b69e8fb71494760565abace9eea70c135f3ee1d1b30194632339d14149f5fdb72d9a4b3e718ce42448e08aba5c52ffd59d68b3843998d9aeb56fc3bd5c3970ede0337756bd65b9032fdf075d36c0a5deeb226),
  (52,0x8213e0462fb14813194eb6a0d98050d3f51bc1a7f719ab2157fb7e93e6767ed127db7b49bc5d857cdd027ebf3a07c03cd821892c7b2c130bd109b7a55d087b19b8798103656bd5678ada91d0a05877dbbf1f6b534770b42ece60df763c320bf4502756e89f97796174a24847e1d9b73d76a81c5a06730dee34d3af67245d101767fd717f1082448c670b9aa4da3b066ff59c0ca69b16f32e36a58ffa6e717e0d61c326db169a733cc56cf2a3ea8d9926c352a94dc8056b78fb57784b96abe13fb9a1b46a0472458595b694c13f3efbee6894f6db5879667df18c6286ef672a77878bb3e667710fb820d565c4e2f3ddaa56513eb5ca224c6464280a1f9e163b596eb3e5e4630835e5a3755625c02ea983a661b0fbe709fa761071ecf75d96605e699feeada5fb6da4f9bf4d5f106ede905a55e6b255303d5f5dc6fbaf100f85d23f000531205c82004fd3d795be12ab1f8dfc5b416d361b61e5aa2c5f3d5b715a053309b3dd95968b295f023258cd42b533d2c5832e18b702b057998d44b0732570144084167b566a0407c518455d3cb74e6924553e987f1e00f54aa6962780a4),
  (52,0xc9486f19128c3c7e9fdf3b2d33c68df0020fc93c53441185e9ddc3dced1594563c287efd8f7e84c135454b8d23cbfe4e962cec88be96d80ffd19ebd4b0d5865fb6bc01854091587baba3bd84a451b9752d3030052b8325563354c7b6f1b096b88e0b5b33aea65c0bb476f09b9db54b33ccdd23f5e8b204ced47f02cb0ceefe58a828af9b2d4aaa394ae698352643ebad39ee5968fa7ac0c6ab8571b1aae0f4d1c49b0a9b78914af585a89023f03827ea76ac1d701711a6475f49d7de1a525f8c62090aa4068ad9b563aa2e9120e17f92a1cd8afd3db8da0b3f23cab21c9f9c44730cd289e867e44a14b49d729c5ae7d339c609b6c86f619b50782d215689a422f5e2635e9935bdc3c8789982b20267921f9722534e526df961b54163cc4695161f54588ef9412b1ed2f9dc931108c8a57b5921120c2f88139112f6db3f043901687fc33f108f1bd126095098e22cf565585b8d2b7f9352e228c35dee2045a88b41ea5a811dd8a4f9f09aae9c895efa0cd28da886ff881e517887829788b832d8696d4523106f85acac030473a84c41bd73e6b083dd20fd68bea82f7b8b5a6635),
  (53,0x9bc92044d7deccd5cd87c1b471a66b06da3895593140b8b9bcb5e9796709b72103cb472a7a35b876562018f1d9597290702a0128459380c30aa81de493fe429716ce246023850567852106227e402138f874ecac14df4746a1d65818023653b3a7d3647193c8f0fadca48ba9508e9f4d6455b02870173b22711886ed5db111a8c9a17510c87e60a4d9ae70437ca7dbd1dc161838c8c90a5670a495de4057a7843cc326b238841ab360492055e09c69b51e455d031ce197b851980acc7336f80d3fe653ac8ef031fbb83a330b6e0fc21f441805417d356770877f33e2da9ec1cd779ee0af2f0427acf5573f01d829e79d5f994069f2bc80e4330703c5e0bc25a5bc05eeebb7437384e1768dd7f51e777badfb03d4b8ae1d3c944be1d250e84d4f45bfa1b735c616265354b949bdfefd9911c72fd43cca3d4e20b9468c774d7040f9087092737bebf98be3489baed696296056dbf51051139aa6d3b0652f8f56363e69459a2749aeffaa2846cf8d6089816b53196a49f4cf5406b34c8714e717c75a3644cdf123a2d04508da46a74676d341084507335c8ff81c206d981917a06f83ccaa947a464bc9),
  (53,0xf13948df88bc3f7ca5693e6d0bfb7cbc03485211d8a8190c4e65beab7fd9aff3baf48f5f2964edcf9e212717d70e1cbe936223a6e5e463ad5de29dcf16abdebf6a74f852806de1ace1bf827476a28a7de3b20ad543f96e5bd82e79184f6cdb9289d570db37171baee1dfd83d2877abf906b6217717fc62b55371e5bdfa87a7b3dc2886420d2689de49d8c5687ce94b974a8b3e361f0c835259c477216cde5fccbc62155d73965abbf48b2b91327d428cc2decf912a01767c937c7375df311158e2ee0ed0149d77120cee6cfc8718659678397e6ec1d881f504b2ee043510d5b6d16fcdc40ae560ad7bd390376d6b7bc9ec5ebdd7b3ddab02d141c69ae83e0d32a87f9719675fe3fa27b78928d5208055b24a477ae372ad42e5de89853567a021430b069b296b09d06e72d8afb9d415890ec0a95827ab0e75deea8116338eadc669f887075564bca1664832eadab3c13e69b354802dc80afeaa9176834b9b61d3f85fb34d01929b3063c3ef04b4b52e29fa02f6a488c506b9e6fd1b5084f5c2516893542a11959f42650369bd81ba019a060ff2774f8154a84a24aa77b66495b1e2339b4d922bde32),
  (54,0xbad1a788a4cb6ae62eb42b17d6eb847ec421d1542dc198526f1459b5c7084417b9eed22775622955cb34edcb56d1032c8580a51528c3b0df4b2cf7ceb6beaacb1684c1dae7835a5d1b64eb51f4079c865aac197e877d816eabb4f4f25ba76a9c308a2354366a26b74810061ca774b7299dd7aa99424cc6c2aafa52e6db5fc2c7690390ce759f71a2f01045f9e402874f45a4d7c6da0b98336f026527e84892d9e5a99e8aab4650300675d86b41f2b539c636d94b569026d4a81157399b9a43af9b4bfc3a64da6151abb52982b57356e2f7a5c87a41341268961a4a93a3c79e5451e2d8179d6941070455c40124c38b88bed476920daf31cf4f56443bc17ba36ab9011ee97aaacb23c5a9b41225748e1d16057911723494e4e36b4008c2f0d6d4125362cea3eb41fbd38a47bd0a170b3e255a4a5d2aefa88670d6dfd0f721de4aab935a90868ce77dbcb71216890405bafc884b9346a8afe620f46fba98a74b82ebddb9d65322081e384d2b3848124cd3b138722010e61dbb1f7c7f63ed1154bd01fa1721667e11f7da927a4db8f5df338212ea7db97bf467ad95a839ec710cafe07857a45982e6e7995e5c1907bc4e98),
  (55,0x90baaa4751b3c31f7be841aaa0963b0bdfaec73cbc6e4d951844fda8cd221459db9e517b881afe2487a2ba03987f2e3644fac37a01fe9a8904a7a2aeecdd102adb0fd298161c9f570a13e42431deeba217dd2855181c6aa34c308d17fce47bcd20e06541dd6fa2c14dff2fbbe78581b7f92a38a43701ab055389b9f5ffd2609214170bf8a9b71fae7d67e375c376f644afab60ae71d1ea9f200bfc2162e2bdd36c86242b507acefe284e683ef3f139588a1269e48ec80b3b82d3c281dcd8a7ef1777e36ea571ae2ed5b42d05a8081d779e248cffb4ba885cf5349ab5744462f51e7604e6f2e27d2bd9a5cabf894f26afc38f3d9e40798637120e332f37126e0b6dc5d6c0935be5d496f5564b376a46aefac0626e131cdc54829edaa5fd06c383bdb250c0087ed5cb5eb578680f95f6b1a795c2403aad4bf195928103da6979af5162f3b476c2a95c772f683666345ae864cf010e5bbd43399b2f983e19ef0330c4055e811e0656654dae78b34c96ac0f0a301f190168587fafc7b1ab8abdbc81f462a9baa98418e8c3fb1dae4a96a5854a3fc55679f30545df53f443e600010b5de3df4beb1189b92fe097ac8b2b5259f0af0677e9f1ca8b),
  (55,0xe04fb9fe5bebd5bd8f9606dd67bf750a27825aea26ddff8f2313661da3ffe6550232fb1855583dca7335d1fc9832fb69eae7e85866a10ed45a41282c14b7a5ce7e8ee0bc3745db1a4fc914ce804694eb83310ce9d5ef80da4519a68ce861aca532f379c8ba1b056534ed23854d6fc9083c632b26638f52126aec38e71930f2009fa5fe278e9070bf0f2c399c5b363080784882692868ec303c2dacaf0805dfcfd5eb1a554bbe50eea479e8717a08f629728c6aeee934906e1da5d39306bcdef34b92cb23cce518f6fd27aca0ccf5eda9ff9a83fff35ab478b6eebd86b42c1296900bd165e2bc263313eec6e340616dac2d8413270d020a0af4e18b1cf77195c37cfa0ab43cab3af3a34ac10955dee49ee60da9aa91d43dcfadcf52cfd7e47a38a2a100330398a38538d198d425acaa5f65b742af99549a904928be9968ed290714f987d14b5eba5b0720a17acae0c76b4d40c191e7032c527d22d12361885cf1944bff9880a9d1e453daeb8033817c85e16a7ba6bed8c18c64934cf65f3d055c3498dff346976b312fa9fc5f9d880e5b2f6ff9a9dbf4ae244c042d5d094bf038a15e5d127768de7b6078a4ae54275971e6c8dc8eb5d385cc),
  (56,0xade09eca209f4aacb09c56dd5533ab82ae32b95588aa56d0b8920ce9a92d0049ff0777a805394d7690e1a6df783169445da5bbb969db3ae0a499f96fe9b5c8a37a34c51d3b5da25c67f004e8f9a1408f7d8c889ba026a7ffc066fb9f0eae0f18e6cf9df89e4b396e429ce47557da9ac69bd22fe009a2059ac1ca944b258a99b3422b127b0e98a693605803b4979bbaf4e8a8829692b5b1509b8e958b806259ab9a948617da0cd73a938278f14603309280a085ccf9e291808b7a8e8817908236b7c2c5bf8f859f2cb5e5678e8ac1cc5b90f28d919b8f587bc78c9a29747c5a3f8ba4687f8995938ab055b8a5374989bdee2e12be7a88cd2ef334b21487de151e91cf5086f09dcdd3cd7b8604c6250c275e851a8b4a94d4f78431ea6bae4231834ae0b9bc6a5d82656b6b125e14818187b9ccf179809f32e71576f47fbe6a37d1c3247edf2af5696c127e01726edca99f7d253df6431bc27c4a8ae59a22f67b715696ca7c2a7a999e6c4d741879c35fcb1bbe1478ee981f16db69781b44d615e2817749636333e14e7678f13f0c40c475a9ebe5e7a68974dc50d7b4f44474101d9a49ec5d73454fb71499ea727be4bb58e4d571b3da38df717f70ed2dc6f92519),
  (57,0x86d22e9dfcc7cbc2f327b739e477e13f035f57230b10826cbe76d1934832c560485401041236d71f5d38ee058bc72f1b8d4501012ff6736f1d7f9fcab56fb792bf6043a1d9fd3b9f78b2bcb2062e4fa0d2628186cc67c2bdcfdf810533da953064aa38f1e9ebae7e2fe7caf3495636455a6e78cfe1e953e84a3bfe46bb249da81dcaaacd2b23a3aecb4713744d2cb758b332667551aba5ecc29f3a6ce9cfc596a0be205ce64d3158bb2b73725d2eec1d0607b8ca92fc8abaf49c339eda0e30850e01259a457bc2b6f4537d58552dcb7414d09d42503db70544cba5fbfeda02b5bb5cbaa76c42b4c12b0223b5c2ae48832b1e9ab25400ada096cd41d19a2590ff0695510baa265bc344e6cc0b57aa499f9793ad69320ece606184dcec20667bbad597c006b2e4407b598d165945a03eb31e910c8cb7177f0dde463b62616fa0cee3183e37690d0f25896a648d75224ec35d354490d5fe6103c955c2cc4c302d1196de8f5417ec6987796ad72be14a039737f775e641f25366841aedf889a8dc3965746c9138d1e2a0b8f0acebd96e235bd6a5b5098cafad9b080b8faae716a5a4eb0d8118ab3f05d0d70260b595adebdd5001eac5f51353c6a595608ddea68e56dcaf12b937c3a472),
  (57,0xd121da85298dc267d9dfd768aada739209a7ea8028f99be15dfaa5ff0cb786841dca27e650a1d1f89fe40b22c9f25f3156478ea65606ba63ddc5f64141b4399c624ddd8d5057b870d0e517240c92783db91bb627544c09a547a5a25f35fa4998b86cd402f7e98284cdb3cb795bb212875ec3bb63984a26bb01dd0dcd332a9282ee3576d92209b176f24aea92834aeb6510a4b9aa0785a88f833be74daecf541728e0e98565348d4003ab31b161af19d20d92d8159db7eaae32abbdb9f7f0e8ded5b896160a5a92bac94922afbd266d5b34451bfcf32aa8ea41c9b0413f52214bedfb43aba7e8c5954fc891536175dd8eb58ae967c53659b86ed48fa7ad086116aa35d61e729b13c511fbf6d570a2fe848e4333e47c454013289f30eb489ef185f8d289e14eedb1332ceadf2731c98e9a001c537699c3c8d30db9aa456c0bb5762cccade6b0fa334a6223f4615fd69b2efc288e4f13fb9674ff29063d7bcab6dd445dec9fe51a10cdd3685bb26c92c195fc5069262afe3982351c8b146cefbcbe1e4190b08e41d9bb1ecf10c04627078e6c9f473f766ec6b9b6e75b714be31efc3d0d071ed170c4b71bf9a798a920924acce68c4cfcc21c133fce22bb409c1f31190f7f5bccef7bba),
  (58,0xa23e91d6c612e768489829905739aa00821ebbbd71c67bbf48ef28acd69dd96e2fd22bb7e7313c9a713f0a49bb25b90305d8da6a86993b5c64719992cf58c19e62262174d9572e8bf977aaf3310f54e259c57e169bbf279569e1259def09e5190c38817acc993604b90019e3fa4978b8241f7c3f915dd52df9343d2417cf78b48864c8f626512b014f02399d1eb6e73eaa8d6de2a8b71c2fa31d8cbf9e75db28b8035af9176a2a2a2f9f0550c5128999463dd88c0b222a138d3550be787b8fcbbd6c119e1b2d3bb3bbaab685df41e6bea8a5613d34b36403f5b840bfecb09e7f120c930c35e38a8d823f1cc81edae42056c24ca165f1b80788588b783831fe5e3c3872acb67eb823084e94365f768fb0d5cbe707cfddf9070b4a41f08c0b0e32b7f37b49a5b63d7ff11e9c7171df28886799b605a03a00c5e319cb53e36ce677f2faa4daec3d1dc83d4e76509857650600977d8255d604e23564bdb974b37c430774775cf9ca2b3b49c3c731c3b52c36115dc94ac6fb06b7a8718a89805e62371c30f00ad60d1b86ffe5358a791c19bce902900fa5916e7785ad79ec37db6d88068183a676cf60d919637d7db0dd2f079bc8df6b79d85bea07ca5aaf6c45085edbe6a02d3a3b64fab9a524f72035ded7),
  (58,0xfbcd7fc6a0f1787e850b84988f4f7f85de2d51d2f91fdaaa62f8dc763bf4fa4a872396ca3cd33cbc79ee8faf1a28cc992a0ca7bfec4b8226ed78ee5680161e7d7cfb2d33d3ee8e359eb15fb7dc9522a7a5e7fe6579cadfe7e0d6a0ee53ed39929ee80d48be5e4b6e9a9e68ec7f8c986f6504416ae1980d515b915278032e4fe3c7d5fde841ad7df3ce3373f8b55ef70047db7aec06a60ffa367e948c4037882d87c5b2d11f1e8b5c040968e58b38d588431e4b481f7504863a0aa7fb0d29e7f2f5690a6f44b5c5c73c28aacfbeeb37e7895bb394ba03db12065cce9638dcce7c0b2e0965452f8fd6ca1dc5008be467322ee8923e74b1ac75becdef3d997f17fa81fc774016c4a3b8ef28feae70d2cc7e47495a4c1f50770b95e8670284d4be34f05cbf4fb71683f0686f8022445ee2e2bbcb3a70d70ccb12eda4340c8801b9ba20b6f0d7a02f6e36a836cabe098b796c6ce6fba206d954937dbc31f0b515b726c53ecd6cf61e716b03667b29d68e3da28616c59202c2752045b02dbd60b107872bbe46cc54c243fadc69663ca7c78eb258ad0552c938ab67d61a44f448ea8ee4d1076a7eda9115f1cd88d1669fa4d81919e65aa6c31469a91e15e967bdadd6963c3a47cd964c7172668d72e3bacf3942),
  (59,0xc372833c0ce543984378bb71e0a1e3031d891296bb925fbaaa299483f12be2597eecd7f39b79b0520413939a2ee340e05b45934dd2211b44d1605fb8fd84ba5c4a2bf6f7246fca4e6672d9dbef11cbfb48da9b84d2985cf89b3f9493c38e53e9657b6d5f52d1802c61138ab93a093d82685f01620400af17ec070705daf5bc9d5c0a040fe2b2d012c61a247855c29ae3adc577daa587a75ab5827b525b9e2d8eacb9aa014c025fdd247536f4cda21e0642a5ba08848dcbb95492ef1dae8e339e8ddb9d9c24c43f512c28390d369c9a13bb09462c3f71404208b3576be6a7c21214cef9624cef8bc8d261533f9cdc934b7fac93f37932716c575c326ae1da0c748cfd4cd49c712c568e5989bd75e9adcbcd2f209d68a24ef165a1a6e8d9694d2cabf5d798da4ce99478a96f5762e8f26e8c7d42b65d0249c79cee8ff82648b8982044f3d0190723bdc25ad9e91eea0dec0fb43f239e639f1bfc00d46bfe7b12abdb448c87c6a02e54c031722e26642e901a2a73307b1e6ba644d4ea356b2448588b8872566908e50f91c2c11ee80e61b6b80d2d6617ec2f7405f267efaa8503c01fd9a38eb083536ffe0d368e0ccc402c821bc8c1268d793f543ee8168b96b86f1c59010bd1623f6a8e5fe92980e582a26bf627753bf920c3),
  (60,0x97bdd28fda1be9a96b394f8c6b2a3a95ab2b15fe7983a94a491afdb82ef7939fc5957b3a045929cc39c3389b8d919b889dc14c433909c117a96c1cf38f9e5b180d89e998ea2625fe8412668da824440833fb88caf9db8ff6ec808bb8cbba569c7b98ac3ab47dac3f2289d03967a6f6e6788de73240f8bfd587ee558da87b84886ffddb9a40f7f7861308c1d86d51d8527d3c63f02040843e3beada0befc83563e593506e90826fd840d8d36bc818b06d44aad9c980a7c74c71e86337fc616e62ac57807ee5f2e417300ca7e07588d3f836b47d2a452cf0a932a7c4eb61436e9f707b74a897de50b727a9c1a108287dd979c507de28176f978ef6f64961eb80781b4e0b9d87bd57748a13fb84a9f576776671616d35475a79b168cc60eb74d93ca92787200740c48a6b06f6377340bc92de37954727695f545b53ac71add258917f05370e66f4d0a0cdae70206a6668ca11f6f5bc13d10e29c06e98716e15046da6dd6789ab6b11bf6d15d466b64260d6c56827bab771936b98808741df4736adbcc3b3edc2486a20634b7421780696643728702e1768ad6a6df495c9667f5d5fec1d0626673f83eab79da3e668a71fac3a9a2465d69dfc7eff092652405c098515776472a71c612295c63c27fe88c4b84163138e0148f7c006265cf47396e158),
  (60,0xebac7d171fb59f6ea0ec414d5ecd6fe873e236ae4575fe6dbd27b8d03664e5468fedb8feec2e3b4159f61d1765e2245ea9b0cf81fe0976630fd5a951df0d2763d30ee1bdd859d729238cc0dc00c39d86e641dda7e95293f7b7b4d8ff0d629a1a73fd78227a06694180d607df40cbbec8ed4902fa8949ccfed31b1447c33fea7d1a888940e70c75d038880d85858b3cecb0e38fecf3f8cd6016a58fef5b8cbf79ce9574a671ca919ca17afb0bac92e1172d370f2fc7ccf70dab34738c66e4923eefa5e7c51203738c7c4adc3b821c07906c1ec2609fd56badbc6c10b7985e9f1230bfb8aaac24a18bbbe682f28e2f3467bd1a02e59866016bbce21d17bc4ebaba8487e4619dbb7b93d311bc5b4736b7f8197cedfeb14b6b53d14ce41a5bb57497f69e7a913b436263b23c9fcbb2f9e405652a25db1bfcd7c8bdfc87b087decf244e722af52143130f5cb8ae1e69dffb1da63acecdc1ec91cdf9abbd67357ef5c63aa900773d9fd6eba964b93016214aca83b78c6e614c84a714429c01b43aca5ef1318d682c45a4cbe6ac8fa7a44a3aab9cdd5b3ee2a28b88f8e8b133da16e50afa459838a0530d7b3ece43d9f39bbe9d5b59799e22589029965fc9d0ce00a385bb169bf94ef794a98a59ae7a1ff889882199d7d5ce1a8fd5498c9e7164ef9671),
  (61,0xb70eb702ac672635ae6990c62d00566d2378a23478707566a188e1f2f04b2b215d3f39cdcd53d86e869df21f5132be99b1e7058d8315ce3dbccedf5852ad3f8dc0a4e033a5607a4267143487eab84675e8bb077d5369fd6538c8a63a88af3373d60f2e53b179e2639f399a98f3f30103844134a32152b55d6206a3f719b74fb56ef516b934f2dfe0d3286e4b72652ad0db413a577bd2e59279f831d0670059204f357f19deb5d7e275532f7437f1bd7388105417f909a09b2e1f20df2f0bccd0ecf0344221412643bf002fb41aad30046b89ccb75e096f7480da60f91fcaf717cdb22df7b6539ba4d10b7d58f27c2e347004f29492ddc5ba95457d1c8edf1284a02081a436f110a92b48d51fbad0e5dbebdb68ee0cbc88e8a7f0c6f2f59850eaf2ba33b30e78bcd1ce917eaa412331ee268aff936e1ac049e4505c2681ea2e70e24648cdb33a80b31050d75ea77109687395b4c0ac17adc325f7922a17aac61580914ede8899d08ebeffa8c6ef66838d6746add8241c15337ae0a72a446070435b6a898f3101ba7d62fe44a737ffb00621be214dbf8d27def9e9d229f8eca828db33e4efabb191fefefb247c81749c97d9ef1bdd36fc191544625eb372a69d517b6af3ec667dfcb788a792016d167fe0f6bc25b95acc29dd65dde111594f910d2ed4d124401dfb1d),
  (62,0x8e3845c79a51a9b234f96ce91d8fa348c462853ab516ab62d3ea8342a1063f8a5add6602591192259efd8bde3c72888764d0d940d48ce1e1a0dceee9f53286985faa004b8bd616af7b2853bd82e84c0fdf24e00fb6e0f5ee9184d4aa9582f010ed5f1729c20827fc5888a0225812581f2515335ee010a5ae71facfb97f613aa8ccc5ad09fa05ac00489914c7da325060c6eaf0df31998144e1f87c7beb2b4d2f1d5fa5ec45c8cabe09f9e7a39380e2635541de589e8f519f32ca788d3622d86de66ddee5a497333dc0c76e710b13c69d1e9d858a8d6a0bca107546b32583a3e691d1e2a3f1ce7c2b873ac093726cad659cb83455fe84cdfa7216fee5455821c9c53a3da5516e62c70878073301e562dbf073e58bf02f406efd7a6ac1084f49b8e9fa2e21be2f36d78d999cb9a2411b2e224e3fc5fd9e6bf98b11f15dd8adacef7344b5599dd6a7f7c26efd708bda7119b1e34f9629690a9a6cee74ddf1a148534c480d080679ad3bb19e98ed59b9353a8757e1a166301627a1329b5595f25503c480adc64ca50067b2359a99065113219b464d63696fead14919958aeb42f39bc84bb620d64a38aa1ea9d8584a60456ceb9060b61d3dbf2e01a98030f71009210dd5f6389020843be257aeff3a9494ce155e159771f515af8175c15a4c03e28295ccc384a657d7a7570a4ea627b31298),
  (62,0xdd085a98d752cea76e0f070f1f60ebcda01d4da8a59ca8b620a3ca722ea029d705ec035de023f7562f9b0bc4e3a39d4147acc5aa20a074a7e8e2e4aaec77d12d5c7622fabff33ef6841d5e0d425ce506cc276d21eab3396ecd39cdb02acb7d87f03b41fd27285f3a43165f268c8b48aba8f5034671d4ee05f93d94a2c5f5525c223be3ff12655508e67f570c33fbc89d0b3664f07a20ff64324f5dc093a76d74fc8c86fd048ac64069defbdf0f1a9f28b7c26f28c40f517bb21abb577a596f282506e838afcb4a541d1b8c72105a4407f4ede0956575153b49b63fc5ad08e76542d3fdb574ca9672ab3c148be89854f16ca154fc09d81ef1b14b8b175a58be96c04fa9837cd936aaede6e00d3480eaeb6ac48c58a50b0cac79d332c0cebecead2ab533f5d5bdbaa1d9cce14d3528ea3ca7827b48cf2aa7c9ad5b81910c029a8b1c93537f5a0a57de7cdaeec051a916c2f0e5c0107ca33a2f7b8ff1538a886d3dbeb10a09ba0fe6821619f0cea7f8dd85ee18f1ab9eca75df4721fd7676cd902f714d44a9c9e3d362d87037a6e2bf7f842c27c49a79a308bfad247a65a8a4033ce8d6f985c8c97d05150e25d432a1040c96129646df8231c9546654fb215268ee064943881c476cc85424cd0227c1068f62923159b69b29d50a44c1c7931b679e090314e0922f5c9f63ccfac1adf0d810),
  (63,0xabcbd771f59ebc55553b54f52a0a6a1aa5c64643b62a9dc5423c485a3617ea1a71f8d478c4310cb4bf335509d5461e69356b657a6166d251d9e140b1d91cc9a293d5e0e0a3331542ebc861856446828167a7ce77a9ec4cf9ff1d887cfd13f9e27cdf9127caa993a234ac00b32931e6ff59a05a939ffccd7586fed2c6cd2b99da987cb2c94587319805548c7e84da5efd24e4262fa49cb5a347145ca833095ab5e637759026d29484d01c300b0024e7af8120022e6ec94d90dedaab458591994e80ffbb950721328251f12cac123e6bda59261c7c3474f35d74d1c7d1a8da39d5c8b6186a7195511215e49b9be2ecca905ed38d6cc55ebfb52186cebe89c9850b2e3b7f3711ae7055525cc0561f9a574d9f7dcd7c37bcd8b25e58dd5860a4508e7f2ad6d0a3d218af6645e5a10d1edb14a823ea41a60110ee0d2f7282652210081c5b5902ffb0cd660e0d86027089636281d7b3fdcfe8fe2814cbc7ed965f8c03e0c32fbf4b44db250ee6df4735bc431ad6edbe206cd2041b4a8b7b665f90cbb57170f51acc1944b5de95e6d7a9c9abe63c3bc6ff51067e5b058780b627b8e1e5678ee70a1d7afd339d1d99acb76ef332f13acb42e1572eb4c974c7c71111166914e7f4e886a6eacb5dccba2b5fbbe18c6b93204287bf77c3d719aea37c2862876e1a65c2fe3aebbc5c033460ac8ddfd937a3e905f032183a),
  (64,0x858e068c91ca3fbf84a301ca58183e2783b99b042a33cb5782d1cf601ca3dd9d81eb9c08d7cdc0488106fe2eec6a71ca8023f306fa0197d97f4277cb73755e577e6289bb3d8a9b867d842619a91c802f7ca74a2fbb7ad03f7bcbf34a6614ac797af21ebc3a8927657a19c9dc157020327942f20585b00ffd786d9497ecbb3e5b7799aef8fcc4e7fa76c73e91bec1287e75f640d10ac680f77526b3289ba9e80f7458930fe897b70c738bde0211fa458772c0917f11780e1871f6ab0bb06a360e712e2830b20bf6e670670679a205a1006fa143791fc5e6f96edcdcc54a366ecd6e19cff7bb6342846d581aaf0e9ab89d6c97ba8e112140d66bd8ad3a38ae833d6b1af05ea5a2ae5a6a5e81aaf2f1db3569a35ed1b2eef76e68e98589895598b86830f38d807fefc16779a69d0150323666c39c7b1076448e660ed2ee498c50d4655b47c191858ccd64a8f8c40c78594a63f7e3c860f8d55c634806a4b3cd77c562995f335539590361ebeb52b61419fa613fa8e4b27ff55d609495ce8b5017315feaaff9e628af875f41f55314c9fd8c5e9a63cbbec7d1a55df3f95782629ecf5d4eb3ee4517a8ca5caa918c291061e65c07902f902ed7f35b65addb60840a755ac4e895aedf1fb65a253e67bb96ef455986ad5edfcdb83758e9338b44164e40584ccf00cb4e7e9c57b17dd70c3b6c5e57173e28ab177fcf567e0e1356f47d70),
  (64,0xcfb154f5e9bcab9ace43b0bca3cf43d8ccd890da3e6fc982cb6ff0de38492683ca09cc5fe555b134c8a61eff133095c3c744e461e7fd20cec5e618384446bef8c489b6379b8b2224c32fba1cf5d0b8b9c1d81fad8e59c77dc082e2b6c0fa62eebf2fff0ca7f95e87bddf708a1448c26cbc913311cf429861bb45428e8b1317ccb9fb9af189048cf6b8b4383290f2b229b76f1651cea8da22b62c3155da5abeb4b4eb854c504e4fc5b3ad0e4887093838b270c8673c592f50b136afca324e2b18affec09a9aec7ae6aec8f7090a9c3471ad954f4ccc3a3c9dac63c5a2a7809208ab34564d723d5ed2aa06fd98f89cb9e0a8dbb7d5cd3315baa7b2815cc1c61ee4a68b568a37bf15d2a56633c46f128a66a443157496329250a321f80d080bb83aa202d804b382054ba0e5b1d954ccaa049fca820f6776a1c39eb14530fddab23f9d99f7ce464b58129c84967cf59c56899b711dd9529ff00e9a5f8a862856390a994fd92c30dc020698420678745a2c2d97360f1ee8ffa00d962befd9db6249e99523a56854c6d11b941d2c90248f544c9318821bc5c3f4079215a2dc6249580291148ba7beddc2339015395a37a24ee68f17a8d5323109988e1bd6ff17c042908d21c0c4c5fe2ee78c2963178d47dc518b32baef1c4ecb428a3dc5478434a0e0894a7f231ed6e54e8858e5889840a8318768f584ceebdba3867aac295d1ae314),
  (65,0xa1861b87a58357e8d034cfdf929b0568e7d3c65f40c50dfe73c6d0a989b2ae6fc9d1fdfbe2e63093c4e0592b4abb7dcc926be14bac24ec513733cec9cf14042de798d85806f84b4a84cbe5947bf07234b1e5aff51c0dd30b0f32b6cae556ceb6abb94aeade7e007cc1f49d46ab6b8b4772b64a932a1f6f8b91ff23451410723c540690a210c63e87661947d1adcf5b68ca84e3a999dcfdb5e25811b56625ab1c1ba428cb1b5b82a7b6b7bc5dcf903d0382fc262b0f8c4f5e7469e7139f0bb39e59c93288dcd75c50470c2343f5ea51f0e8e505a1bf1eaf56adc20b30c1d8d784f28f78a8522b5b70b77f3d8421c22656b80659660d3dc4679a287f8504d06f9581473e9881829609d7678507c04f4484147d4902dfef037eea417b110fdb6443cb4e4c03c7dfbc2b0e070d1bdbe8ef67bb6e733e1df10678f13f01cc6cf6cda799d46862837a8d8afca8b3a5bf3cdae0916c906b141e37dce7140931ac0f0153f936e809e0677374310c2679398bb32ad6e46cdd53cdd653926c9530ec4ae98bbb7fdd339e5b73f843c3347f7e7c39960a10773980ef9c98531693a259658e32fd3e913b0099e70cfea78d393183ab804a5babf06290d1bd1029f3268674e6dd004a49be88b0166dbd9907cc23bff5b67e31e27d00cd339b0f20c018ba068bed6fbe8c21c1eb5026ac0b592e3f96ca2b502622297262c4e9a52878b18eac2222d12181ff2c944b8e),
  (65,0xfb488233670408d97cc6e0406d06d16abdf582ea43f517389ec42bc936987c235f46fb309f7ef7327f960824cd5876ca2fc45536ce873224added91236602a0f70edc6b19c1dd13aa1f611e1067e271c383aa0ed532bca4e56bd1cd0c84c49a54c7e74c2fdf0b28dc43f2da568eaa1dcc06b907fe400001544e9c51c1d23be467b59e0fee8e8089a51ff6fb9418f60ce1fc9f77a3616ecb5df8adb8c3c79baa3818d2dadda0abe4fbd4cdecae051a89a8b95575f746ebb26aa5067acc1a0d4d9709143d4e723c0337c628569b8088846f27a3ff47ee4f105a71df97a1134e99d65949c9cf1a472319982c5866d6b763b1e660fa3310c670476e72ad395b68744806a1bbec975e803379c6c07e40981421c02197df1aca3b3211465b518aa91118c61b01e1c3f8eb7b0d0364d7e14fd9ab52595aacf05236f95e94a7c757fe8c1ebf40eb42abea23e5d51db6c66dea937fb6294409daf013c69dd8baccb375737eb501295066b970d5023562fb2edc15174c0765dc98adb97207013cdd2916b473b2b7f065b2eb463ab13e94ab067d992f65611c98f04ec7a979ee4f1cf7e76161f94a124a2005af79c35356d966ec5722575bbe6a05432b446ec227b9d581b57c1c90b77436a34aab22773dce7dce754c2c00f084c23b02a16bab5e9e7b66354e64c7f0526c0d55a60be7df45d7a0145273b978b365b71068f14066e40195e0d4549209fee8be823),
  (66,0xc37f2c69f3a30981b089a498a37933912c0d05854d71414982fdf1e83d09fbe642be2af368ee70d8222f36f00f73faa177dbb8edc730d54067d6e9110fcccd07d9f6b8fbf2b3186cf3d3eded792aea5c462cdb67215df5e9eae106d4c209554f9c3387b3f1261cdf0ea768acacff531303543dab179040167603404ac100d97eb6e80b50af09909299318dc7eb7543b2cff93d8e6aca2ad42994035336adc9a0dc93f0e457aa443bef283f19a2ea46092d973fe3498a7ee1ee0b5deb35229b189b19a399589ba5a038c7cb1c5dd5a91f14527cfcb170ba35a6cbb129c39eee88ea1e33bb913aa7a11c9e3936ffa392a8002b4fb074b09909ee6b123a745ec90a773a99cc56cad3689cb889bf6321a2a1a6e915e7fa73692089a920cb28f20bcbd66606966ed52755a898731f052a0bb4a265d99d67a813e2d93965ba61da5f55dcf2554ab4f26c609d04944b87bd25b90130a4d18c99c8ba68d989242aa062a2459d224503adb3cb9666029040f372da413e3163d0afbd9069bcab48e464ad92ad6381a6352e50103500a2b18c5297654eb92822e2d6d47bf45bb689f8a65c09d3fac90b2e25c781a93901b23d887fae5bc4077f1661e3c9de3c6c1bcb186a048d0aadb2f1c616cc3dd83a08b3b784c77880f55fef96e0f76043b3304236182f52642fac65606a083995128dfaf8ed81293b3f8578a7dbe0116959861e6ce167f63a0eeeb14ac759fa0cac55e162cc36),
  (67,0x981f4d09a48e16aed2e2619514069ba066582296e8934712344a800a7d31ba70a8593f9572a59f560fe725e8d22469eb5b54e47c51df5b32a33ca4877f79f869daa7738ff05d3035d8873991de51c5c5e3cf94da37d9fc6f37f3aed6467e16712ae4076538c039470092446f191619657046718fa22285e12cee1da2dffc49203b0d4dc59d78883237c5420f1080f0e8425cff0333e3c6194e575e73f04d9e42b35ed40be1dd28f847b87720971e939f0723e0a66a27078fa0aa7d5b8244df76840e1c9f56fc1d8a6a80dec8f63f20bd734fff7238434666f66dfc67ae170accb5d0bf1ce9be858f503ce7d5b46e8a9b50b164f8fc861abdb692741ee8b14db219536683d646559a252fb37a79f050d6c4458cdf8f232a9f4ad45e2f51e10f51ebbf95948dbbb7e65d7b9571e2d769d3b210e3b8123eeb983a30ddb5bf42dd3f1c04201819a943a1718becac6b40cf73615ed8e1f081964e52beb3f5d763c0fdc72fcd4d54e49022b881aabd2b7eb8e6b703c199ed70968c76deec7aa01cfc603d1bac6f8832c43a5fd36f74cd46f626383a6d2ccd83a36e23e70d8d8aea2cb38b49f9aeb4d2d7b4ded67cb577b1acf1ae74c816a32e0e9b9e73b604d2ef5627d35f30059a2f6fe3e1d707827b4028e0a75cbe0568674dbe60ced343b8ecd2f4867257a5b531978b2d47a5504fab329798c265ce51e77647cd49871f117238c79764bbede71658d8c6f22a3ff9b06dab1368aa92c0d30a1d),
  (67,0xecc88856a4646d381d64da8cc0fc1c351ba62007cac97ca09ff3f605f25fd9813a6e652ed2ecbd3eb71fc97941974549a7c078ca486f8d569d88070cc358a3c1d60ac1e00a77e17d050cfdfbcfe86895130e135f73db21923858a15dedb88137cf5591a79d9edec9e3afa78ef1b0db046104b28dc675bbef9b921973bef6aba4e548e1c89052d3fc18397354a1703a50c5902b8d70565b444b53a98440758ee7d10672bdebb032cce33cfea63f584485999032f9a69821e7b2d7b9499ca8a1ce1e4fc173cbad8498bbc893f10f3cd00531d8e645110968f4b7a7174b423b3660a20d623af268b443a05ffc31b610ad52dcc809838681f099a013a9701b60186dc1e32935f8d0d8b86b970398bdc90cec9a4d07ecd78f4a3836f1098906ecb795e586dc30095cf1e2007223f5ce2b89be94b87d4f83cb6eaca2a77bf8b89cad84be069f622061e5a68ecd47e0f89c4ab392f20eda9cd452964ac7ac43909eea1ec46edf036413b4f4d7f1aea76f323a027aead2a3760f83a6635af23559d6b88285eb11caba0c05aa573558bab9400d0b74d6a9e99bb264d0960a5517be9a902f96ef369e517b881e18a450d3366b19c20af2d42a547572910b94b2834847bc525ef739af68c099e851ca6342850f1780243784e241a0c573cbdeb4fe9553f53deef0d627f9327a417e3372b6bb0d4ebc604bf4f8a09049c630f2bd7232d839369e8fbfa390aec1268f59d484bc55726cc96b513a6f4206e3),
  (68,0xb84fc46ce58600249b70a81aa4eaf3942bb5c77d615b0f8183db486b39a9c3d75333b34820663a1040bcab20bbfda2f0ee5654b0d18e1484470da6daf99873900d3200feae63a7735e0a45fafad2feaf4feef63828abfe4df71ccc4933faaceccb911dd0da9fa9a163805121d58b8a8760e99fad0e53e7a74cca58a71085bcfa625931680280108ea50065339bb7767e1a3dd3d1678984b748a2bc172b6eaabc840a19cefe6332fcdfaea07fc3bfb9f2d8bd19f648f3735b66e4fb9e4b4ed412a4489899d33ff21d96ce45559c1e9cb230d5c1a379b0b241dd06a41c4199f9920277361f5f798e9e304dc3d1de0c97dc13ceac2e103f496d02110732e456bb95c6077fa17848f1994bdc3d86e9c7421993b752dbe4dea621992b2b15145e64f3f991afdc0674b269cfb90aecfcd9478a1f798faf897df397127378eb205f64da9543d48db64219fbf7080438cbc3ad165528ce768bc3ed0adcb267f408acd55bb0641f225d89d871da9252de5f788e53e678dd1a095487f3b865c869a3dee8703dcdec82a82de48615a8e072ce253bc8529197e5286e593c843e2bd189cfac0eb8354dcf7ef96e1ac8826d2a140900bbebd8187104e42b00a07a80a28cd33b1f0942c7fbf9cd56370d85cc7ede3d8b4fcc683477dfe6c30eaeb221307d202607d19e74b817c436854df26948347b6830635c1f5599b7a8e7b815f04f427379b64703bb6c0bec178df9042cfbe5a72b780a549c10790bdec77369171fd151e6ea),
  (69,0x8f7dc43f7c0fa643b474039a4971dea5ef63613878b4934c910f191619e852f960aa38b92f16c3322f65aac54e461f3cc00592d6269f698df3b793fa51169b1b3ef2a416f187c384a585fd346da4369ed6750450982661797618f62f188fed09f2f4f03ad5729aa840ebe24cb914a034c192d0432755630a8a08f87b02a4584541902b06bf5bd44c95048073e361cede441783fc89213dfdd5411b5fabfd60c7cd54a434fba0a960f7a5d65b77cf23eef4cc855a1ebe0ad8c2be40239dddeceaa6f8aae41df7ef4c249cf6623a5233798920565e783be7fbc594cb13598952a29df7635a4b11ea97ecee13f399fd59cf6d87637dbf47f37f5877bab398a54284533461d25fdcfb6216771d2e794568c516cc0a6572fdcad946b0da054391969ba900aee74f9c5a50a70a371927e2e1422ba79b918126c6fda4aa695ccd8ea1378a6f51ddba4ab341b9433d79c03df79dcdb1c34dbacf041a7c6cccbd6e06564f22736065aff50c517fb51ad380710b56afbe08d5213ccd597df423369d489929f06be2b2b48ce07c7b219190e9a1810939917902174cf501696ac340256666f119ace8ce3fcd5331db599f2eac5faa5961bf69063657448cc9a79d8dbcabfbd536421dc68d86485110b1b8922d46da07da398b0691c2cb97bfd72c426b50664f897b556166446e66fa99197b05d3008eaad74fe65803ead458bf7d76a2becc4828291333ab35ebdc8453fa41a92c2f0b4ae9cd5555534575c22ac4e0f716532b99749a8caae848ae),
  (69,0xdf7581fa47f33c2386ef5705df876a8ee7f718be3d839d1f9b4fb5bb8badfedc89c1dd95b4294fd530f8d06bedb5380a701425a75978e2bd8e7817893a9c751476f8fbffa4d36bb5a4d74f7ac0668fb2d8a0b64e7e4df420e5166a71b4a61d9e26b9ce61c76e70acda5b035134dc5dfbe61d44e2820d4d172f2b4794801a2624d8b92d77bacc87d24297c8080f8181fab709a63536adfba3627769b152030e99d601dcf987d75d45e7f3274f3c291b8b15265101b5e09d1311248b9cd23aff93cafbebf881a0f7d2434a8cf6ae1666bd4198b8c6a23adb15df9b4e48aa8d36c16ea9e25a439e0952c172bbe709ba4f003deb816a40ebbafb44825b68cb80527f29f2b6d63b21710fd9c2eeb689c685265309c3eab30fd67731d0e6ab4d8e9d5ae3567f6203ec266bbd7cef9c66f35ec3bace6e5fb29c7ae2c32da770648e88567c55c1ba365a6e7eaf1d0e637dd10d219552feeb3754a4f46ba96ac30cbc72818d4d41fd17e89e76601ca9c5a4df637d4211894bdf21cef3564155ba4ca979b1fd50bbc751d3d1ff1580080d8e8a1ac9f6b0950f08f42cf7f1805a17a74da04ac7a2db00acfa3cf97e3a08e32b0a24a785aebb385e365a0339ff3e63d7a1736539bea70a19ca28d79f4d6b95ea310a38990e671735a0ce09632a1316ca402098ccde7597a8b64841d1c7c74cb4e7b77192932404a564c42a02066b4cd129160062828af09fd9384c24b2419c0edbc94029ded02edafd0a45f6c55030362a32b20f9afc44df52dde2),
  (70,0xae0608a296e95a9656b34a66ee434aa07a1aba14a5d58d557c0f2a9c85b191ef58cc22a944fb3c670c6d1d0aa067d029143ffeaa9a6f0fd8311a000028e97284ff9c4f3cfda8a4a533db889ebc25628e0965ffa3e64652fa261815804626e50ee850a9f548d9607b8ba025c970d67e63a55e7c2b8aa9ad3308bca9df1f005ec2afad7f2736bb83c11df098fc9bc5d95700d596598e6acab9d31e8fb33f699a16a063cb313dc8e624822bb1d3fa3a3b978487174ae335391e59e387ba58f3f3b78956f15eabaa0e0dd26519c7f18e614c84c09360fc4331a44aafd24972a09b155d95c0f915a203d2b7ada96524165856118a9ecc058f5a685009e5b53bda3974c8047d3debe958d61bb4e9df97bc76631a0048103959f2a08b7000641b622efb9229e6d8350498b12ee89851f13bfa246671a2248e1d76cf1774fa87a0ff36530c7f3baa1ac5c1781d141659585c388faacb426b17e135d187974df83c8083eca4e2066d344c0a0c0e898d3b93e1c3e821c3bc3c1dead193e04d9b8ab3803c83c2805236c55139cb8e41fdbe4b130d1355aa57e8e7f5ecb438a8c4df6bbe73e4700476a37cd0ff575bd08a1d05efd234eba7e52921d7b19a0c496f2191679e900dd0b188d536b979684e0961726908c5e24789c13486e8d7e77bcf1d4e089873c59dba5e6617cee42c88761777216cb48d31e1d51b9f6a2b107b7767477c9338836253189cea86282f08a94b6172ddd39990fa171709c84bde6ed753e77b7714982283a4c9ed219c205c315338cdff98),
  (71,0x878b97a19d8027401d0d381beb4fdbce310e16b8afafac90b75964260f74b20787457b083d7530c81dda16f1b05dcacd5bef5e3557e081bd74dd3f8e6974c090973653995c852f803cfd631371bf367efeb4bfcccca74c0c2df9e54cb4df7deb5a33eccea3924bd6e2dce7cbbe0f4e37fd82360f7beebf4a188274a25ec12432cbf9c2ba613d15975ad7dcb50c2479534d0d231924db58f0f9d251b8ed356621dea0019508536ca6abb6a4811e19836070e760295ca1551d62cdcea641d845d20b96ac5d18be1eeab0ff7571b9caa83475945e872e72c914029988e3c84ae3fc818999cfb2112dc4d350c3094cad463383665e5b8ae56872b6fa6251ee5817d1798ddc1bb725c25f63c9db873ccb1634e03a4136ad3187b65e700cad6c992afd0a8f78617cd7b29129758425580dac6ae5e799d440820b52ebdaa12ad59470469a18bcee3c2848a32d1cdd134a6dd606031a0b63da868545deafb3babefb2097ed6a8f66beb1fb2c9858503acc125271438dc7cdf5955385cc08846e6ebb250ec3902556606ae63f00c01ec1b29f55cc67ef3e525479c17898a40805ec923d6ac130f0fe2448b3070da961350c5fb1bd7af5ecc1129c7aecb8c406897f7aff10f8b6942baaf9aaf6da9c2afb1cf5e8d296d20d7e6bfe4bbcc3acf82b6d6e8197500e2f3ea05f17a5ae4dbcb0f66b83a1285bf7dd4fe7e9990ab8b6aac507121a8119dd6ad01bf2dbc87ad8b2d09e45f954c03491d5974a5d267208ea7acb1ad3882d7f482d9e160e6a86666607dc272bcee6b68f02641041),
  (71,0x43c82e643e0286a2b3)]

def piHi : Array (ℕ × ℕ) := #[
  (25,0x89546fc4aa37e2551bf12a8df81b34dc0d9a6de848aef424577a122bbd0915de848aef42457727109b93884dc9c426e4e213727109b93884dab3f9ed59fcf6acfe7b567f3d8cbb16c65d8b5b8da3adc6d1d6e368eb71b4753ec81a9f640d4fb206a7d90353ec81a9f640d312d7e9896bf44aa3da2551ed12a8f689547b44aa3da2551ecf4246e7a12373d091b9e848dcd59fe46acff22dc6d696e36b4b71b5a5b8dad2625b41312da07a12463d09231e84918f4248c5b8dba2dc6dd0f424b07a12581e849a000000),
  (25,0xec8327f64193f938819c9c40ce4e2067271033938819c9c40ce4e2067271033938819c9c40ce4e2067271033938819c9c40cdd40e4eea0727750393ba81c9d59fc36acfe1b37fa879bfd43cdfea1e6ff50f1975ff8cbaffbebc5ddf5e2eefaf1777d78bbb71b3bdb8d9dedc6cef6e3677b71b3bdb8d9dedc6cef6e3677af7a19d7bd0cebde8675ef433af7a19d7bd0ce9f63df4fb1efa7d8f7d3ec7be80df57406faba037d5d01beae80df57406fab9896b3cc4b59e43d64721eb2390f591c87ac8e2551bf12a8df),
  (26,0xa4085da902176a037cce80df33a037cce80df33a037cce80df33a037cce80df33a037cce80df339c673c2719cf09896ab6625aad9896ab6625aad9896ab6625aad94c61aa53186a94c61aa53186a94c61aa53186a90f589e43d62790f589e43d6278d24f923493e48d24f923493e48d24f923493e489546862551a189546862551a189546862551a18583d7a160f5e81b346e06cd1b81b346e06cd1b81b346e06cd1b81b346e06cd1b81b346e06cd1b7de2b5df78ad77a1224de848937a1224de848937a1224de84893764193dd9064f),
  (26,0xcdfe95f37fa57cdfe95f37fa57cdfe95f37fa57ca2e05328b814ca2e05328b814ca2e05328b814ca2e05328b814ca2e05328b814c65d7471975d1c28ce3b0a338ec28ce3b0a338ec28ce3b0a338ebebc52efaf14bbebc52efaf14bbaebc22ebaf08b71b316dc6cc5b71b316dc6cc5b34aa0acd2a82b34aa0acd2a82b34aa0acd2a82b34aa0acd2a82b34aa0acd2a82b34aa0acd2a82af7a0febde83faf7a0febde83faf7a0febde83faf7a0febde83faf7a0febde83faf7a0febde83faba97f2aea5fca7d8ee69f63b9a7d8ee69f63b9),
  (27,0x8957d2f0ede9ee1dbd3dc3b7a7b8586cad0b0d95a0e791540dadfb81b5bf7036b7ee06d6fdc0dadfb7fcd376ff9a6edff34ddbef25707de4ae0fbc95c1f792b83ef25707de4ae0fbc95c1eff0853dfe10a7a13938f0560a5e0ac14bb213ae764275cec84eb9d909d73b213ae764275cec84eb9d16789ba2cf137459e26e8b3c4dd16789b938a5f7088b4ce111699c222d338445a66ea06c6dd40d8dba81b1b7503636ea06c6dd40d8db2e090365c1206acfdbad59fb75ab3f6eb567edd6acfdbad59fb75a39e4d3473c9a68e7934d1cf269a39e4d3473c9a),
  (27,0xbaf6db9721c8cee43919dc87233b90e4676e4b5e6dc96bcda9e8b7b3547e166a8fc2cd51f858b5f1baf834855f0690abe0d2156cd55aad9aab55b3556ab66aad55d905ea9c96bb4fc195e97e0a5d2fc14ba5f8297481f0ba903e175113706a03e3b1407c76279564f4e3675d9c6cebb38d9d766a11054c4de3c989bc7931378f2626f1e4c4de3c96b34c72d6698e5acd31cb59a6394cad012995a024b894c497129892e253125c4a6243e753c87cea790f9d4f1e22ab63c4556c6946ae8d28d5d1a51aba2d0153c5a02a78b4054f12afa5e255f4bc4abe97),
  (28,0x82b412982b412981bfbdd80cb68b80cb68b7ee2bcf7ee2bcf7dee6657cfa0f47c05b7d7b116007a1d07c7a1d07c7928aeb7928aeb783454c783454c774007a774007a764bb9f764bb9f75576bb75576bb74631ce736ecdd736ecdd736ecdd71862dd71862dd7091dd36f9d8c46ea93b06db4e966db4e966cc09726cc09726cc09726bcc43d6ad7f0369e39c368ef47d68ef47d67069da67069da661247c651df18651df18651df1864299a063354216240e9c614c910614c9106058495605849560584955f6400f5f6400f5e6fb815e6fb815e6fb815e6fb815e6fb815e6fb81),
  (28,0xba0fa82b91b4fcb826f70b7329ddb63e444b455904b455904b455904b36134fb26ce12b1788d0b084388af8fe3bacb2e42abbe8e9abbe8e9abbe8e9a9d5e14a8e18a3a6f8db5a6f8db5a604831a41bd1da32778ca2331f5a04a6b9a04a6b99f5610d9e61b5a9d6d6349c791099b84bd99a906a39a906a3999c16298a7c1c97b36d096bf17f95cac2895cac2894d66c593e215c92edbec92edbec92edbec91f966a9010b598f1c5ca8f1c5ca8e2802d8c3f4e68b4af3b8b4af3b8a56a338a56a33886e0118779afb86855e086855e0849cb95849cb9583a866483a866482b4129),
  (29,0x868ce2242cc43a614796fd094860d83afd8f415dc08e0aee047038e50f80d2cf6c02c5155fd91230fdd43727d7b9373ebdc9b9f21cf38f725cbe7b92e5f3d8c5d09ea7a380f26012877c183ebba3ab9dd94bf5eebb1a0c74e475cb9f80d5dcdd7bf0e5f789372819943903b6ddc635080e03d7c86f2a66037581cd9b8d834ad98f0df6c4d5a0b56f6949a99294cd3d4ef369704ce34b82671a3d8872d0f7ed067879f933c3cfc99e1e7e4cf0f3f2670d735330c8d35967bb70c955280633c0cc3160efb9873611ac39b08d615359f306c97a58364bd2bfc9b285ef082daf3b2bb977f0af6bb04002),
  (29,0xc58bb06e1d17f830ca349d8374a0bc04bcdadfe8d0f2f98c78179e9330bb0be80dc919adeded2bd76c8c59ab5cc011da2ebeb2cda494b65ddf1bb274cc558460cb6be5f0ad5e3b2e4af1d97256d789a6b4d39c9578cc42aad208f54eed7b2a1bca1b4e014bda60c4e8524ee56e908e7b1465e8c4a1c0c09d06633967f603553cd316a9def5fcce7d842e701ac21371908c9b8c8464d4c15aa64a6947306a9669740f0dcb6362b653785bd27d37e9936f934497ab386480438d221969e8f24019c717d3c236d5e8f1a769db8cc1234c5e665e62d4a7f514bc8f089e41b2443acaba1c1c3c90d19c44),
  (30,0x90591f5e3e877a18ead87ae38cd7038d01f0a633136c48c0d9a0a2b70b49896da9de23cdfb2883c3de61c2b44f8690a596167137584e50d220fc2d9d82fc5f660afd26181caf1a6026616e7fe244a9fcac0d47e36abc5f6f1ff27d053f05f22c4e97b96bc81ea8993c79eb22fde5c3df6787ca135df157fa770e1e55d772c2274e85845d0c45da73b6ebf9cb0a52c72857ec5c82d4af7116fa3dc17ee526fa87809b9dc2b36e39f4d9b60acac6d088661b1451596b9a041daa96b2c6a6896b9a8ae02a69743e2da2f3f516842d1cd9e2e414671164759968898665a226194a2ccb64eb9d7d91c5c7c63ba30518d00117),
  (30,0xd642a6ef5167f4dd365a7f747dca43d088a9973d5cfb7cde8bfd330f4abacb85eacf285dae8c8e6012f1fc6ae8c6fd56cf19185b8c49a81130bbbb25c1806cb70047b11bf5aac9ef7b0b31bcbac1baed3102eba9500d2e86b580b9268002dee0012b60c6a9ed277a6eb3e6a9eecbc951eb1c0e92ec055491af9b279aba9b478acfb3b2eb01b92baad579baa4a78d3a8afb81e9fe1e05a6c70cde983f30fa51b75b28fa82b1a36fdfce88f9cfaa14a1d3681571e39ee7467e76d769c9c846dea6f34b679b15ed066a6f07198f029b261d7fb39781a8aa5c1df589598fafa529294f93ed64a64cd88f0927ee2924535d5b),
  (31,0x9f06a84b3c24aae67383b5bce241cc99b53e63f3444fcda65acff6cc2c312697bfae172d59a0de5667c96ca52cf829392c0db25b7049e490b37cc8a73d3d903b9c291e517c66394bd32c6a00b648ca7625117661d6e2a0697044d5ee4b88d613190fc37ef61c2fd7ec339a0db856063390952490a0fc7962416f83c18246530b0266e85a00fc8113fa565fd7e75029afc32c609f58890b3e5572877bd51b14f58478fde82bf48bcc86992789c7ecef00793b5ddac54cbb4aa59475de0c12eb04d8c5d2b288839eb6c27731f98c2e4939e2dc4dbbfdb83092d16fe6fb70df16b74dbb506f3371db3796d659c9eda13f9f9b1c5201b5ec4969),
  (31,0xeced513bd73ac31ba8bb9f0f450f1efe751f44fcc04088391d3ff8f1a1cd0de1d51fffc14774ab7d4f2a3ef01ed22dc76d5abb64dcb13657332f6c15b379d6db767faa9ce3634f05b40e929794fd14016719fe04bc73a06acd667a5337cbc33fd994a989c7231eff563e9b706c6df1be98b987f3f12e58dce1a57400c25695cf8118f7e2fde67efdf51ebddbd53e6bd7845005eed32e04dcef1e56b90874d36ef6dd9ad9a248b5a9b95bab442d8eb65e5cf52c59784cd8298227af5eb1e75c1d8036b4e3df5d5e53e1eaad6297953869926a1cd6a2d3bf83e6a6a93f954ba6ee1e9302682d1e6237fa2d7f42b43c741f683bd380cfdef34e),
  (32,0xb1b15c06b09e82d3af6d1f90ae1d323bad476cc3ac160963aaf3ead9a9d1cc7aa8ce37eca79cd455a6993fd5a595ab3ca4b0a07fa39dc6b3a2b8bc06a1e2f641a10d3065a018e07d9ed837d59db6190c9c93fa279b9faa2b9aba9f1e99e4d90098a4301497ce6a10969d05f795d684da9500beaa940c6e6392db09f8920543df912038b7900d5e798efa84298e4347ea8d5e3c8d8c4b62138b9425b88a9fd53189e898c688f4482d883d0bb2873975fd8635e03d857ea3af84b8221083e25b5d82b0f65981db2f9b81333804807bfb5a8001d2e77f2c0c1c7ea29e977dbd92b97ce7cbeb7c214a2a7b2cf93c7a47ed60799ff5bf78e8b8cb78317bda775bb4c3),
  (33,0x85ab72c44257c15f20eecd465059d13a98200683cc089de72600bacfc4fea29ac87e92708abef90eb35f48fee80f89c6eca7b87b802bd51576d1e7add132f21c1b14786617d83bd76ea01dc58b1acec6246537572461a3a5d85bc5cf951c4ee64cd4007276d1b238d829065c47d0e22e0b187cb6fb0ce0d37846c0cdb927eb36db34c4d66ccc403eb6216a055ae4cee4ad57aedb66a0dde4db4a7806d9a2bab502cfdf9f6f67294fc033390a5f997dfb550caaf334264c68ae231fc342a98d7edc4cc56f8197621f0f7e30c70048d83799f42c0a9f6a65fdad3d0afa4e26917aa5c3babc1239eb5d7fb0752e60694797044e6b2b74cadfd5b1547fc2d36a8bc967527f5cb2872182),
  (33,0xc8b5838fe3a388ba71819b68f89c8a687c3946aabe126122df040f78057fc38700bede32935eac6c8cef0bc709f75fb7988b9f28945dc6094f2ade7c3d016cf9e926b56a1e9fda2ba453eccb62df763ca896db0d26ea9d7d829e3eb9fbd0695ae780b6ac4260a2d5888073aa79d0da7516bc70ea7b25204534fbdd8a966fa8b74902e2aba3763d4f513d270b28560cb7540a942489f6f990a4f3603aba7564c2e3385ee5d79b3b25dacd36826d665c455b930cbc233975aaccdcb2f5e9f2556cad3728be776293897813494a956c6464662c7215920868fcf2a2dc77510cde37f5dab51a5eaab38c6133f7c5be15b1a2a7b14af137378f588dc564543ff780121c8626c30ce3e3c6),
  (34,0x97593432a5984620d95709f29251c3847a9378c55ce4a9b54f091b28aa2242aca8aa8fc6242da3b93bd468df846f0a3400ac188c1b24ee22d3417488a6bd0db2261b2ad1889a2233e1ed4701b86d7b820e17e950e48502381d61093509a834b4158e0a319aff81981bb160318acc17fe4f5f21fce4c48e7e542aae9f664849c7cb7ebd59efd4ff7e7b3293eede991d1ba79ad3bf49e39afb30782412c71dd48881a76934722dd7149e0574f707da5d0c22a22737d23179caf9205e721df6831c5118cda708959595bf670c096f2dfdd85b99e01996dbf8c66db3e43b896c4d49a51aee1ae026af5bf191a927e731699a6351da35edb746828205619d95cf8966e3ab8d198df98b7659794529941a1ce7),
  (34,0xe491723f78c4f0041e1a552663814672f1dedf5ddeb7600d2b7dc0df5bb36a5f9694d938bc65b5f941a24d67e3aef7547c465dd3bfe82db49b0c8afd1187c25f3e5be166ce3f711a73334c743cb90628ab28e36ce3c8e8f625b1e921216c66b864b314d964b7c3f1e778f0a880924c16161a7b00a18d2ebeef64e82f6d999f5bc668125aec78f84fb9fc26766e33a6d85b7959cd2ed9ec9dddb54228d4ed070ffdcb2d7cdceac6a90a54b0a2e2dcebe032c30ae5eb32fab501b1caac2225b6aabd26945a9e59823ea2ef7754a7a5394b29a6820c9a577f01da91a3b736a370d2706892ba47ba152cdb5a814c3ff29f3c6b37679113ee99d4491e7670f4c6d59b4cb87c268b9c504993655a9e61730d49),
  (35,0xacfa031a957c6c2876ab3a9fc254dcf750da89f7b9cb4f24c901299dfc5c3d2b6616bca4693676146921340688ba59ecd09490bbda01096d073e032de9277f08790ce759cb6f9bfac281f360cf4de268506ba6cc8c184659814a3e912e0b47bbe58456ed14a8e89c169424fa2db2659c1a8e49088d95c899919aa904a4e4b51ed60861239f1d632c6d1728db8cb827925177c4aee62b4d9f7fc4f5496b688fa1b81110505a68e1d32d0464331ef79485900807f09617b6820f645671c17dd9e758229c56390294f5f7601e23217bfd25abd07ecb24b76fc09533b1f47e95a03e29b84837b85531f4f55b55adde7f859f33c905a3ab784af4aeeef1837729daf7f8bdbb017b2af754bbf9e0e8f3a1c19ceebdf51b97a3e3fc),
  (36,0x83237ae4882470f45d81733a1d78098b70427fc5d61c07ef9a31ba7e341e0767d5c77b197c9415c187bb6b5bb27adf0f5747a1c67034794d57153788ba2fd177c4353b976fadee887630944ba757499cfa74c135cb673f7df670733442a9b7285a3fec71bd41d60710cba945704a120d16f8a4657b6ed21cd536e1ae795f6d60d57ed6ca8abf106bfb016c26b479d3936a9715d9b69e4a5e68693512c6e68839713867d21b5e46726594f9667200ba965be9c6be651893ffc64671835663c9a6424632a4bbe1627f7ddf861d1d3259612f9bc07608e58a105ff2cf29c5f592e3ef5ebda4c205e221b3f65d80d80d55cf2aa6ed5c59fdb9c5bc5222075b22ea9a15a91e018d5a00d5948596828cf558daef637584336e0357aa8a13a5710e8f9b),
  (36,0xdc54b57b1daea3f107d982194d8d81c44d74d6b8c24bed5577ed48d3fb32f50d29e82fe3d144006dacfebbf662ce95acfbecd446ffe6cbf2bc960caa32602bc955c06ebc80d20875c6c3f788dc57cedb5ec437f002fc2f7bbc52c1b6ebaa2c07829642bf3e0c131be0353798bcca96b5abb9681a6cba61be2f4b92ef8308b800c8eb5b6d1ebc75b5a7a72eeb47ca1513b35387e07b22ef5e3cb1098f4c7afe8c5c26aec727ea8adaa01454ac8c069879a702a452996c9fdb1986ddacb89763a26ce9676fe8729580cfde7947e39a2a938439d91928b2e50c918c691d490972ea408fac732a68eca4e2328dd9d8fac8cfe61d7b8c0deca5e8b373ad9c8a3b525298956505ec887bcd6b6878d40b1186980601985be7749e84e20bb8584087cf6e),
  (37,0xa68668c95d2ba1d9dd2918a3182d46a545cbfa245c5f8c509caf9c9680bff383b3e4e0fb929e210f0f14e8dc212e27063b4f5f362d76ab19a17753374c8c4a4d3260728405d2e42011af96284e4c34a97f31c3250e990437268cebb1b9252d290648b106be9e41cb507051f07b9c7b8e97bc22e46d68f65ae330aeb3d517b64b0388af50b4c3450790cc0a24affafbf10949d406876a1b2dfc3450301ee16b2c19e509a18b02a83f645b35c18e98aefe0910cb0f902dbd9d8c80990082bbfe2bbbd19fbcd22622fc44e875c7d52fabe73e426970f9eedabc3f8f5d6570897a20faa9f3cac099bb1e241d6162ef9443dce770518cb53b20a866b1d5fb29266e97b0b31c73fd83126399f5caf89ca04a34b2e389a386d7109aad2d3828874fd5be614a694ddc17bedf),
  (37,0xfc35bfdbc7d496913c3e3cf57563eeaca73f8f5bcbb64dfa124a9dd3ca414669be1faddaa6ef6e671e376f0ff2f2bb15b96ed9d59f42f65e949a52db73e3b64b87991eeb367c99292863e34e8b80e70eb220f93817cd4f5fbdd7a6ae0dd7ad75726e0620eec36a804e1adb26a08d77d7cd8a9486b3433a5d3541647d5fa74a164e1d246d37a7e874cc64973e3f95d5b9c70e1225cce3316f065c814518728fd5afff91e166297c7a43e339e32cf7b52714471d1e387977a202c287d153b60a2fda9630018ee6677d9112ce6bd8cee91a5e2a4df5d6ec7430ce373cf05a91b8b3f7025dbc134a1b6d94b6873d6a4d093feb3fae18e3596895f96ac6a5913bf610703929af60c9950571f59648eb479e4e5d5802c536aaae4e5001d4e51e5cfea2ca9a4f54f3741fb3),
  (38,0xbf59da39faf86b639f6bcde86ff3eee8eb97aaba6ae43c12e4d2f807fb800051d22db37b3781b59d39f3d6d1ba19664b3426365e6c85e78b58b0ef664c2abf221062aaea42779cab606dbf18ac6090112ead079df8aaa2484d55aa42662d69a7f084d4ea9b62aab71a5c33fc2d692be96338a39dd808d68a34e181ea17ef835fe81c9f4a389f67c33136797b191ad9d56e725ce714572af99b4d87983e692d8f7b2994aed6d56613092cc7974f059e52594e306e79559b89746518609f25936aea34be49d7c09b491828bbb3a4242f56df8fa085699e3ac76d2bc8dc55bd3763367281718befc2b3f62c1d06fb68a2043039224eb1b97d88576626721dd38b5438693da34ea16d3950eb84d6c5946e0fe862947831eda4ac20916a1551816d43b60e025b8d1887fc14c310dfbb45f743),
  (39,0x9170950f3920fa9829723e2e72f30474dc191138dacfd81c9197f7b26c22f51593e145753dc9768a022972e51236bc4c2220d856f9cc3a94c82a98670510dfd0b1f08ef5e12c0c5db341e92b1f8b82f5eeddfd0436889bbe0506fcb4a4034d3264a7f92fa0430fd7bfe41f9f7a88072abe8bd1f3fa7c46d3b9c6f6ee2f5a05eaa4103df3cedff558579109bef2ef08c875919ddf629d733b5aebf98775efbeb034ea554c62f9d19c8d374b9d27467ed72e3a96520e447efdc81c596250d9b8542cac746fec1ab43ade62c552f1b9df97a9336dfcf1c456d088bdfc0d8a4c26429ae76cf7c5b5751a03e76a37e1f6ded30d732b55a35aecb4b3413f1526c677a3044cccd9b3fe5159888c7cf3b2bbf116d764ceaeb45ec84dc80e598dff964d0316cffebe262352eb2a6c322e4d19d83bc4cfffb026bc54ac),
  (39,0xdd751c2f4db8025e8bdb6a3ed9679ec9055dec7d7b40bd8d7ac93aa4e6353892086de9be696503d219b7a7b5a171e63acb3d6a062be66ff53da70cca4d12cc7969b164dff27e0fbfe9645298c286c754a9b6978c0c21662f12e7cffefe1b7df56fec227fe66ad81c4cd9d26fe7aadcee5f2ead1510bd1e267e8f77c187b81aea9701285dcb668a6f9b835f1173b6e0237d98ed73940bbf5a4ea08902b36e7addb3648365bfeac45b9561057f7085253aec72ee3975b450f6aa6b1fe13340d5af35d42faa3f3881df5243d35e0aa019ed9b7537699ab33a5d57ac235497f32e66a8eae2e730514ccb8585a18926d61540f594e7327db7b3603cf318dbd839d59c349c138a4e3baa26d324776ecd245aa32199464257b9308b9aa0025d1c191c3cb24d1cf58954e335e2728a8d7ce364d6ff45bb4932bcb7da),
  (40,0xa8dce4f206a7c05ac4c9a6a5b25e55a58cc51644a475d668e4a360c0ac20a24d803f53a13c1181b8a02c71d35c9f1e9d8f019e129214e29d084cbff09bffc9e9dd9af906edc399f40020e798f0d6185097ef3fb55596ef5d8a1d95f14f31b694f4cb715f93fa16345c9300e62f0d92097f5aff91139755b3901f732ccf8f2cc86a9a8e3bdb25058d4c8542938c5ea0a39a8b727175868a87d2979c899ec04e2e88b737e05087d13698f186ecbac28b8609c0a0108528467b4e84484999c08369c73e15828cbcaaf981b1282add80d706fcf17ffe56622c7f273747337e5160975b7d7cf232997caa0f20ee7bd86c237f7b084ef6fb7a396e58f5796beb44b0789fe6c1b877d53a3cdc770bc125977643bf578d757d0f392774b78b221a73f3780e777330b0554c726f32305371aed5d3c870efe26a837032312d1f6f75c054c7),
  (41,0x80f08abc10c00b48fc5e5fcf82e0762fccdc753ee7d913a6342be5e7dffc65efa89770a4f6318dc9c07a48ba4f4d3cbd0783425e2b30b876aefc1c8a6f977164e7eadbb268868379d614e6f8c0e97d49bc7373f9724462399abebe2c9c9cb988f96e36331cb5e70f182e627b81961e54c5bdd522db68dd721def156dfe14d9f2b6a22bd5519b22f56d312d7a91987b86b1e7b1ee13534cf097f9a6d7cf9470d207173b70685241046eb3d1118f7799bcd03e56ccc8aec9a2f6598d2237cb276b2064e1910c640434c733bae54462f1d1c2e0b1256907ac18693fafd4ac200887eab605ca14d99afdd09d49057c62663bdabcf06279be5dd8d8ef5d2e9d4730b897275413aa8b80238e4035b65f185f02d65e6e1ff168cabb922eb3354a1dae59038b1be92c36b8999255f619bfb02ae888f996156b1353fb32b0f850d4c95637a02062a9fb548491),
  (41,0xc5294ca62261ed81eb2eb0a3bd2b8ff828a56f371bffd83381b5f5c0490026f5d325f63d78673f7618baf4a93a335cdbe8fee52e1f41618cb6e88c36dfab60dd20e2c5a6ca99382ace9b86739164ecf31bb4b1481791c4580ddc1f1dabbc5a366a15b92093094aca298be50d5bf194989aa96eb4ee2b52764e6ac4a81c7b1e84537fe3bc49297939f40b34997f46145a3b4ea6587d14fdab905a86315f881940f59d6d419f6b16f3434f2e96cc1e675443cac07388d7155c19b3e37e67e4d1bb41c42664c95dbecd305e26ba7a972d774ee4cb16d135e1254bdbdebdf2865fb502d9338390e57491f86e03ba451e6bd14320a39977728f5da08523473589a1a7235e8898b97191595a9828b9d0a03c445586ead76227194cdeff11ba8d430187f5c5f2f8c387efc5d4218adbb7dad0a9126934084672837b241c3a684e6e0aa37490bd0397f0d2c6),
  (42,0x96ea07dd27a57a61056ec94eab646e864fb64cde5d92f228649a647e1ab45f191005757e664027ad27198f1523f74323888193fde8d307faca52310254e2bc8b524c202ea299646cd90897a733a7e22243978deb87a8df13fb21b09b146ca85dd828a79613e87df056841840314860cdfaa282082590b84c3205eea21b9d809fbf49871ff1554e0237eec5781275f8534fbaba7d3ec012bb5f1a844f8f87b96d53f6f1eb14058d0079f4935fe75e49622b0a17857df38445de2e50f79376c0addad6dd7dc6489d4752edc31ea9d19ff2c37173a26823641cb78b27b15721b37673b1c5665a4d2670993fd650dbf68c463076f1c6804fd9b97f89129b6da49dbc9f9b3aa6237756c31d062c45ade90b7d396ac3f6624bda83b614a06695af70e071a2a100cea467f6c1e82c19d19a718d36697466c85197a535dfb6653c7cc5599924349bd8e63e64c8eb798cf3a4f03d),
  (42,0xe746290bc6f96f07372d3e434b2d128f8abf99cbb2e12db315fff7eb851d79ede310dc55bf72da2bff66db3e976fc8767247c30b5d8562d5771f5b96d8a6b3d577b501e8b5030974465d2a3044f4cb44f1514ec9cfd801c23ff39d841b94acd168431ad72ee54437ceca5e6b37b93241778de7dc7af9e7b983196e9ebb94c509f62b28f0eea1753ccc26d5af671b048987156bbfd99e4daeefa4c527784bd4eb91543ef032003e4ebacc758cbaee63a3883c0b852c5e0a82dc646549c4b5e184c3416d2b032c3ffb3789d7477ec91cee2576b117eb6df3abfaa85b07aaebf5240206b658299eabac6ebe60c56ad25ab91bcaa260c6e70ea4127ed266a7e521698ee9b1e592383a5abeabed2e9248af0c6ea37a45f9f1a89911979eda150198d82280f7311cb89f2d536ab1e787aaf780e9d11d28829a701b1134bb9afd861fe7267d8131faf98f0453423e5fb13249de),
  (43,0xb162142f657606660695fabc195c7aded6edc0ddcfaacb2ac931775717a8556baa99be376dc54a207dcf7da8231cf116b4e082ae22b6979bf705555265e743b6aa3b284971394536394f3a686165d24ae5038f4cafdb9f60181540b3ca02fbb9527507b64b9dce1ac912d4e9b2b02612bf34447695102646ce71e0e4c0aff5c5bc97127f477372c2180612d25442ea5bcf4a0933cbce39315cc0d80b2435c264b9244869ff81cc8150ad5c498f342b6c0991c7fd43466e35351d0111462e23dc4018b6ce4ed35d14fe37e207e264ba8abba44542664bb387bf41154a50daf907a75a17c75f6a49c286ba80461842a95461cd06927b7994209a59ff19340c588b335180ae375abb0ffa5b679bc5fbe3cadfe7bf103f976d47d498203efcf8e7e98f5d9ee7f448fb8bd668e31a2579fbd04e0b2f257d4b2b79e175b012de3bc8259275c76c48953790ebf4501c441d4c47426c8ba34b6f4738),
  (44,0x882b804fb3a87428942391865b2239df08575488c00e8490f97e95f83ae32740b482ccf2ad34c81ed33bba29810ef6cccd88032375fec57f56f2ee84d7e7d26e2c1f7da4d2967fa7ccdefcc0f67bf87fbd3eb7b247e0c8957a51e83c3147980bbea46378b0f69914977e295e54027715993f55e7649fc6cb90757fbd07f9874b6d8ba48f73ef4d2a0937329180c42c72643705fcb71a0a9bd51a70de6bff933701d7b8bad96f5dd621ec66e9f798e8c36de2638fd5d6d2693e24776c6c04865b86bb2b71e8ff6afaa79c25d6a43d3d57cd698e39af9a968d9d70c5446826abc263e6774b1e7e0266c3eb2ad74661453aefd16565e954fb264b8aa265a7640c940f5c56361a5185da62b7dd3175b620f369139b6167b30132c60c14ebc3c5601c07c69cd5f77dc33df45ed4cc0d52a5e32d1928b25d91eec39d05cf21dddacf5c5360e10675bb5b401f485b191579d855a7d837250459e2fe018d259497f8a168),
  (44,0xd13c0727876cfd567ddd6dce713325160cd0f6143fcbcbaff1b18afca52de77291c8f8256bef4c79fbec1ccdc649aa31387c4f5e1d81e5c3a461c31cec255260a171c1082c8d1b8bfbd6dc5332be74e973befbd2e9a02642bbea7b9111ebaa88c304a4b968c47a930b82b24575ebb6efa641e8cb5b6467e975b47f034685cb349d544185b216bc929dbb0e5b3c3802afb6b73dae2ae89c38355fad5ed6e07d4ac35ea340ebab0efdab6d7a9ea0c0a708a8c711d9e72a7a60bb14d9a686f81cf24a569d1d9087a44e9595706a335400dc91a21dcdf011aa1083bf7f629ff488d436d9ee2ad8978e9dd2aaa086f9cc47b100f99bb81d85c0f9aad8b36f9f99a4c4b719c989dc339ebc9798876e14296950c5f402959350ecc5894934e6009d9395056684692986f62a18919d8d0cd2e90a459a33d48facd23f34b8eb6f5d5f9a8dc2bdd29958cd02b146b68bdf38f00aa8aefe4955fb8a022b352da89160bf8dae),
  (45,0xa0df550b85d4fe591f86d927ae33a3bd133b50a527a7e9c99ab0625dcdc66bb40dd26a0747a22c932f1308d9fd9871284eda1cbb5bf03b6b6599e5d209c32acade71eaf9465049ae8c49b329c69c6649a5644af6f22dc2631d1390747dc96ef47be4aa8f4a23a1965faf8d1b23897c63e8c9ed6011dac5d6c4c338b22af771e6ef5139f981593788e3565de5743fc3be136761c3cb604da90c4ee9a6fc985414b08c9a422e572de2fe0de66cc8b6d05301dc888981b807b80dbc06cc0a2832dfff1eadbd1efe41e12d61b7e46e04e529beb7241d4a49f25c93a830ef782e7afe457aed3284c15bd0d2f3c2f5de523d881eb8f0f1ec5241977aa5c1d68c3b6e92c7e889d8454078a5aea8db49e9a4747dc0ded7539db00b7a685cbbe66aa5d8e45510515727166c8cb89538522d8d0b65bf8cefa131cde46d3affe96e64e0deb6a36d3d046ca91b3ae973cfbad861dcd179b6b777832054b55fa0f2f191a82121cb8a6d2a5136bc82),
  (45,0xf78cbd4aa91faf18992148fd0f11cd0251e530aab98e4f0f737d7a63f7ac754ca3b3b6f59f895c9d84955cac58ea8eaed0f95747db7e231779daba09b5afcbba2677172e451ed41174f164b855b593850e638d305bf80c2b547dde3fc65eb5e6e60e14996a36d1945d1d7bb39adee7095d85717420946b71a23c98db55c7ce95bc9a8063f10ce6d296c3d82b068966e28a69b3f15965755d9cc0b512cacccfdb6fde4665cebbd3fa3f28fe5e1ba4791c825068b6c78ae48590fe31a05339cb3137dfd0e82f871a7e2b0d9c23d45e6fa96077c855642afe906a4eefb7cb5bf834dbbd13dd36d69dde787222f56ea31bc5424b7297f7bd2d2b80db1bf11f5b68c60fa46ad65e1d3034568bf40f5826b329d31be0ed8fb0dc6f246c311d8d34695f29beff946ae6754c2642569de8c682b2b049498630955d5a943314a9c553f79e65450e67aa6ce9e00f0a9bc94cc13e3ef5da542f18c88dd2139809271a8c355d98c3743eaca3e427),
  (46,0xbe8a6bb5621af50b7eacd9ebbfd884eeb66eae98e2279ab9796bd0b77ae0ea75900a8b6fdf63f16b2d70dc3bbf00b48b09bf6292cd52fb01aebb2208a95dbd6c3b9ad6f084afbe5bbb1cbaba416092b60ad645ec8275ab0e9a98dec3ab127935807aa7b21125a57a8c88d6382929e9a2f6fdd6a6867fc8481695a0f313421a44b896eacba8cc3080ecf9a217e33101728403a4f52f29febd0debdf27b625b478a19dc7384b097e72dec68a8fa9baa0018113a6a78803e3d999940e6454b6622f218f66c97854a8485665a0246b8863957d9b42402e51f18f1b340937ce8345cb649fc97e7fbe918319af250e42230160d618f90177861a23a646ecbc278da3ca8d90aa32c0812f18a8bbe1aeb00962b36de55d1c89def299ab7623c729e1d9988063b1af0e61c710a5cb708633ddc393f615342780b938467c4a91c220e102bfffcc82a1da3535260704c04179580e2097ead9e00118f7f8a97f283d09a499f93647dbf637d746018da59f272953f058),
  (47,0x92b0006520412366d527be2642e223914d7c7dfac31905c8ec7d6fb1e3b1ba40380004e337753d6f6ec5f5a6ddb9ea8afa6a0e049d14164e339d76247604ce14f4418bac6d4ae8747023b0ccf0cbc473f7aca15db5f6024142488e156bb383acec2f791905948f8b058207a4a6cbcc34084c88287b9802b7b1c7382fe9dc8fce175f9cf2dc1cd1becd16408f5a7cc20523d0cef7d6a74b97f9ec5852977813d21233e249b796fe5d0905af13de20944f5df3d93221263b809fc27fb076347df42a5aead23b54f6fdd27c7488242b9eb3cfbe3f7730f301b0e3ae4927f874cc5c6129039aa6b860ae3073e06fff666d97f6de7d7e2796e5b9fd9037e7fb6e0a9fbcc836d048bb9cd8cd89213f17491ae3b2e8c178b56ae74417816a1e11575012d2cf23ce3e45a2c9316d1fb33ff202508d8674b6b96b446cd339692c07197a575359ea329d1035968c648c11b713b2c7be600611798ccde1a3bf331447473202761df805560e2c26e77b4e31182406967a6a2ff50c8096af),
  (47,0xe20304918311c0fa7bfe5da77be86257fc8eebcc91fbf3edbfba4c956f5b5009763e787641e109ed12ebc8a39daebad61d92fefae1a958c2cde1f34cf6bbb1892e8e8bb332cb4d067b45f1bf59e00c773793f366e0440a36e61c8415e494cad8f404d9f592f6829a0837207fac3e53263637703d49ac5704623b3838837dd07a40f0b278c95d4be0bd10d9d07ac02ca3ba3e7b7dc2cf91b0eef661a13d40e5e28d0b3ea87bb0d10112ac7739560eda766e229f7cfbb1dba63accdc3cb61092d1d80b69ada571ea1ece7cc66cfdd5934d57a484eb1363b211cdd6009beab39debb564fe8e19d6d42a51d1e7ac7d1e9b3d5b56a7db05f696a8b2fac4c655483c6eb0280a7e45852501f4d8633c06742968f3fbc35152433b2216e8a36b0a594d9b44a311b123ee84e7b664c9450121aa8440e9f105d8e46033bfcc627f34e73b9073881b4deffb4400a59ad37fc4451d3391af9cbe2a62fff4ceed6cbdc766ad2bd96b3a2c333252b6037d0307e52b95b98de2c9d72715d646),
  (48,0xae3a5955488fad0d733e7169abe296226976aab9bf49ca9fa992ea623761a86e13ed0d45a74b39432deea62a562338dba50b678b67faa3ee6a177e47a2d35a683236a1ba34bcecaaa0a2f62876d69f8d9b604e469e7a211bb0309d6883af66e19c58c04776bc9b4ad3acbc619a3eba471386993471529edc982bf5a9ddd39725442c62f9962059be1d9a951d32e1e0b9941bcc86990f931c24732f07921e36d0761f9122010657d99027801887528f2eb0aa26bd8e37909b9b398d421bc67e778c4e507dd6218b5c2b0e60868a6ba904b58b897cc78a79ab888f8361eb1c87a3da28285a86b9c8a9d9c585d14cf5913384ea637a171a8405097ccb9a83213d1ad0e1823efad04644815e3ff104b5807f0aa7487c7fa1577e0eb07ec523d61fb97dea6de9c3927d11324f62177c396e76cfa87b6320a6dc757a8e451aaf6579bada8bda8078e8dda6a82178184c5b8f617749243288ca767b625070bf75af04b0563274e40880015b741a6bc2f6fd73522c179e19728b46b6d27d71c5b9b16b72),
  (49,0x8663740a7d89c2bd86d9785aa1250e9b24887075deef348ff82cb4224250bc0f48bc2c96f60421d553e4d90052b16aa0807f4bbecfa6b33f37d2b4aea21f65426002a06f977d1c5f0cb7be440992b0a3d87073cf91fde8e53e587fecf2cc03350e0c789422069d4fbbe1d72e8944ddbd29098205eec4e01db3711755ac2438b3b3a47f2c527f09cf19a2feb53ee5fc929c3e93723784a309d3b8b90c4b51611c2b80c1792e6dfd6826df7856f29d10f8b80b734d808481f5b6ab716bfdf2d9daa6f231f76c3112f7f4d3b5bb0c82072c9aaf18bfc680cd407ddd58c49694cba964bc8344b61ebb97919f882146c2b0ce5d0c926ee5667c3b36c021b2e592b226b39946d094b14bcc8d920401a8863bf0c8781f631895af1458c1899e26f7a454c37b0cf748076114a9b0d837b03678c90014d7f196fb7f5eebe41ce695f335e7c910935d22eecabd683b0974dce4c57524b92c67563a855bf64532f31b2dabb5d7e51616ae695d1004ab439e145b59359814b60dd432c7359eabc03d61349fe72818af694c604365),
  (49,0xcf6e916341f3e703b524b7bc7328acab4ca5d9680cc9d99d6c9e080fab4f5e4417f5a8bd6f1c9f6c946ab78b9e24569395c4789fad631f61923fce1ebdb074ab87f84bf81064e06656fbf35e648f25fdef573fcc6bdef288a0a8f58776b7464c1c30ba1754a8edabdc6a9c9d4f576de55335cfe5f6caf17677d1fb51bf208fe0959f13e2595c7acaac996fef4d62ebd9dcc76bb042cc225de65788e02a75be2b78b179d4a87596bb27d5f8fab8af6cb3d2ad5310d981d066a4ed0a173a0b502cd35c4582a6f38ccca6d252e95468c1e5e92cee875fcc5472d7a91a560a27baef1ae96d0b145ddb5f9e812d420a7c6b3e6bf324647b9e2283d2c907ce887618bd38e7004bc2fcf2b35e69317f3bd99e7381a0bd44c6e7bf610d0e5f5215d217672d9bbbeb993d95c8fe20254c4a62f16da4d124f12245131732589db12f87891c70d9a7fd7c8657307a5ec63f41cfb0f47f1daf686f99058de0a3feed4bc675a02a8464e2fde193eda1f160ae6177bc18a1503aa3d97c4931aa82e36a20e414a81e830e9ae0cf22e8),
  (50,0xa02b9983d629a7c57d77856979e0234d47ba3e73c14b5f15629be04cec034766b487e3b781899c5c7d08935662ed093cd7c897b28bddcd5ca5aae85bf715495a67fccb153a528c8fc06e2793a18aac44a3a4a86c421d39c91a393e0feb52429cc12790148fac83289935a3ace2666711d8dbc4090251ca331a94677e9d8bd2b46431d8a2b81adbedabb89efc772999be240316438037881362c18ebd61c9e7186beee863d6fa4d9b3a155366a65a34846dd7aba3f9a0e219c0f739382a484de9898a0708ba1ff98d80e161664617e00086ad578457f2457e58f9cdf92058f27e407d6d531ac83c1f2502ffb75067bbc3e3aeb525eb979cfb1ba37a110496dca9de4f64e8812c5786b91dce8f45de6bf386c2c276cbd21ce7115d7f83c60ab497531b17976005d19adaeb8950739d1c7252105cb53814f1d01720dffe486e15c521e321324d708448a5eb601bf05b50425016effe4306b751b8feac9df3996d80bff51b9adb30c80f356d56c06c9be05595ad2ee8eed9b26a91ef955daf9a7659d92299069221fa95e161a1b058db2743),
  (50,0xf778ffaa74b93d72e4a06ae78f421102f91e57c9e5cedda4cef0d4b7f384323bccb60438719ed93cefc67ac7afde5ea98758ea5e2d622c793a31e2c457a1de733ac0f38b33968a2d75e67de414244a2a38f8a21c7f6e62ee0ff6ff10e58f7de465180307ddf5698614dd371d16f843fa3daf5ebd996ebb65e8537fb86ad800d256586ab5a287fb8ddf5d515f8ff757374e9164cfb1a4d2353c23559e34322755aae31cf5e78a5374f737db2640dad7cc918be4f04e32cbaed26472ec9ce539d5c2d321c14312d190c714ae4c999bf16eda166b18ac4647a9db46970c3f84712200c1bd97c5d86d701b669eab150bf1fe55480672f751d15fb0e0bc8b43928c6c6ed113c05d1b6b9ff92bfdfcf2e2f42c7d7551b77cb4173e8d2d8fa27c13c63b50288c864c7acf22b3d8ccb6b290f2bb555fac56d5925818fb027d409c846ebbd9a14a19cfadc70f6a01ed2b267172946baab6e87dd5248ea91547eb00f1a91e209998e169fe3c1380814a6d5bd9bf75a696d214274f73a49542f7f01128ddfd10a3edda25c9553ac2ae850c8b943313),
  (51,0xbf4430527b85b7befebd60224af2b7f79c84af5db32225ad1d6ba20c538b749371baf9828d2e2de719c204e215b2ec01bccc26b520c48ddf1f567cc60855bf9acab6fe1ca72358bbb75107abbb04339dd41c895e223b309fba6b784587c7f9ed6598fe91dd78ab87372031d2154bab0d6417cea4d6008ce09fd407d565c535da6ebd4d8c49574b93f59cbf2da92a864d81058d1c61655e9d6da27031af759b942ac49e8259ca80f80c73351d4f93e45d15fce9e1372911327b3a01fa9477bb26fc1967a24d7cd70d426f559599d4c229577f731935fc74ffce5f01b98d5545cb5c7d39e57c795b350ef973d5295edd6f366224eb542fd7cc1495679ed08c7d91ae550fd550d2162e27ff6ea63ed915f820dbc75e675f3528a8dc50a074bf4b199de8c97cdea2f6a2b9a84a04573e551b454189f6b0c10b995120e7491bcf12206591a44a26c396962d5380d86428f320f1910ab31476d9bde11c86a636683c1c61ec986c0082a7f077063c7038a60ea639b2038febc51d6fc0022691ef95a7f26246d92ec6fc92fc6885f01f5b95efc9657be4a573e5d4f4),
  (52,0x93e3833aadc6c92e263387162b91e30332e21f590e5601c167dd8fe976ec31d708eef449f453ca8df6c637fbe7c8cfff8bcebdc38c0ad93b2479f8b1764c4421e08a25986e5488489357150b137b8846ec9678efc875a076068863866ebed3967548585102ac753c849cf88fbb80983b6754147cfc82d1838456c4581ee208ff8c87810c49ac3c366802bfc32c6e5a7f4d356e24c117e6ff2ae33dd87d943155633327cb9eec210de97be1285980e457b09db7cd41237a3405a577a7c795fa43a05e1d788cb4b0a945177bb348f9f29676eb2149badb8761c786832cd1754f37734853474835bf13755673b8e37df834a72efcb9c2689a722811f60a1c77161b41d899d5709cafb920e746fd90268dd7db6f16a9dc0ef636e55a3bfb1ee06d95edbf8468f6cd785980f1246c1a6901e263c6b5e95b549a5a6aa409792430569eac20d984ef6932bd4167ce2687bf8dbe609867c672b48c84d6712289fbe4b9665f1870cf88865ad40042a21264fc9d3f690fa644d2e0673b73639ef03be75c762f1e1d0023ab624600ac33a42619b4ac283c8960f1be0ee5f4460495885a0ad2),
  (52,0xe4ca313d4b0fde33c0d67548bee1b09fcce3626e027e3b060b54dea1d458e1890dd1e6d1f04a10db9da95ee9a4eda1f847929992d8a3f9e27a17cd72b0506c64c3d5b4a166088fed440ca7fb045bd2cf7be57d957d160b12a3ef83cff465e3dd5a5ce8a95c1dc8e3cd233c5d15572cbbe557a055acca5bdcc735e27c8fbce061ecbbc79e250371c69c642dd9149374c4e9f3817ed2fc39362b7b0250c23f271ad6be9c0ed3c919f33abf9d9f113a184be504a9ad533fbd053b2a43b5bbbbc6ccf9c91eba75db94a3159b93183972a6f5b7ef60eeba3ccb6af6fc7a17e0b571ac4548846b436129ba9753b2fc9f0976b06b1c54dc888740b0901b23f6126af5d03638097bae2c02d97a3a7acfd15ddda222abd038d7e94d4aaa5682903211a97ca04440a09a855dd9529d3da7311c8e49e8ea60e59c26668da4ed91a4134c2a3cec0cbbce80a2b1e3c2d5ea3a196f722616daa07df78706c059f66e199e916e9e51b1fa321f09d3e6561ba1c29c2cf87ee50389b1d680d0ddb49a0fb0d1928f19903cf86fcd0c97f9c1053582b96f18211f661d95eb0f8ee4b3b94e66653561ee),
  (53,0xb10a9446dbd1557eb1d548887ceba8fec73031e95ae7a3e5664c2ac45bb886f025d58cda1f2989daa7bee1ec3e141518f894eb5283a7a1d53a07a60d33ef356a7f8b2956fd5fd7e1114877fc695e301a31dfd585d784d100f7c154ca86839f45178f6113f9f3e7fdd2559eb956175c2d64ed2793a3a18327249c4157413b37039d03004f59a7307a28eee64cb30c93f91c82616bff77104632ea371123cb33964a3ffff67becaa2498bc11a865102babacf0d3267d1f4a35d2a923e32e5f0543c89fcaadcd8496410acfe2b5e251e8f176fc579f8e4e1991b2bfd46ab2d4547660231812ea8cb1f516d7d3ff6c1cd8a79329b02deb44c41149a61d822262dc1ec971b0f55da26a454b86bec1e2caf70c2ea194f07e54e13acf1e11b5510807b94482797831e1057bbacb411cea6d436332055c9db0ca99500ec0aa3dfccd7f966bdebbe35bf5c2c31801991f76f20cef1becfa01715c27d7c7c272730ed2e43da78890babaa5e9e1cfa13debaf34699e65f6a778cf99b4df08b3bfeabd09c7751dcb210dfc30e0ecba39eeacff5758f1f5f69afaba61447f0c015dcfdd5d6d71608e65b1013ac91d),
  (54,0x890c260c8b90ba20750b92f1276873000e41c95b2191174cf26d09855a54fbd6071211c795baf76c3838b0bc0cb59620a9714b937f1481c20ef2f863da037f995250a1f7fff489b2d2a01fc80cc5525e2a7e42a3135699bdf59a57af8810a7c8c08fb33421deecbe687b8ed67adb654439460de815252a064ce7930a323eefbb9e175c10913e10778bae1b7085addaed68adfa1e075ec71f292f5f9d47bcbcd34d9b7452dab6e3a1d9ce209b207fec272bed4bae075e5c7db888f6ce7a71304c994392d9c1ac46f397c4e6fa72f2ed7b3f9bb928a5049d7b6e236996b435cdb58e07a0b09d76ca4e936991009af9e74ea2cebc6b2b9bacea7931a9c38933c9d6a69b76edd4d8d55a3fcfc8af5f6e684850e7c9937d9e4a87ed137bb66de302ca6c4dd98abe54f4fdfd6578fb493db3419320cfabdd8676418a117929dd18da902d7dc4df62bd10ac1ca7b988443ba2e9c886166395992de7982f237c92c70160140aa93de3817db2b5e4cdf9f5ec6745fa71c0978857579b1f5e5d7d667a6ad889736a36ee5a51d5c38d12cc894cd6e60bb7e6dbb95af8a4e5b6da116968c54d43c1859bcd244f40d9d648217521c625),
  (54,0xd440180e2e53374b37557eeb52ed15e19b5c41f8f3fc3828e00682ce8625c45465c7347792ef2da5bcbb8193669981b2952fb88404ecc8f3d17cac7f1b1e55330e4b057c6392c8324c567137db22ad8014c38808affab38b08cbf351d6961c0e044dc0369cafe3f72d8559c8be41c0538523c2f3d7aeca0c8eebbac5ad50a7456e99427126adf6b91ff491a7d4a6df745d47bb31db69c6e253f5c02d577d4c261deeb421a8a116d6b6cb9e1296ca0d0b1af8578e8aa72c1e69d6d0ab1eaf45e6930ff46eb850fdb49f4ceace4ae3ac32dceaedcbd617df33aa8bbf2432e772a58968157352da83afc696bbeca9c568b087479ca5f2498abb520e9343b4fda04f7a3b18a66f98f9a8a5076354264ea178a34640d556817c609b322849f4778ce10829278c7078471a3a9d1df006136baa702fffb445f329afbee4e07e6d267b6df8d0d24b98e1596a164cc25f5b3eb40403196ce1774a4b096571cb6559224e94c20ee3d29dba4efae1001c31b92bd268a42eb0a46f55aa67275690bf458bdd44ce3f0bc091259058ec85368c75faa373db161a9e318cd837f46a87262f8acd146dd028aeedb56ca929e27f2b4f3a5989),
  (55,0xa46a26b01bca2546963fec0f215e88b83c8f8182fd08978650696999ff9c17f9f374b3dc4fbbf4be05277348a3a0843a4e5cd61ae357819ba81784e2343b3530c260d077ca662a17c2e20dfcc3f4143f383cf977453bb13d9592cd7ecaa1e076a55959c9e3d23f4a3051844cb462935da6d50bbc9724b8dedd103f224573e6ee8f4aac82fa1547d5e848f6347292a7d091cd20865df56b635c1db0e47587463ccdede8a4c58b84708406077b1521e391501482267c72ead632ec4577738bfd2db87c064079bc9d90da6f53d33720a17a0bd739aeabc27f3fb63175b9841667feab58d1065fcc8d8ce592092bddfc68f6a40b3cc731267278085c7bec34e74ff4b02a4cd0061fb1b0bb57ba67bef4c4f0b221877d0dd3858ad38cf8673a6658b809ed6b912c4c672bd41d318db09c479ade04fd61d62f1b3202470b1e9e01acbb08e7ecbb9aa3296a955d766547c1b13ad8eb2d6970550bfdd3262ae062202b9fee3a5999c34733367fe54f54ce4d4d4c24f4f75c68b30245d9cd386e454712ffa17017a38f0b2602dea82958f7f099ba476e342875736e87aec440a116d11613fdb4012d8a636e65d9d95ae5888a4e5a5db56d398d8c7823),
  (55,0xfecd0fb33455d3fa1fda8eaa75d3ed5756f2547eb7ccf61dee357e6f7eab1fe3305dbec733679875f13d22de9035a1d4797024ecb1c42af13804e2746c7ddf254c78cd57bfb7c0a34fd1f1b762843cd873821eab3bd902f0c63d2338b6fe8583f9e0a6c8d43b9df2f71c74266827e45c9a28219853c59b7412c2532385064ef42cc0eefdc113f140489de31618cedd33db95a986ab5addf6caf771fdb69a6cd688d001b037d830e31fdb5753ad6e9b642bbb87550133265b61969e5edf1832f9ad259f67f66d047a1d53052c98ba33df6f1d17fcdce709af7c88d945ccab7b5afaff71968c1a877888fb278c418edf3a964414039f5e64cc7245933cd7b9f8b912cd93cb3db11bccfb2bec53e18c16c4eec32cc1c37f2444403f80e2493bf99a72fc846795115d85ee9ad762d022ebc87e3ae4427b1767d6059705262e7def1c120f2fdc5982442c7391b770848a0b2d696c60712b14910ad3c87332fb73a59db16acf1326fb27c6670a506c76289889149b6a2c03d0c8082949576def9e4083cbadaa94ea783e4358f6c0f7f0c392ad38f927a768955119559dffa36a8fa221f29ca274fa641f1dcc7a69ab88ecd92984d2c59362df60e1),
  (56,0xc57fbd969dec4cc42679f526437cc2cf92d4977523c17b0411bdb8d0c028c98e972500bed8df36e74dc2bd8b40fc7e16b4bc3fead6bbc6c2baf6d8c6e006c4b9b006d4424860b86b710ce24552b72913849829e6b5e8ea5733f978b4aaf1a86a9d4ab36f25a0971abab235827034f6b5b0fe044e358a30afc8a778bb7685ae9568338a897dad6442c88fb374ac353389fdc294ab0836cece0599a9dd48f4a8026ba8b46660ab6ccca78d8b7d96cef8a668b4bbc2d8daa545de9226e8eda425057f946342a30626065e6dfda1e93cb049f8a8a0ce460e2d62a79fb53eb5e817b09e9e23425ce4b49d88f05605df759c75a298f028d59b6436b718013a9a54a963ee9edc9946f75a4a473f983b1d57da91c0973118229691189628e48485354495227f4da297f4941de5524694d3931b136ed1b1b3921a0683ea332f911abb7716c61f901d2f34ccf7498f215eacdfa1298e2746d7652c2d8d2ee4adab311c8c383531e987a68b43356963e7ca8a4fe261b0053e895e3929a2ad6b886e36d706b28f877fd885a8baca86931b5531356185a7fc6a1740f084be78ef46e23683d68e1370a7f282f03909fc0fad820b770bc762cd812845576f04c88046a12e56c84f),
  (57,0x9920f1119e33dd4c0a88d5046b0925c2c1e23cf585d2c059ef424703394fc664ae8ed82c9fbe46798cceaa4bd3cf84891f1923e7c8bedb9c8190f4972fbd708bc7fb849ddc0759a3becddc887cb3b1c023d8fc1c8a18d08bc37ede9ab46090660c16f34e2c7435a4c039cf14537673a75cde8938134126bcbc4424094a127f7021d66d933a184ff0cd9f7142746ef8581df6ea455dfc24c2f91be647960ec1df5cf90ac105944d774ef50881e56908d6f9d740811dfd79f429a0082734a577392fe8111ad8d6c327e61fd51f02ff5bec27bca234e1a9f2a5d3c9697fbcf79ee587de87897af6ee6874053e3d0ff2a0a3bd0c1e52952d789b552f0ec74634941b177a39324c5f70cbb692e81acda985d80a5517b3fca0ea6872d633e594746746f4bea32c39cdddb413d90a1cb465142e5cb0ce4119e797b2adc714169bf9204a8383db0b869353e5bedacfb201f7c6dde6bda3c40ed96e315fc552b37c36b85a37aba3c85b2c569edf1d342d7e69f358814606b3691813257c1b53d8ef3a2abb11a703ca27088214d2101a528f859d68506b89a881cc33cd05b9e817f919b93aacd89be2acc620e32f01289657e5e78fe4eaa32667754da62c299072d61e379560c6db61e3fa2465),
  (57,0xed854a4beeab14f5f2c339500c0bfa9226d8f3bbd8bd15d0843d13d3de7173bb7058a9ef2c15e9a8465d1b8fc40ed96aa3a7c4c414bd360b14e0d5cc5a8b90ed6fa6226f7b5a1df7715bca4502d1db8828cfa3e870ddabfc628ffe3e8eca074c23a1732b5f12afab9edc7bac9611876e5effd4d3fb7edb452369afbfc89ab0a7b47b641e7817879a0fc537cb25066cf1146edcf7aab66d371ce25cbf4f30fbeda61e5bef95b313f550d45ac9768afd18ad6be40afd1236d6f3f1adf4cbaaab3798ab823b9ffa7a6c402b1fc5c68cbe155d7af95592cf055c177ded082f800962b9997390beb4adc1e2b7c9deb37b7e7df0f32f06e24123ce8d375a4bfaf174c8ab98b777a8721f4dc2365fc67e455adc116597ef28796b8837b617fba8b4860f7953708459a51833aa67cbac841eb4fc00f3561b1d5e850dc78afa37d035b732cd73816a1904238eb4fbdfef7ffd45581fb2fbb8a9c4aae2ce1df575c4d4dbe91c2b807e2a23b88c3bad0154ecff4de3e329da643176271374e52901ac05deab2e8ffd45141cd27145c0ce65aeb71ea1c373d0641af2d05439d6745f7f67e3d8d6db9ef0d3cf07eee2b88a59d63049f3426bb4e27d7bced5665a6cf8f2ce7a69d7345d51fce4ff1b),
  (58,0xb842fe95e29fa52dc01096c5c8cacb5bfbc2af04fc76d205a08851f442b3454266c556312c82d1c92260771b0d3728d048722abe7703680d1486ae6a2e4a582aea2b4e2dc942858e9ac0957b6fb5f38aab70314a51dd4ba9b0d151d7cc956a21e8c55ebe711a7607e0363b1c3298ed7a276c1a55a518411aa89e9228fdc88bf770939a2d7fe4929f827a86eb47ae17f0f4a09f99a2e844b367e1948074e657d9e6ef7a055fde4e75661c6f1c32279c45fd17fecdcd26cd158fe06ea6f9a248f41eb1f226645a9350871f68980a93b172a7fe65c01626dbc83a495f7f058fcce29a53c55ed9c4355493ec8b852b77b1e4ba62271326be591e84bda1a846d643a348807b48b98feb18572d239ca3bbc6db7bfe1bb8df4d856443653233f1302220c6848c0573830fc86462c412f2265a97c8a1cd1e10db08d224ac0b691132b0883adbc6661eaa61d3166f6bf757f865f79dd160f25e15d0e517c39fdf848a951f402dc460e8a2a5845827682bc16da4f99db6075cdc878fe15a80f3e8a79eba5420048a2b0cf2e327f31f4738e485a1f94d251a42c3047d762473be0b621f26a0d33f18dbd7bc0632abdbdfedeb9f05a4ccc2197a109b68b4b858de4ebba3b20878d7866b845c62b4c5de4fd7f3306c5d),
  (59,0x8efb902302683891c01f62575ea866342076f48b3dc2c6087a8f0f713838b1b7e367c568a9144f6c184eba05624d666a551274d4422930fc25c9b987565883c10f08f0cd25be2a80472215f68e2202627cc249db365616a1a83ab63c8bd0386b058951972c60d7a077e0aa415f923c07df74cab6ae1c8019e9daa7e131cfe72e35df3a61fdf96a0d76a7b1e3bebe8e19e2e2a477ca139812ee79a8f78db136e3b316debb7db7564d8ef3d0b48d2abc593d7940a656fac2acaf0d864b59ab1c51de64cc7479357dbb63d30806ea0eb75f788a8deaf91eea51b0c28797645d16e4adfce451939c7da982ca45dd72c53d51de78ea4e3f8514fb95e8edc4d1d3097a569238370f9b516416e6fa9259c65b6ffeddcb0b21df5ba59b88cf2d3730d9136b124567b4a3186ca2a72443e83c4d7c8ab8d0ea25e1ac9d4918c16013b535cd2c67bbf3769b12bb79be65d0d1f0084070d3569a1008554481d34b3c4c08d6d063c066d4213b1c9da76cc3fff0632ffd2195b467121130cbb25db6ea038b9c8640af98b3813916c6b7758c1357cc58ab6bd9378365cb1006aa61ad650061552a6393d2972c155592e8d3242980056756f6a5da2fac9808dd796535eb22d422213cb8bc189ec13172cd1759e51abf7c8e52e61fd310cc852a),
  (59,0xddf5785030fb833b8e084094c9bfab6bb6dc5025f109ecb6e967e2bec77d7f0908c554e53dacebd7539f1ebfb53f77e41ae41e369c433d83e26820d2157f7fd227e29a14a44fbd8584473cdd30cf7c7da166e5fc173a1b144cc6322066ba2afd95f98ab516e605b26637745d193c8641bb38bdf8381fc6d85ce4c60a8a98af775ea5797adf1085f4370dad2de164cf7dcd6612ac1741c9320d89bb8041e35bc254062fb4068b89efb2cdec0c8ff25fee97bc35550f068a92975d6bead9b961a2e68eb3584b386edc2f1cc96fc0907b71b019a33410a16bb401febfed6e2d26ccf7ab8bacc59af4b2c318bc6bb2242495ce6014161d7b58af6b4062bed6d475e40ccad740d7ed3bac2abad4fc74111d7637583fef33b6e4c8aabc8f4d74d790354e34a35a417d60a89cf9977ce34614eead23dcad5276993f7dab4f79a852962c76363016da40ad21995bb34d45d68edfc9a4afe8736d5c94ad07750590c5510c1b3a9f986da5e7256213d0161f7416ef5a75ab7d17fef7b24e2b7a937cfad739b44ef451eff3893469949c79a5d6e649a0bd2aa64014c0d0af8df58914970f8003783a7d52c0d7bdd53acd3e53ff31f54a6327c9fd543f38b4da692f74ec73fb186f23eb786634088c643d7b68923124547fbeffbed865f4),
  (60,0xac523aefdb14fb5ab23e4aaf3b0975a9f7a17efd33706a8cd6dc5f360fcea7a545e0e98ba3ba67f2636010e674a55b0b330675882a438f14b5c4348fa318d4f77711fdba1fab2b90c31f41a0de8714ebafbb89fc44e97da45e8a9eac05d37a558899d95a960a6f78489c8135dd10fbaa99b6ea7ed83fe20c9a5dfc3c1c8d4ef994f2f784b1246a98423e587a224b897372597b2006f3962de1f7546a56f9526703f9a7d9bf9420cd3c24f0161931cf5bfe3c766f921ae6a24a13a22911a9cc167b2549901c15005500af68f1f4c470771dfa8e243f840a7b8948d2aebaa32bd88f8c334db136b3d078b3d629836163858a49276322a54848956991a90536f98865b4cc67c8aec8776778b211af198688de6f7a90856859ce696b81b85c84b28d223da3fa183c9cf3a7bf344d82e2aa0c5835d0181fd1ac84574ee681191ea517c529d8036b2dd938f0a97f55d4b1d67ec867e76816759c6d857d98b6485907fbc7cbc70a1f13fc0e7be1adc7e7981337b086b12af223147a30a5df6eb0206795a5b8d9a2897b7885898479aa08577b22d2e9696a4d76e043fa7f82009760fcb5c3e4d7827540c0cb6cd66cb747321c4fa8a9ef73a6ebc96382cf972dc1c5e6b6dea67212b10dbc58327714aa764f4de1537083fcf6c7f6d656fbeaf596959cdc),
  (61,0x85d0f1fa9134716c2730526990811fa0ff2fde2612c3f3062a1d4dc23e9cc822ef506ace79b340a537e54bcbed12019df0ae848e982ff0c2ed139db4697ea63ec16fe54b3bee3f7bf8b2b5959f3ac9bb3ea7cdaaf81fc4b6943889e7b361f1fdec6607bd2eed4a63604ea1e61c485f6d082e8f163861aba8162877ddeadcd6b4ef4bb85c379d9c1e775d8ea53088232a22ead6237c4b9ff07749cfb61ce6130039e82795953c015dcc142a72cfa3b38e476567edf031da7172ae9d4cfc7d8b855c9238cc3f5a5bf974f446693aeede42e1a6d0f272f6e5e66eb2ddbc01b6ce59dcb210c655b371538b0d9c6aed83a9021f53be376b5f8af1096d05035518d9a6ba80e15a79fda461e166acd25c35816789b126875858056e46ceb3df1a49017eb9399c2096e9df89ac0cca6ad88a1da19a659fc57c82efdfa3276b7da1fd5c91d90f14cff661d1bac718dbf1da4863862ddbdbc85ae343b118203528335809860fcf99e4d0082c1b1ac31c4fbe89602ee4ed1ea05ef2fc30f29617d8fdd7b7a00f2b482a90bc701141fdbf9c45d92b57a1f430402e774262d74b3a85712dd21200ddcd6b7530577314c18a5b08ad72cab410d2d34795adb67f8ad6729425080625e8b2598a3fa91888558904e6f0d005aaabfa754d5ae487055d6a5efef048d52ad82a7fb773acac),
  (61,0xcfe0d3c318c349de739dc99fcd16187342482832f1dd7f97420b3c1372fd6ca3b63ca320644c646c1b64a15bbe8f1ddde9277d4dd2f8c32540192569c7c4bd41a99960c9f61b1de847213eddb08325fa4fab9247816f9c3c2aad790bf655b817d47b11df0a9dfa119af18ef31dad7ab5d2d2376f7cb61eaa41f1ba32a6e2b081fb55c75d578fc19dcaade9bb78fe6217d16cc8d789cda7273b52420a739c8bde59f3045282d31a02caa87f82209a23962e0c5006c0bc0db038ccb2940ad8fd781ad5673ea0276b74022af09616fb593da5e373aba29ab6fb5c7f2213b1552156bf0f59f92aa45ed9a7425eba34fdd99cf6b1a8e5a6c7ed5adaf5fe5d2d18a16a52ddc4e9200f73b15a9c1746becd697018e9fa2408b5b6466e61d091d422eb0474328022e7f2a260b3b3ddf7a1bf4963a39dd8ae0f230bd3c4e61c4cd2dc261b66ec13143f31b86d353de5b37abea67998f79e139f77424c40ef0c64ef63925dd870e9934f15f2cd86206025321f95641936f7b21b2ca2ee8cf9f5259fe4d655c2e22351bf24ad4ca144708369155bc47d051ab2482b4ae90860739e3d64bf533d18acf1cbb0e74c232d578d6398f39d4fda3c635b0fada0e30562dd37cf0d59ad7715001b8f0ab0f50898cea9c3f2709d444db962e9939b5a1eae8d5169382850d7af2ba417ed9a),
  (62,0xa18065b64beab3fa81926b720c79b309f4ac33f33ef7a7678cb6dbf3365f1f9d1ce0053467e0e6702336715966dd49af6a0d6f43e2c9a67995979ca1000298d7eae212be5b365f2d6c598ce560396c0a3b5beb2364e56df05feea2c26694b0b13abc0249524eadbec70e5e56992a7f9b68e499fe64699307f96a77a690a663c9a3b019ee3ea0f658d844b438eabd66c7e81521236c4ace776b0a958cb838f09900979e2f03f21f57239778acb72fc977f596e275e6546b9ba22988e56c8eae6db9521fd3a6ffad1547987060df7e63104721863592f6b888f7852d3fda8978c6a6110d1f1180a0f02835aeb304d8ede3209d09d273a03db3818ef940e0979e9202ad792bbae9e757fc953a2527d9e85fba35a1cceb42537e09e43c42799d2df4b1e82f110d4dd7c5095427ea34569edd8cccd4f423e67a9d51356a862d61e717b2909584df378f002df955502b9e06e4538a4e05e177489558b554fabdd9dc31b7b6b36b275a6f4010b1609e1d361262034caa5c740b0a7f8feebc75ccfcd19f13305a57274c4c5427cbd19c6aee482589763070e40f06a5e54da9c07710293ccf19e6f58d5c040622035ba55070f6db05b96dd305b31b548041b4487cc0bd801776c528be23d90a201ae5125cd7f9d1556ad75593613f1741a86eb7d554c2288696150505e247f45a2a0e97d06fd4ac),
  (62,0xfaff44f41f047acbe51800bef6fa0abf78fc409b5fa07a3d7722ca053270c5f42c503c1c3668a3c9fc3801a8e2bd4f0d4bf38e71bf04fbcb57ad1ae5a20ded88e74867bc538faf9d4f4daa521feea489f3f93f2270ba2b311ef33da1b7e713be8346843e7395f621680f1b66ee3ea1d0b3322a42f8965deb174d03cae0cb935bb623e30b7d01acf351a6eaaddb7fa7fe639d5a770c8f16cb9cc6aedaaf2c0e2f9ef63b64bb13863fba0a8d7b10225835fd78758d77cc9f86abd5d4bd576864cd637b4d1d98c02ec45bed1d406fb1d65dfbb418cd507333355ecef4ec85c731309f3624a13f9f31a36cc1fe430e8348a132ae46f02696ce06c954ca9f4fa9408b1fcbb1d72220348c6937cf3b2696e4f14d9df3e85b26cdc3dbd8c92338fc270a0e6e9a3351a33c12dbc34f7c5c2baff68d9265560472be8905c1a0254136f4e89a03aeb020abbed9471de571662ea8d2e1dabfdb44b95b47ba50d7f042e056142f03a539db6d1ff834a5dde26d642ccbb57cc1f3b4519c248dab56b6cc52da00e183493b1d9fe65c15306cec285bffcf618822af6b077ce1ec0a46b8db045b8251592ad04990ad3efd812af522e765637602aaa6951a960f996ea5eac75414ea2cca850de24b7892ed69ca4599d68631dca6035702d3ad3f42937e718fe758aa1a3bde2fb8e84fdae8a789d098551c36),
  (63,0xc3159949cc31eadf837cef365a63c5cf01a6c8555e61db05f8ba2486cc6431fbdc72aeb8f5a906978f2c213ed1dea0eecb78b69d84934ddcf25628a6187e83b89db969db5dc7a76eb20c4d36dd476ed85a3a3f1c407abda6b275b94429430b39842b38fbd632564b8cd47e9c38c7ac48adab3a10fcf557f5977dd2695d58aeb5cbc1a8ae151f5b051270ce9a5462b1458e84d2ad93255912ba07a5a4f14a9f56066287655c95194f6c93a2244129e86925a72f1d18533d6c2e23ded66ca556131cbb2c4f154866a28c0459aa668c4a3d2f72a5138d0f9e4d3dd709f6ba0d6fcd9d8220abb3f784ad258d6434e7a8cff88fcb04c94ec6246b8ec943849c773ce1000a02d136c8313c06175d9a694b62cd4c31598cca1bce5bdb1ff249835f8965e8322bd2e54a39594d095fa5882089118e8f734a8c4332531152db94125b5482e672c1261bfb80101f184e482da9ea60ac4fbc8854f2e12c0f1c0900b96433c346b551e1c9e25cc9b9786384b16d2c273d32468c7b8b8bae390e8c20e02d8121ea811654fbe3673065ee28d735873212d8cc4a165c0db8ef26c8851755b994aa2f90ec38ff9c0b2aae219cf01e498ad29442c3adf4d282b864849c976c3a95a5e10766e046c56662ea0b2f8cd8c2013e1c0f2f6e9884c2d9081018d2b8c18a001003d7ceeffc24d1dfcf5fbc772149d63f2ee5edafa17486),
  (64,0x97a86ded77ef4404969d8ef7c85a4acc95948618780b978a948d50122deabade9387e9ae5136650592844fbaed3ec80591827f0cb68fe75b9082747d7639fc2d8f842cec047826bc8e87a53dbf1bbeba8d8cda5c80134b1c8c93c9388fc8d0cd8b9c6ec71f8c69328aa6c802bf3ca84489b2d1ea5dbbf83788c0898422039f2087cfebda04c8d2b486e0f5fca2e8d97385f3a4ffe623be6a8507f5fe470a45ce841de6166e01f3e98335726c8e64686b824e982a5bb69bba8169547e156421318085a4999cb985037fa385b603d6eba67ec2f510d0525bd77de3efeb8268744b7d06738d53b8b2177c2a7d4249908eb47b500a5973cd05967a7718285c36be6e799fa409abdbd44378c9ab5b70808f9377f52b805de884e8772221e0308cd8cf76508be7a3ad00c7758067079245534c74b1b0b4f2ef6a0673e46669a2b12121731885a458eb9786724e0be7d0dc8c547184f6bac493053e70bd43a8b1da97af6ff6f041ceff93186f31fa1a3b18b5016e6e5ec9f66ad1406dac1bee07487a966ceb2f2682737c956c2b961995ffbd446b6d4e6faf30ccf86ab055d61f92703d69f4a9ff0ffb3d5a693a489f3cc6575868812f708bc199a967c95c3085c1feeb6712cca0543bab15665d7e85cfd82f5665a96faa077cb31464f69dda4d32277b644506e82ef78e726394a8a8b8511bbd62e580f46f8477fd62378da8b16da919),
  (64,0xebd7f87d0bca4d1cea38c671f91e1e51e89c700f22b47ed9e702f04a0527622ae56c4221cdc51f50e3d8609ceb42ddcbe24746ccebd503f6e0b8efc9bcf79fd4df2d56b3f74fde8cdda476b59400e5acdc1e4b01d6612defda9aced3b84fe014d919fd6de069ff3ed79bd21c12906110d62048331dde17d4d4a75b0f50cce1e1d331061470bc02a3d1bd44afda70ffb9d04c125642b6477ccedd6a84640b02a4cd7148bd863555f9cc07a88fb0d54532caa0858ea77ec2cbc93bdb56af8ca706c7d9a58c7f6b72eec679dfdc7a432cb4c51c85f949db8a7bc3c1939c843c9677c2690489feba9a10c112d48b044ecb25bfbeff724dc056d0be6d8116a6d1323cbd1e555a231d97febbd1782231847151ba86e55ebcef80b5b93e9904ece38599b7f88f11b02e5c16b6b4c389ac2fa267b5733277ea5724c8b433d7ee707c7a39b2f6b005956cac31b1bbb6dd33654267b082e89c987b1b7eaf4c4171daa52c5dae17bd8ffc98a3b5ace55931ed9f3f59abb51099db8e1c04aa86e00f5f1890d8a95ac3e1cf6a730ea830b865db599111a708b9f7d555526ea5e2c4f9540020c1a4bed5d377171ed7a39ce8f520fbb662a27cfad2efae560ea15f07e8e24d9e59a0430cb80e7e94b69f2905c8d16e06e69e10efa88c3e0a229cfac6ebcea138fc9be6882c19a89e329ad4300a049d4d6499c3bb2b8f84025198b5263c1c8b8e53),
  (65,0xb76a7e263ac71f62db13ba51329a0aea6d39a926d379ec3716750144833f8f415b26ba156420ac0425898b3295f0a8d28ebfe5550a34b28e4b5d86d4a62829ab5bad8fa1b91226faafd62efbd8de69a6766acb9a1ff019d18fd5401e0d8c7bbc3eca8d58bc6ea59229753d61b732057cd6369a13b89a9c12ab354abf5bd7d822e634a43c729fae556b8f518d9c58f0c14ee2e87eff260dd0f510341bd759e5e78ffbe9fc36fda08bca7574f550c20cf92aa3d6764ac2518ea2061338fa6acecba59b1f9b69a3564587070d4d2bfb80c8af463b66520b4457bf7ad7d307484632a9fe8ad972e331506f2dd5ecb11fe3a6eb4c85c6546e6c3c17198aff282a175063dfbd6393104b0a468938094906ab0269d5020ba4430a5b0387714dd201984377bf345e78f0f1cf3bdaea504c7099b6d70d229dca346432ee1c6a57911841370ddfc2edb98b29e032ceea2af4451a6bdd944a744f62505fc818a860825109fa6d14d80a278875fd1a04cb3d997c338bb6b845e6e74a1613008ab111d38d0933553d43dee5b283b0336a87e9dd7241642bd5fb76e205207885234786b805d01face797a81c70c801a4cef6f0745cb3f9c616f263175c75f963191b9a6a6388faf4a8d75ffb10dc7c9d6a945f7f7e063de10307294b6455deba090a98f8b7e28f41f847e04c5255d7938dda67aa2c38c3c31b9e081c9acef9de3e07c73f0734c6ed7a0b43d39e1411),
  (66,0x8eab74467979170a236c04d19d876bdfc8cb66d9bc7244bc1a2efa00df8338e1948ac848112734f29c2274f089125af6dac88e0eb72d2abcce561fbf040c8db86fb087003fe1c6bb519261849948025c5567e85262dd3f4b8f1ece10ee5c64a8801afd83529e10d7d4e11ce09acff8332515996818579b3721a464f6028522e4472e11ea7fbeaa260ff402f79fb766cd0bc09dcdb7dfe19228472d3a89f48084d257ab09aa7c43b0b2be57cce85eda313a546817bf87a8f5b2aa81b621f5e6ddc335ac743a7078e1032cf78b576e1e0303ea5567d69a2773893a7fd599a071d99a32473023b09a7595f7d498a625ca5d31b4b87f00aacb773f91b31a46d9ba11ccb338fbc20d4e0f7261e989b18f96a41c661aa57075e146a70d04eec22bba9231c0265067397746656f4437afb2a9d6899ba00dd0da98643af6dbd906f33145aa25b3f103449d096c176c3c460adbfaba349adf6770e2aa4d5d46ac045a5d712e0ac9a810ed8210b999bd69497ca66cca0a2fda2401cb88750f92567d7d8b29926c1c099c83bbcb2b46e784666b47b1a9f516ffd96db82d9d6bb77346503b7cba9f49b4d191472b015f71dce663a117671831704818bc66e5819a48a6362435527bb680d519865907e912bb796860ea5fef20512bc2d80feb3b214dd52f45f9626db13160e3d17bb72ea04f78dc5e5e46994384c6417b57682368937e0227a5cfba6bc5000b5c51715f8a3549115438),
  (66,0xddfdc79cb588858f371d9eb6ff1dca105daf1e07724ca595c365bfceb26bfca3b2d7f0afc054251c4c359d0400320133fb7d4fa0fc29b0b0c9074e0aa998d4459524d20ddb50aa1d452a3426e77c7e0293a41cf2bedbf6b01ba58336fb18dedaacff00cc5422e1847b6497f2baffd3047369cb4c986570d1d1b8d93f208c970e1d877823c6c267149bb85d60315905aba9eb6ae8cc40830464c3a988c30ababe643407cefcc157906aaae10791b000b3a21334d22a5beb065c3fa33d9aa6f58147e40c59f4afbc128f0828f1c4756eb1c637249fcd6b7b97deb65836245906e0dc0a6d1d4ae94cb6f25a7c10504c70ad6bfbc396e36e3bbb46fbc5e77987e5caccc6fa038421b311b1f5f18fd10c5714ac2f146b3f0d19638af84db0181d56f51eb93e26f2cf60b66ead1c5a14a1b1bd116afad211832e916f5aabc5093399eaeb76a63dbd1af7a8b881a864a0b24a1a2c35a9cef84af48d0bfdba6152d116fbb1d05a93c2031a31689d48a3cdd8b6978c81ad28ab4c54499c1e5e3a18e870d30dd06fae81c759a1da9a61ea9f571be5d8e6cd3b278f9503fe61ef37b9d277b74f4be42af2704a3ab08384e0e79aff8a4fbb9a8149667b9ac0a637e059098df2d6c75dd13b765f4738e9dba1ca5696c64a2021db65f6256f2775f41b10c7694b4c620238cc551a4ebafef4002914e192aa8779fa6e6f9ae46a0689d50b344be90a7749aeff956ee63ea24ebf333bcb1c),
  (67,0xacbce2355b4f6b6cb5718901b53db6f86ea9771e00d93a0d925498ae6b6adfde59ea807046393d6958e34dbd74f882229024696e1edfd5d963d5ad24a21e921ca609ada3720fdf340206d3944a3b82d5e7f1952e84ce93c2596fcaca500bb3754086716439efd1e87b618eab5f3bc990a458818477273398369edda825fcddcf25b2408d678a9aa75082445615d69332d41c039e86613e621f49e1cf39c1c4cbbd70fca9283fd46966fcc16a04e3e67d2acd1b1338f9e82ea517c8c4929a853dd49acc4bab9cf445be9255bd7e14239a7ef22a777fa99d1e0d0a414e072592d0361cc7aa85df1cba62e3a8e5856bc47bd8a2971ababf57ca906265631908de235f79f4345b64f8a0d4e22bab8a76cf76417ebb3a713056336558cfd61e22410a14e821806943cfbf9dd463136c186b064caf10712dcf0b85e088a7c0c622a135c7afac99dc472c1f676ab40c1b3ff88304592ce19c50bc3043abecf30f80d18204dff4c945a9c9c1402a17de6f3a168bf7f71f43ce26af5480fd228fd83075610e9f6c8a027dc90dad4be6a48ecfff9e82557bf882a55bba916b8f63bef725d7389985e913b9a0c636f563bcb6b204b829cfc6d789755f6ae9113656ef858325768f8761ddbbe9108f9c18e273b0efdb7702712927754dc48678c9046a8e8fdf9f79ce45a7a9cec6891a2f91134ab972d8f1092fe77bd721b294f58738e09ae2a40c2479b12b745c22916d2047e304837e1f2e13315e5ee9),
  (68,0x866f81021fc21512885825a105341031928496d5d3a1d9d7ad983acf1689eb05f6b682c4a9f08b270ed6d81ddfc9150daf54d780f8e67724e994c4d801564d1293c5fde07f3374d58b608377c7e5313be93db8d1397d743ecb0aa2552427c96f33f65b78928f7bbb2e64889c1790d7ae0ed87be65810247a082dfbe27e4daad7930ed17c231da08c785b2837a7877a85d7786dcbc233ef80f776b4080a072a110f875e2a78a60a8bbe0e7512b8ac572448daf744438e2d88fe6bc7737725a5b519fa4fd72ab7c70d6eab8b1171e13ac43cb4b00d971185e256af82084f7050e41c7489539446f8aca3853e316ad46ec60e0971ae848576e02ad2651b9111a46d40a52a14df7d8e36c7ff3b253a8560ba6bc09662f944f1f126b028ae2051d42f6f6a45cedb5b1e00634698a5ffe4bc0edbdb68d03bfe3f68ad48e6817609258bd0b5d0675fcb7671270d48866a97a6a0d79ef18c65f46b305911d40e665409b911d56c7028648e0957682a50ca263dcb25282443eebb632c9455e621ac05e627dad38932d4053061cffad5093c624b961237b09e56c850bc60782bb9d951b86915fce0acb525e1d3b95f2516278601161835e7d4bbbfa5c93a035dd6a979df75f59a15d312d56562e81beb5c8cd549cdbe5c5a65be99f4fff59df3ab5b478968cdf7c383c5aa691970ddaf16985a06b5e16373d99545967f45285886bc1b58ca4af77725833d1582db7e14260906d457923924a5540effd56f7ccd979182278f),
  (68,0xd149b611fdb446630cfd86069432f1c959ce699710f53daf7b7ccfd5588b7dd195f2cb939756d78f255d1ca2c580ad70e18759c8c7933ac9ffa8b07c7654485d9ddd88ecc6056791a9bd0c02cc4a7f80cd29b5a988c34cf1acef60ff83fc1f4502e939a76a0dc09e0f5719bfa6dc6bf4a2af21cfd7b92bbdf89ed3e08bc0217bca966d76c3fa9a81bb5c7edf1c757b663ba11e2d3fd531753eb8c98ea7869b409b6b7837e512f2ab07ceb63fadcf922724323b4fe192ab1df56d2fb3bebc6f4433b5387b28193b0fda276b97b1469b0ba6bced04db00dcea0c848b818eaed72a99e2be1e94bada2ab26225db241fac704c7c8f1a0a634ab400ad9c8962b83caa11e2822e8903defa8e5cfbfa47d9e44ca7bbcee3298bd8da5a693dc45517546cf1a56df4438c48eb5ffa44a1341330c42416a32835aa1c7feb41aa20857ef66860916da0ea7687f617c414a9fce8df175b4c3e7e9eb49ab0c8e72ad279d9c994f73fabaf329c86865d1ca8da41c9b725e6ffeebf5d989a601e24deb5ab381994fc21d8044c5add984147021b770988d9734a9814dbdcdef79629e64f15b264f6a9520fa24cc09689919419e1c289a35379c931499ed3333c1b1f92111f7055d1443fb910f6f1c397c25aba900f85c740b449fb08f11604e511a67aa68e14fb9205eff83f98d1a547a539026ade8c2167f2635a0a2278b2a32ed12fa109fe8a34b2614d0fa4f5a8940e34bccfcec320884ec2af12355389d875e4d9274f3942de),
  (69,0xa2ef7b38174db871150e7eb9d12e2ba715a82c8bdbd8ee95bee33f2d00ac81850c2b59e7cc6725e1c22fa7ceb27f2684a4d26622713c91dab8757bd8536766b0a9c1d699e39a292e1478d89aa504c8c85635b90534cca602b210e3c9ca3e0f2dfcc673c281f5c7795f3d85c0c9be4f0aca7592328ee018ad5a4f91104e44229eb7325be68592b3a04b4c91dbf17b8739d6507c86d3c684123857e9e3f6b1c0a920eba17b1db9b1d8be85077298de0ab6f83c94b4bcc6731db9ebe89cf4122fb617934ef5596f315ed0f696d858173d8a013dda46c23b38cc486d2a90c74be813a206eec7a14ecc43870e56f88d7f38f1090863ce5d6d17529e0742a7fa70356eaaa8f6119299eb59bae46c306f5ef843114365a68292e5d6e915967a6c0d636f02881d2ed1a031e3422fcec9a44effc88100f038f62617f02857d202d7f8b73f112c9c721dd1088df50ee3c9cdaef056af8cd43dc4f1eb1d3b7b8b117466b13992d3d58826996d3af19c9e761e571dc7e36f4af202d8cebda01542d782bdb50167549f7cbbabe1bb8c9f563a35da14890498b0dfb0eeb67ea30b1e399d2874e4396b00086cc5f3a0af6559c7e0920d1cd243143054bb358ee4fb2baee655c90e571b386bf9c212ec3fb8756e4728961ff47dc08e53314c1593188debb5a0eea7924dc36e9922d12a1b8b0f036eaf9dff27aa78131b45075b6ac06f93cad8a73af2e1c3614556b94718607f260fbc356b4b9d0c98329afda86831048c67f1338d2bd9c942d7870c97),
  (69,0xfdbd1befd5a5e0877fdfe8109cb9776b2fbe90000bfd4d66ee57f10c2196cb64165a0f6cf2e779a7ea4c077a8da9e72cd3d470dbcda9edd1f64d31e47e379402db067a7952f011bc6d28e1a2f7d7734e59b851be1645fb3131cfb77325e2efd64556ad89244e8e7e983725b8099e8f2b73f38b991846e8e4af99365321125a515b9c96dcc2b2c409bf32e32306180fcc164e4f0c8f7ed01d719751f800e79b74e4ab61abbcf019dd2f83106d9dcef367c9e6198262edb48b232bc96b6f0767969dfa781e39fa1b0c9cac5ad1c7c6a1d6e6cb3824c4b0f686ab5aa25b06db96e634fc9efcc244e50033a4f87b1912d47bddbd108947e2b0c9798867cbbe1b809fdf169f38a3c0b3a11eb41219979d7be1d155ebdccb536ad3f5e72ba4ae4f6344d05b3b176db221f831be38ced3f78e4b9df0755fa0738c5c62ed628dae4dbf62347e063b1708093f0c38c9416582a0887836b9abfaf7cf9e4bc05fc8fe1347a62115f86107b71f0075f86f6eb4476473afad5978d7aa9abf182fc29bb1f2967b6ccbab01dcea64ab3ba6a3c79ae232c42648ebdf2916e8db8f2a2139b46bb60347a3f90b21f65da60f7480546efa9cace0b3529f1f3545b5648bbfcd67b004652b10b228025534d5d657e9489c4d0b2035f2ba70a0e2ce05b60575acfc75ea7ad5c760ac35bfd334c858e05d582dc705750da4d46a75f2c6d348aa145b5157e59a70ea92946a7822c4836be9a593d32d39f0f8a1546ee294d317e6bf4fb0ccf48223de6214bef7fe),
  (70,0xc59a9e483b5ac0b2bb10f61e60aaa4d9d7ac2e2da1558b714772b062a45f41478e35eac034a9919a37e6f20efb84787d829f6a382bd8feaf7b9554c3456f1042fd262d32accbbaf47cf74b85b19cb6e6a8e7a3ef69d8bd7b8623eb85be4d2e132dc721d7656cbd054bb5d90fd7631bfc4b9ad25f50a7a29266b20b358d06203d6238db2c870024c08a0df106b0e160d6986bc6d43abea3b539e5c7667daae72a222a5eb58ec0ab4f9ee058ff8ca91bac0c759fbe8a83b446ab7232ec35425d1cfa9aebd15bb3eeec30ea20c0beb9fc3a6b78a7595ab9255c048baa98c7029c775c2daf3a50c3121f710b031b68fa2a2371fe1d1883a2c7235408538e4646869e77962bcc45775a08a14b8706536912a7dba1128699cb03029e54e91da2b827252a74f4feef4ded106219c2784b491df26fac26c4ed27388ec53b819a01cc10caf7293d5a63c71ec7619cc934097e3a4269d4f704e365b5d7875eb0c18f1f95ccf24a381d468b6e5311759441788c98a93bd9c2cfa10bda6be4ae2ad9c8a040203791b587ddf9a8a108d242d0b982e253343478fb49bc6087cdb707e3adb33a51846b6f518dbabeaaee0080d2563301b7c793268115a8bc7d7a9abb706764a2b43e310556cb377889dbce3780b680291a23a154021f75043c287f68a2041259d584e1c19aa77a057bc7d48617f385248c58524214ac879eb7d4b9d3e843ff2dc6a611bda6e0d598df710bece9ff826e70ed5070553cb20620614202d1c364780a356d2a1668b414dff00a68e6b1aadd3b),
  (71,0x99e952e14d64ccd25f31b2a94ae6d2aef39a5f2cddc32357b9d56cb5f7bf838f9384acb95b492d68bad0f2645295809b7eb392a138e4e952af9d95aa2440495030a178a734bd44919d4531c9953c0afd2137e6b69741f5f0e63e71a252182b62cdb474f50dbda4ac229998da29ba5f20e8464111950a6884e739df6a22ebf15f66505a4c5cc55c77a1b707444af889c3cd8b5de581ef2d11a0baa1de7d47c8f21f7a6e55a971b470e437742af7d5b4a0352860017b8a870c2ac030a269f67e16110fb6210a0a995ef1a754d4c19f52749096697df98256bc5ea366b984f902e0dbd74ff4c3f67e022edae85f566ce39bfd449fcd5195c71027ec702dead8116f9eafbce0144028286fa7df4222a08d2dc11cc0be15cee0fa8ec15b187b5037a98b709bdd14f4ecab0b5f5bcf8b3de677d29f8798e0ddd3c63893301b3e8fd0477f1ac1b6a11c225e8ee3b7e4ebcf774c2a9d92d23b8b8904e7033abd236c9056f304df74aab6555b8125788ee7b929aa923af1cf2dcc3f7f3c902e54646b9224a5f2cb0edb215717ab12271893cb4c4e16464fec5e855f539bfac5974caa72f7c73792ad23f7687f4a636e60fbd1affb355d28db3bf11e562c558051b371386ad420624adb60dfd091aca1ccce06b5cfa17ccb7a356e6d53e97a3966464f94da78bb3a96047dde58b493ed88317a2928a4686e13f6a28491c84acf6b2aa71edff765359bf9738803ed0dccc3324343091d3eab58e6593b594202fbaae5ec9c08481af633ed16190b830caa4b09f5bf31be889c4588c1b61a),
  (71,0x4cf75e9e348bdb479b)]

def mask : ℕ := [
  0x800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac,
  0x20020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000,
  0x800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a000280080088000000208202080002008000002082200000288002082208000000,
  0x20000000a20800208000000020800200200a08000808220a00000228000008820800800800000a00208028020000220a08820020008a00208a00000000220800220000200800a08020008000a00000a00008020820208a08000028000208008020200820000000000008000808020008028000000200008200000a00008020028a00000800800008820208000800008200008020800008a00800228000020220200000000000000000228808000020000220828008000000208808228020808800000220a20000828808000a00000008028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a0080002002000080882000020020082002000880020002000002002080820800800000080800800020000,
  0x200820800000820008800800228200208820020008000808808008000000200a20000000000000a00800020020808200008000800a00800808208800800800000228800000000800000220808000000000000208200000200220800020000220020208028000028800800820800000800000a08000220000208808000200020200000020008820208200828028200000808008020200200020808020800000808808000000808800800000200208008020000200a08800000000200808800008020020008028808000a00008220020200000000008028228020200808020000a20000820008208820200800000008a00008800000200020800820000200a20008008000208200800820020000800808000800028020208028808200020a00028008020000a08020000028220008000000000200000000028228000800000000200020800008000228220008800820200200000a08008000220208200800220000000820000000800200020808000000800228800008820800000000008020200808020208000800028008000a00000000800000020000828000000820208020008008000a00828820028020200208820220800008000820000800200200008020a20000a00020228000000220000200800008200028020200800800008000820000200800000220200800028200820000820000008800a08820028008020800200800200200200028828008200200800020220020808208000200820200000808008800808808020028800000220008228020800020000000000208020000200a00000820808200020208008020020020200008800000200800208000028020008020820000020000228808200820208008000200800800a00008020800800a08000020a20000008008208000a00000000000020800000000000020008228000220000008228820028000800000020028020008800820200200008020008008820800008028008020800000820000200000008008220200200208808020a00200828000008800000000020000a00200800008200020008208000028a00000800800000200008a00808020200008020808208000a00008000208800a08000000020820000828028008800a00200008020200008000020028200800200808200a20008020828200000800228000000800800a00820028800000000000000220000828008000020000000820000220808008000220000808208000028000a00208000228020a00800020200800000800000008220208a20028028220208000800220200008020808020220000000800220800800200008228800a00208020028000000000800000800808808028000200a00000008208000808028000220020208020008208800a00200028200020a00000800020000008828000000a20208808,
  0x8000a20208000020020020008228008020800a00020000208000000000800020800a00a00800000a20200800828008220800028000000000000a20020028000008808000220000808000028208800000208828200800200200000228020008008000200220000028008000200800800808000200000220808000820000008028020000800820000020000208200000000220208008808200020808000020020020008200008028020800a00000000a20000228028000200000a20008020800200808020020800008020820208220800000008000200800a00800028200008028008000020208220808020000800200020008000200000020028820208808000208000000a08020000020000220000000020000020008000200200200820200000a00a08800000000a00208800008800008008828000800208820008000200a00020808020000008008808020020800208828000000800800020000000a00200800028200000828020000020200800008008a00800020820200000008828000200200a00000820000000200808008220800000000000208000208020020208a20000000008008820800200000008020800220808000200800020008028000200220020200800008208020000000000820800200800200200020000a20200a00800220200008800800200000000208028000200000a08828000000008200020200000000020800008800808820008008020200020808008000808800008020020200228000200200200008028008800000208820200a20000000808000800208228008008220808000000220000000200000020a00800208000000000000020028228820200000020008a00200808008000000a08808020028000800820020028220000208800220a00808020000200000a00000800200000000000020228a20000820000000220800008000020200a00020800228020800a20000000a00000200008008200000208020008000808a08000000000000008028200000808008020000020008000820020020000808000200020008020000008800a00200008200800200800820200820208000028000000008820028020200000220800208000808200808020a20208200800020a00000008000020020a00200000200000200808800208a20808220000028820800820008020020808000808200a00000200008008a00200220828020020000808000000200208028020000800008a20008000a00200a20820008000808220808000800a08000000220200000208028000020200800000008200200808820008220a08220008000000208800028208000800800800200800000028008028200000208020200000000800020020820008028820200a00208a00020020a008002200000002200002088080008208000200002002,
  0xa00000020008800a00808020000a00008028008200800208808008008020200220008008220000000008220800008208020020a00a00228000200020008000820228000008820800008020800028020008200808800000220000800a08000020000008028808020a00200a20800200820800200020200820200800000200000800800000028800200a00000028020000808800020000808020028208200000020028000000208200800008000200028820000a20200008000020820208a20808208000008000000200220800208020208a00000828028020800200800000008200200008020008000200200028000000800800020200000808a28000200000800000008020800200a20820000000808000800008020208000008200220a00000020020200008820008020200000a00800000220200008000220000000800808208000800000820220000000820800008000a08200020000a20008800828000220008a20000020000208200028220a00000208820008000808808000208020200008000000020000020020008800800820020000200808000008020020000028020208000000808008008820000a08820000220200008008200000808220008000000800a00008200200000220008220820a00228000020000a00000800008800000800000200220000808820000220000820000008800200800028028000000828000000220200028020028000200220020228020200008800000020008800020208820800200008000a00208800028000020000220800000800200200800208200a00208000208000000808800020000008808820200a00200208020020000000220000200000000008808020a00000000020200200a00000808220020008000020020a20008020800008200008000020028020800000820020000800228000020200200020808200000a00820008028020008200800028000200000028200000808820008008020800020808200220008008008000220808000828200200200a08828208000008000020028a00200000800008800008200028020020008a20000020020800228000020000000008028008800800000020220000a00208000020800200028000208020200820020000000200220800200200008000800000800800008800008000000828820000000a08800800200820000000028000200008208000008820008800020220200800008800200a00000008820008000000200008208000a08808020208020200028800200a00000828000000020008a00828000000800208000200800808008820028800000200828008000800200020028800000820800200820000000008028020a08000008000220008808000220020a00028000028800000828000008020000a00020200000008008828200020a0020,
  0x28000020000800000028020008820800200200800220000008800200020800028020000800000200800008828800008200208808028020000808020000228000808200000020000800200828000200800a08000220000000208000200a00008000800000020200020008008a00000020820220200800a00800200000000020008020800000028008200000008800020200000000020808000a00008808000000020808200000028000800228000000800200008020008800000220008208020000200000020000200020820000000008220028000800208820020200200008200808020820a00008808028000200208828028020000800020208200000820800208800008800028020020a00200820208020800228008000220000000820000000800a00008000000200008800200820000820808000000a00000000028a00a00000008028200008200000220200800000808000200800020020200800808000020008800000820008208020008208020000800200820000008220008220808000000008200020000800000008800008800808a00000200000000020008208200a00008000000a20a00800008000200800220808000020808008828008200200020800020000000808020000820000820000000200000208000020820008000820208020808208800220800008000028208800000808800208800a08000020000020208000028000820008828000000020808000020200000808008000000000200028020020200000808000000020808008800008200000000020200820008a20028028000200800000000200800020008200a20000220808000800200800028028020808208820020000000000008008200200220000000020208000800200020008020000200820800200000220000800a08000000820200000000028200200820800008a00a08200000000220200220008000200800208000020200000000808000800000020000020020800808000208800208000808200000a08808000028220800000020008220000800000220020000028800208a00000a00808208020200a08020200000000000020200800008820028028020008000808020200008820800200820208028000020a00a00208008008800008200020228220200000000000000800000000028000808200020208000800820808000220000008000200a00000820800020820000008000000220000028028008020808028008028800000200020220000000008000000820a00208808220000a00028800020000a00800000208220208008800200000800220000008800008200028000200000820808020000208028820200000800208808220020200800800220220000000020208000800a00000028000008020800008020000000800200020208020800028,
  0x8200200820028200000808200000228020208008020208000208200000000820800820000200220000000808020a00800008800020800800200008000820000000000020200000000020208200000008008000a00008a00008220020000220008220020808008820220800a00800000000820000200000008800000820808008200200828020028800008220000000020000808800200000008220020028200000008020000000008800800200220000020800008020a00028000028a00800000000228200000800000020a00a00220000208800800800008208800808000820200020200800828008200208200020028000200200020000200000828808200000808000800200000000220000020800a00200800000800008828000200820200828008028000008820828228020000020800000a20200220000020000800008820208800200800000020200200800008000800800a08028020020a00200028200200800a00800220a00008000000200800200020000020020200000800008820000800828008000208028000020020200000820028200000a08008020800000020028200000800000820220020200008000020220208000828000a20008200028000a20800800008008200800800008020a20800000008000200a00008008000020000a00800228200200000008008a00000a00000020020800200020200000008000000200000000200008000000000a28020208820000808800000a00208808000000220000220000000000008a00808200200008228000000800a08000808020000000020820000000a00808020200000008000800008020208a08028000800000000028200000800208800020820200028008008800200800008200000800200020008000008808020008200a08220000028820000000008020000800008000020000800000028000200000800808228000000008020008200000028008008000800820020000800000020808008220008828800000200808000800200800200800820020820008a08020200800200800008000000800008008008200200a00808008020808008008220220000020800228200a00808000020000208800000008000200028020008000800a28000028200200220028020200008000008200220208020020000800000220008028800808800000020820008028020000200200208000000800a00820020200220008000000200800200200020208000a00020020220800200808000008820200008000200800008220028008820000000020200000800000008000200000008008220200000200000028800208008800008220200000000200a00008208000028200000800020008000808a08800020000200200020000000a00a20828008020000208800220020200800828000820808a,
  0x800028000800200020808000020000800000220200200200800008a00200208800028020200808000000000208828800208020200000000000820000800020020200000028008220800800000808200a00000000008200800008a00020200820000008008000220008208000028a00808a20020020000008020000220820a00200000000800200028008020800208a00020028020000020020008a20a00208000028200808800000008020000200800200000a00028000028000200000800008000208000820020020200000808200800800828020028000800220800228200000008800000020800008008000200000a00808208000008800000008a00200020820008a00208228020000020200200000000000000a28800020020000028820220200200800028020020800000000200200000008000208800800a20008008020200220008020200008820008000200a00000020208200000828808200000808000800000800008808000000000200a00000000200200800020228020000220008000800208208828000000000200020208020800000000220800008000800200820a00020028000020a00200808008000000a00800000200000000800008200000208820000820000800020220000008028008208820000a00020000200000800008020200800200808000820200008000220000000820000008800200800000200220008020020008800808828008028200000800820000220800008800220820a08000820220000a00a08000008000800a00000000820200808808000820000008008028a00208a00000200200800008800200220000000020200200200000820020820008008000000a00208000008208000008028000008020a00800020000220800220000200020000200008208000a00008000008820000800020000a20000808800208200808000020000a00008000808028000008020000000800208000028220800800020800000000008a00800020800008808028000000000808000000a20a08800800000220800020000000800200020000200200000220820208000008008020028800208800008200200200a08000000820800220028208200808000008000000000208000008a00a00200800208020208000800020020200020008008820a00020020028200200020000020000008800000000220200228000000000000800020220800008208800220220008008820000020000808028008000a00a20808008000000020000000800a00200800208200800008820028000200008000220200000828000000a20008220000000820800220808000020000008008020a2020020082802080080000002820002080000880000822000080000020020080880000000802000820080802800000880000000080080020800000,
  0x8000200028808200000808a08820020820008800008000820200a08000008000200820028020020008800808200000000000000020200a00a20000208000808a08000008a00000020828200200800200008020800800220008208200808000000020020008020000220200000208800220800200000000200020008820820008800a00208020000220208220000020000800200008000820008020820200800000a28828220000800000820020200000000020008a20808000000028000a00000000008000008020008200000a08000000008800800200008000000000a00820000200200000028000220008008000000020200000000020020000020008020000000200008008a00800220028000800800208000008220200020000200000808220000008000808800028000220808808000020a00a08020000028800000a20828000820a00008020200000008020820008800008000008000020008220008200220000228000000a00800000828000000a00020028008800008008000020220000028000200200200808008028800000000000020220808200000200000008008800200800200808000220020000000000028000000800808200200000828000020200800200820200200008020008020200a00228020000800800228800020820208800000020220008808020000820800228000000820200000000028020800808000000000000028000020800200000000208820a00a00000200200000008000200020808008000028200008800828008220000208000020000808220000008000200028808028000800000020020a00000028000200820000000008008820208020028200000000800800200200208028820000200200200820020000800a00820008000000820000000000a00a00000008000a00020800000200800208008200220800020008220000a00000000020000000808000200a00208800020008820208208020008200a00200000028000000a20808000000008000808020a00800808028000800008208820000000200000828208000000208000008800200000008200200808008000220020008020000200000800220020000020000a00020020000008020028000220200208008000a20000200000000020000208008020820808200828020800000200028000000800800000228020008028828008800000200000000020000200020220020808800800000800208200020000800000800000200800a08000000008020000028008208200008a00000028a00000800000000020800020008220200800008828020000a00000808208800a08200000000200000020800200200a00800000008200000800820000220808a00800220800808020028020000000000000208000800a08020228800000028800200820a00,
  0xa00000020020800000820208000000800000000800208000020000200000200820000020a00000800208200008008808000000008808028028a00200020000028020800000000020000800000800200000a00000000228000008a08020228000008008028000000008820020020800000200828228000000000800000a00008000008000200800020000008020a00a08000008020008000020200000000800020008a20200820008200000800008800200000000208800008a00000a00808020820200a08000000820000008820000800000000020028200000220000008020000220808020220808008008000200000200000200020a08000000220200208800000200a00800800028008020200200000000020000800008200800000220020028000800a00800020820800008020220020000000008200a00a08020000008020808220820000000000008000220220008200020020200200808800008000008808820000a00200820020200800200000008008020800000808208220000828008200800a00200000200800800008820228800808000000008200208820000000200a00020000008800200020000028220008808000220220800000800008800200020800000000a00000020200820008020028008a00a00020000000820008000828208200000a00008000000a08008820028000800020020200000200800820000000200028000000220a00800008000820200020000028020008808800020220008028020228000800008000008000a00000800000a00000800008000a00008000000000020200000820000200008a20000020800008228828000800000000808008000008208000000020208800800008a00008228028020000000800808020000800828000200820208200008208000000000020208000000a08020008200000820000008a20200008020020200a00800820200020008200808200a00a00200828008800000020020028020800000000008800200800828000000800820028008a20208220800200020800200000020000808220828000800200a20000200800000808800000820000008020200000208200000028220808800020020000000020800000220008028820000200800220000200000808008000200000000808020000000808228000000200200020008200000008a20000200800800220820228000000008000020820808000000220820200000008200800008828028028200000a00028000000000020008020020200208000008000800208820008000008000820200a00008020800000000200008000020820000a00008008200800a00008000800000000800228800800800020220000000a00000008a20000828008200000000020000020200808000808008020008a088002008002000008200,
  0x8000000028020208020800208000208820200008028008820800a20020000800000a20800028200008000000020a00208000800000000000028008200020008208800200800200020808000800808000000020020000000000028200800020800000200808020800220000000820820000000008200020228020208808000008000200200000008220200820828000220808800000000020208028008028000800800000208000008200000008020000008000000020808800008008000800820800200020800008008020000a00008800000a00200820028000800208208820200a20000808008000800000220008000200a08200800200000800828008000000000200008200a00200000800008800a00200820000000008828000008000008820020028000008820800028000000820800200200208228028028800800000008200800200000800000a20000028020008000200000000000800008800820020020808000008200000808220820220000200008000000800800208000000a00200828800000020200020008008000a00000000000020800200000000820800000020000800000828808028000208000000008200008000800200000a00028000000220800800020020000800220000020a00000000000000200000a20800208800000008800208000008808808200800008a00020000200800220000028020000000808000020200200028200000000828020220020008a08020000200200800020008a00000a08028000800808820028008020008200008020220000008008220800000a20000008020200008000028220008800020200200008020020008000808800020200200000228800200a00208200800020000200808008000820008800820200800000020828208000000000020028820008020028020200000a28800020200008008000008200200800820000020008208800208000000000000208000208008028008000200000820200000008820000220000200000020220000800000008028020008a08020200800200800800000020808028008000a20008020000200020800808800000020000020800220800200028000020000208000000020020208000008000800a00008020000000208000820000220800800008220820200020800008200000020028228000200800820000800008008800000220808808000028800000200800020000000808000020220800208800028000000200000020020000a08020200800000008020200000200a28008020800208800000200200008220008200200008020808028000a00a20800228000200200000028200000820000000020a00228000020000208000028008200000200000200a00008020008008000800820808200800200808800028020200000800008a2000,
  0x808028020a00000220028200020800020800000000000020808208000800000008008000000208000000800200808008000220200800000020220008a20000008220008000000200000208220800000a00800020020020800208200800200200208808000000000008200008020020008a00028020000808a00000000800000200800000a00000008000008020000a00000200220200000800200020000200000000a00808a00020028000000000808000000000020800220000200228828228800808208000220a00008008028008a20800200008008000800800828220200000200008000800800000808008000800a00020000000000008800000820008000020000a00208228008000800000000820000200000800000020000008200000000a00200a08800000820a00800020228220008020808000200008020008020200808200800028200000008008000020000220008220000000820000200000a08200800228200000808028208000800028020000020000000808200220008008008200220000000008200200200228800008000008808800020000000020000008220008200020000000a08020000028020800008800000000208000828020800800000000220800a00000000020020200008808208a20200800028000800200000028208000000208000220000a00008000000200000008820020800208200820228820008020800000a00800a00008000220800800000000000000800008000a00800008020220200800220020000000008000020000000200800000000800208808008000820000000800000200008200008200820808020008028a00a00800800220000000008020000220000000000200a00000800028020020208800800008220000a00800000200a00028020200800000208808008820000008020200820000800800200000200008028000000a00800828200200808200000200800200200000200200800008828028800208200800208a20208000000008200008828000020200800800800028000000200000020820800000000008000800220020220020008a00000000a20000800020200200000a00008008800000000020228000808000800200820808028808000200000808800028000200800020000220008028808000200800008020008800008200020208020008a00800000000800220020008200000a20008208000800000820000200208800020000800000000000028000000020800220200000000000000020000208808000800200000008220000808000800020220008008000000020008800028020020a00220000200200000020008000a20200200020008800000208828200000008000020008a00000828808008200008820020020a20200200828000000800000000000a20800000020,
  0x28200200820808000000200200020200a00000800020200000008028000000000a00a00008000220000020800020a20200208000220800000000028228000008000800008a00000800008208800800008008028a00000020800028000800200008000200200028028228200800220000008800a00208020020000208000800200800000000000028000008000000008200800200800000200000228020028000800a08008208000808000820208000200020828000200008000008028020a08020820220000808008808000000200000000020200a00208008000800000000020008a00000800028208220000200000008a20200a00808020020808008800220820800000008008800200a00020220000a00208020008200008800800008020208208008000000808000000200000000008800200220808008000020000800800008200820000000800200800200820020008820000000020000820800a00800028200000208000200a00808020000020a00000008020020000a00808800220020008028008008020008000028028020800a20000208020800008000020820a00020000200800200000000008000200a00000020000008800000000200800a28000008000008220800000000808820008000000a00000828028800200200808208000000000000208000000008800208a20800020020000800800800028008000000208808000020200008820220200000020028000800208008000020800200000000200000808220000020800a00800800220200008000000000020000220008228000000828000020000a08000800008000000020020000220808220000000000a00a20008000020000208008020a20000008028200000a00200808200820800008820020a00000828008000800000a00000000020808000028020020808a00000000000008208800200000200028020200000a00800800000200200808028000800208028000008800000020808020200000008000200a20008200000220200200820000228800808000020008000200020808000820a00000000008200800800800028200008200008000000000020008000000200a28000008000808008020008820008008000008200800808020020000000020008220020008800000000200a00200808000200800020828020000000000820008000200000828000800000028000000a00808a20028220020808008800200a20a08208020208000000020008000820000208000200a20200008020208000008020008000000a00800000020200000800000000a00008208828020a00000800008020020008008020000800008028000208820000800008008220000000028200220000020800000200000020020020800000800800208000200a00020220220208000000200000a,
  0x808800020000800a00000820220020000000800000000000020008000a00200208800008800200000000020000000820820000020a08828028000000200800000208000808220000020820200200808000800a00800008028800208200000008800000800828200200008008028000800800000800008200000800808220020808000820000800000008808200020000a00020208000000020020000000008020000020820200220008008000000008000000a00a00000800228200000020008228020200a08000020220208800008000a00000800020008200000020000228220008000000020a00200220800020000000000828200020208000020020020008008020208a00a00808028000800008000008200220000228008200000000000820028000000200000200820208a00000020200008808000000800a00000028020000208220820020020800028008220020000008828008200800008800200020000a00020200a00200020008208000000828008000000000020800200200000200008200000800008020200000000220808020820000a00800000200008000808208020a08008028020820208200000028220808800000020200200000800208200000020800000800008800000200800008008020000220a00208020028200000a00800020000008200008200800008000028000000800228000000000200000820020800008020000000000000a08008008800000000020000220808820008200800808000000200200800028020000800000008820000020000828820200220008020020000020000000008020220008208800000000800200020228800800800000200000808008800008020000800800008220808828020000000008800020228200000a00800000800000000020200800a00200000200820800208800208800200808028008220000208000000000800800800028020000008000200200208000808008800800020008020000808800800020200008008028008220008000000020200800a20820200000008020000020020008008828000000800000008028020000000000208000008800008200a20a00820008000220008820008220000008020000000200000200820000a00200020000220020800800800228000000000000008800a08a00000020a20800200000028000800020008200a00800020808200a00000200800008000000000020000220208820000200200808008000008000008020000220220008008800000020000228808008200000200820200020800800020200a00000028800008020008828008000020200820808008220000a2000000020000800880002000020080000802002020800800002000000800082020000080820000802000080020082000000080822000802020000000880,
  0x200000000028008020200000000200a00200008008008000000020020000000000200808000020008200008220800208000020020200000a20000000800000808800000000008800020008220200200008008220a08800800000020800220000020200a00020800008a00200028000020020008808000020800000008828000000200208028000820008800000208200000a08008200200000000808200800000200820208000a00000000228000200008800000800800208000000820008020808000000000820008200800000220800208000000200008008000808200000208820000020008208800208820028000200008000008200000800800008020220808200000208800800a00000028020000000000020000000828808200800a08000000000020208800028020200000028000000020200028008208000a00028000000020a00000020008a00000020008008220808808020000a00808020800020220008a20008200200808220808020800000220020008020008200800220020008000008200000800820000028020008020800200000000a00000000020200028008208000000808020020000000800820000020008008828000220000008020028020008220828220200800800000200000800200008028a00200028800020800a00000800228000200800020000a20800200020000200a00220020200000800008008000200200200008020800200a00808020000000008800000a20200000800208020800a00000008000200200000200200800000808000a20200000008000000200228820000000000000000208800200008000000820000200028000000a08820028208000000028800020820008000808208000800208020200000200000000228220000820808200000000820028008800200000008000000000220000200800800028020000200200000000200820a00208000220020200028000000020008008008000a00000800008200200000008808000020008008808000000a00200828000800008a08020200200000020020008800200220000000220208200800220000800820000200000200008820228000200008000208000008a08000200020000000000000a20a00800020028220200800820008020808808800020000000000820228800800808000020000000a00020020800008008820008000a00020008008800008200820220000000800000220020800200000220800000008008028000000800020000000200800828208000200828000000200200a00000000020008a08008020800800028820008000800000028008020800008020000200008000008008220200a00000028220800020000000200808200000000220808220000008000a00008020200800000008000020800200028020000000,
  0xa00000008020220800200000208200800808008220800008020000028200a00200008000800800a00000008020208020000008000a00008000028820000020020200220000028000000020208220008008200000200800020800000800020000a20200000808000020208000020000800008800828200000000200000020020008200800020a00200800800000820200a08000200000200800020200820800020020000200000200008200020008a08000200a00a00008800028800200028000000820000800020000000208800808000020800a20000000a00208000828000200008220000000a00200200000028800800228020008020808808020200820000808020000200200000000008800208000808200000000820800200020000000008200200200008000020800008208020028000008020820000200800200008028800000000808020020000008008200820800208008020200000008808000000200008000220820208000028000000800200028000200800800800228000008800000020200008008808020000800820820000800008000000228a00000800000000800000028020000020800020008000220800020800000000200000028200000000028820208020800800000000800200808008008020200028000020020200020000228000800200808220a00208200820000800000820020008000000200000220000000008820000a20208800000000020000200008000220000028800200000008020000000000000020028220800200800000008820000028800000220000008008028000800a00000200000800a00000200020000000008028200a00020808208820200000020000000200020000208200008008020020020000000808000020000008000000020808208000220800200a08000000800800a00000008220200808008008000800008028000220800200800000000808028000220000808020000228200000008008028020200a08800220020208820020008000000008008020000a00a00020000200008800000200820000008008200000000808820000820208200020200a00200800028000220000008020008200000820820000200008000000020820000000008020000200228000028800000a08800200020000820028000200a00200000020a20008800008028020808020800000020a00020820000000000220000220800008a08820000200008008008200220000200020020800200200820008020800208808000800008008000000000a00220000000000200808820028000008800020008200808008020000020800020020008000000820808020200208200020000a00000000808020020a00008000008020000008020208800000a00008020800200220800028200008820000220a208000208,
  0x8200200820028020020000a00020020200000020020200800008020008008a20800000000208020008808000020000800008008020a00800008820200020000800000008a00200000800008020208008020000000008220800000020008228000020200008000808028000200020800208800000808020028000008000028200000a00828000000800008000020208000000800008000820200000800220000800820020200800800a00800008800200028000000a00000a20000008000800200828208220008000800000220800000000228200200028000028020800000020000020000000000000820208820008000200200000000020200008008800020000008200000220a00a00800800020020208200820028000000808008200820000820000008220a00800800000000000008000000000800220000208000200228808000000000000020220200000820828000000200a00008000020808a20028020000808200800200000208200000000200800200028020820000a00000008800000828008000200000000028000a00208a00800220220008000000000000800220800008000200808008200820208000000008000008008000200a20008000028028020008000000028000000a00000020a20008008000028200000220008008800a00000000220020008020820208000808208000028820000820020220020808200808000820800008000220800000208028000020008a00000000800200820000208a20000020020020000a08220020000200000008000000020a00000800228000a00800828000000200800820220a00200000800208000000208008028000008000020008020000000008020000000208800028800800808000200820008200000200000000808800208200008a20000000800208000028008000000000808000a20a08220000020000800008000008020a08200820200200000008020200000a00020008000200a00820000208200000a00800000800800008808020000a00228000020000000000000028800008000008000a00808028028000820a00000008000200008a08008200220800008020200800200200800020020a00800000200020008020028200800000828028008020200a20000208200800208000000220200028820200000800020828200000200200000200a00008000800008a00800028000028800000820800020000000820000020020800220020000800a00200008020000808800820008200000808000000a00000800000020800200000828200000800228808000800000008008200a0000000002020002000020000002002000080000000020000882000000800080082080822020000880080002080020002802000800020022080000080080020882000002000800082000002,
  0x808000020200800020020220000000200008200200008220820200200000020820000800000200000008a20200000000200020a08020000008800800200820028000000000008020800008008008200200a00008800028020200000000000a00000000828000820200028000008020000200820020200000820808020a00000008808000000a00808800220800808208000020200208008020200020008220000028820000820000200020800800008200000a00000008000800000000000228020208208000020200200000000000000008000008020000800800008200000000208808000820a00200800000a00800000028220000000808000008000008828020200a00a00200000000800000800028008000800808000220a00008008820008800000008028200000000008800008020008000028200800208000020008800000220020000200000000808020220008000000208000800820808200020200200020028000000020000008800008a00020000200200220800020200000228008000800a00200820020800a00a00828000800808800000200200000000808000a00000020020000800208200800208020008000008220000000000000200800800200820000800208800020000020000028828200000200028008020200000a00000000020800008008000000a00220008200000800828808220800000a00020008220008028800000000a08200000020000a08020028000200008808000220820000208020008800200000020028020000808000208000000000000208800200828008028220000000008200020000820008000000008220000200200000800020008800200000020008800208000000000800800208028028000800000008000000008200800200220800208020208800800200808008000200000000020800200800800200000808a08020020000008020000020200008028800020200200000020000a00200020000000020800000800020020208808000000000800028000008220200200800000220808020008200000a00000808200200000000008028000200a00800000000000808028000800008820000020820000200000228000800020000000800a00000820008800800a28008208800a00a08800020220008000020208000208000020000220a00200008208000000808800000a00000020028008000000000020200820000a00020000000200020808008800808a08008000200808800020220020000000008000200800028800008000000200028000000000008020208000200800800000000200a20020028020000000000000020800808808020000200008028000200000808800000000000000000000200000028800000a00a00020020020220008220000008200808a00808220000808220,
  0x8820020200000000000008020208200000020220208008000008800808820000000a20000020008208020000828008200220200200000000800800820028020020000008020228000200800800000a00008000000000200200200008200000808028000200000008000008028a00000008000000800800a00000228800208000800000000800220000008200000800820200020808200800220200000220828020200000008820020000200000820208000208000008000020800a00000020820008020000008200000020000220800a08028820008000000820008008800208808800208020200800800000200008008028000200008200800020200008008800000020808220008220000a00000008000820808200000020820200028000200000200028020008220200820800008000808000800200000808000020220800800200000008000200800000220200008800828208000008000008020a00000a00008000220000808000020000800220008028800200000008028800800200000000820000020028208000208008000000000008000020020200008208008200020000220000000800a00200028000000000800020208800000808020000820a00020000020000800000000208000808000000200220208020800008000800220000000000808000800020000208008800000820208020000008000800020000000020800808808200a00000000000020200000a08008008000200008000000820008000020208a00800220000000000008200020000000808008000020a20208020800200200000000028020020a00000000028200200000020200020800220008020000000a20808008220800008808200a20200000808208000200008008020000000008820228a00008000808000a00000000028000800008020008028020008008808220a20000008820000200000000000008000800200000020020208820000000820a00000008000a20200020008008020000800800020800200208800000000000800020000800008008820200000008000020008200800000020008820000200000220020800800008000000200000028228a00000020800200000000208020028000200828020208800800000008020820208200000000020808800800020800800228000208000000000800220000808000020200200000020000000800208800008028220000000028008000008020000000000800020020000000000a08020020000200008800000800200000820000820008020000008a20000800820020000000008000200800000208000028800a00820000008020808200020000200200808008008000a008280000202008080200000280000002200002200008002080080008008002288282000000000008000202000080080282082,
  0x200800000028000200000200000000020000228000200800008000828020200200228808000820208a00000000000200020828208200000800000020820000a00000228000800a08000200800008028028200800200020808000020008808020200220200008800200a00200208000008220000000820020200008020000220800000020820000800000808808020800000208020220200000000800200000800828020028820200220008200000800a20808200200000220000000000000228020000000008800820220a20000008828000020800020020028200200000828000020008220000000200a00020800008200200000028028000808000800008800200008020008020008028000028000000a00020000200000800800220800200220800228800000000028000800800208800000a00008800000000000800a00000008000008000020020000000020008200000800020820208000000028820020000008800000008020008800020000800200200008000820a00000000208000000008800220200800000000000800000828800020820000008000208a00008800800000020200000008028020a00a00000208200000028008000020000008020020000a00a08000200020a00208020028820200000828000000800a20020020800200220800228220008800000000200008200820208200800800028200000208000000028200008028820000a20000028008000a00200a00008020020800020008200820200008000000a00000a20000008800200808800200800200028020000200000020000000800008800008200200008020800200000808028000000200200020800020800800200820000000200008000000000000000020020000008000028028200000800000200800a00000008000800a00200820200020000808000020200000800000208a00200200020000800000820008220020800220008000800a00000000208000000008820028020008008000208000200000800008020a00008008020200008a00020000200000200000020020208200020000200800a08820028000000a00800200220200000000200820200208000008200800800808008000008a20000000a00200020808008800a00808800020020000800000200200208808000000220808020000000000a00000000000000000a00800000000200228000208800200000008028000a08200000020220000000008008200000820008000a00000820820220000000020000000000008208808220000200000820008000000808020000220200000820200820208020008008820208020020200200000a00800020000000000028208a00800800000200020808008020208020008800008000800008a20008000200a0022080000800000022000802000020000,
  0x820020000200808000200820808808020200200200000000000020200808008008820000000800000000000000000020220800000800200800800008820028020008208020000800008000000208000008008000000200800800800020200800a28000000020000020008008000800020800000020a08000020200820200020808208200200a00000000800000220000000020008a08000220220808000028228800800008020228000208000800020800000000008008000000200000020820a00800020000000000820000200a20008020800028200200808000228000200800020008a00200008000000000000000028020000800200008000020800a00000000800000208028000800800820808028000800008800000a20200000008208820000008000020220008820800208000800a08800000820008220000220000200028028200020200000800228020008008808200a20000008020000200000820000028020808828808000000808200800000200200000020000000a08800000008800208808000008000008020020000000208200820220020808000008020020a08208000008200000a20000028020200000000200a00000800008000820a08000000000020000020000208200808020800020000a00028800028000000208808200000008208000028020008000820000020200000000020000800220020020000800828008000200800008008028200000220000200020800000820200020008808000208800000828008020800000a00800000220800000000020800200200000000a00000000000228020808000020000020000008000208220a00000000008800a08a00808200200800a00000000020208220020020800200a00828020800008800800000000008008000008000800000008000000a00000808008220008000008000200200220000228200000820800008020800800020200800200820000008000000028020008200000a20028008020008820808000200200200008020800200028800200800808200000028000000020028200000200200008000200008820000020200000a00808000200a08008828020000000a00820028000a00200020008020008008808200800a00028000000020000020000028020008a08008020220800020000028000000800008028800000000000220020008020028000000000a00008000200200a00800000200000000000000a20008220000200800000828028200800000200020000800000000820000a00000808008000a00000000008020000000000800000800800000800000000800a20008200000a00008000000200000800800008000208200000000000208000828200000808208000200800000200008200000800808020008020800208800028200008800828200,
  0x20008800020020a00008800028000020000820008020000000000808000000000208000008800800a08000008000000000020208220a00800008000020800000820200000808820000000820800228800000000a00820800208800208000000000020200008820000200808a28000020020800200008000000000000008200200000000028008000800220008020020008000800208200200000008200a00200808000000220800820020020000008220000000a20000208820000800200208000228800208000000020220008000000200020800808000028a00000800808220000000008800020000208220800008a00800820800000000200008020020000008000820008000008808000000800800020000000020800020000000800200000000028800000800000000820000800800020200000820020208800a00200000008020008020008000020808a00000000000808228028008200000028008220000808208020008800008000008000800200000008008a20000220008020200000020800200000208008820200800000020828208020000200800000200008000020008800000000020020a00008020808200000000020000200020808008000220800800a08020020000808200000028820000820800200020800808020008020208200000000020000200800000020a00228020008a00800220808020000000a00000000a00000008000008000808220000008a00008a00800000000808808008220000000028800200200200020020200820800000000208820200020808000020200020000020000808800000000200000228800000a00808020000028000000200808220020a00200000008200000800008000a00800228008028020800020828228200000020000000000000020028000000000a00020000000a00208800000000200020020000a20008800008020000800200808208200000200008000000000000020220200a00008000000820208008800208800208820000000020a00800000028020200820000208000808a20000000820208000800000000800000000000000208008800028020000808020200220008008020020800000000800000200000800800020200000220000000800800008800000020208200820028000200020020008220000828000000820000a00000008020008020000200220800008020200800000a20008200800000800800020820200028008208800000a20020008200a00200020228020000008800000000800228008020800000800800020000a00800800000000000000820000a00000a08008000800000220028208000800008000020a200080288000002008008008002000002008088202082200000200002002002080000080008000000208080000008080200080008208002,
  0x228020000000a00020008008000000800800000200008020028008800008200000000220a00000820000200008a08800000020000208828200000a00808028000000000008000200000000000000200a00808220000008200000000808008000008820808020020a00020800000200a00200000220020008000020028000200028820000000000020000000000208a20020008020000008008020800200008000000000000000028020000a00a00000208a00008028028000a20a00020008000000200020820228000008020000000200000200000000000000208008000820800800820208000200028020008000200a00008000200008200008000020000228800220020000020008008200000a00820200000800200800020000200800000200200800000020000000208020820000220008800800020000a00200000000800800800020008800000000000028200200800800008a00200008020000220000820020208020008808800220200000000800228a00200208820028020008008000020200008020820200000208008008020220000200800000020800a28000200000a00200000200a00200000008000020200000800008200000008800200000a08020000008800800800028008200000020000020020800008800028800800000000028000208808020028200008000000008020200808000000000808020008020000800200008000000200208808220000000000000200000008000820000820000000820000a00808208020020800000220000200020000208800000200808208008200000800200000008000008000020220820208800000008200000028020020000200220000200000800828808000820000028028020200000200808220020000200020000a00008000808000000008000028028800000220800020020808800008200020008200020200000200000820008000000008800200200000028000000000208000020000000200a20020000020000208808200a20200000028000000000808028228820800000000020200000020008000200200020008008220008020008220000800020000220000008008008020a00000a00800220020800200000028020008020020000220000a08020000a00000220008200000000800800020020808020000008800800220000000000a08a00800208200200028800000000000208000008800000820808200200000028008020820000008820000200200a00000228000800800020008000000800000200200008800000020a00a00800828000000800a20008220220008020020008800000000028008020008200020020820008800000200800208028000000200000000808008200000828000200020800200008000000a00008008008020200800820000a2000800000020,
  0x8200200000000000820208200020228000808200800000200800200000000000000000020000820a00008000208000000020808200220000000000008200000800820208020008808000000800200020000000000000220020000000008800800028800008000820000200808200008000200000200008020000000200008020000208028800000000a00a20808000000000208020020220000000820008800800028020000a20008800008000020008028008000800000000828200000200200020208000008000000220000200820008200020808008000008200a00a20008208020000028000020000000220000208a00a00800000008000000000820000800208028820000000200220008008800a08000000200200000808008220000000008008000800800800028000000000200000208800000808820008200000200020008a00800000028008000008a00008000820008200820220000200028800220020008808800220220000008000200020800808000008820800820008028020000000800000220800200028220200200008800000800000a00820008000200800808000a00000200028028800208020008000020000208008020200800000020200200800a20800208020800800000028820200020820200a00200820008008000008000000020000808000008020200000228000000a00000028800008000a00200000000820000000808008000000800008020200000a00800208020000008800020000a00200000200000200828028220000208a00020200000200028808008000000220008020000808a00020200000808220800020000000000828020200800800000208020200200000020a20000028800208200808000000000020200000800200200800a00000020800008000028020000000828020200800200800000220000208008820000a20a00208028020820008020000020200000208800000a00a00000820208000200200028008000000a08800020000000800820200000000820020000220200220000200000000028008200820a00200808000000000000828208800008800000020000000000008000000000008028008800008220000000000808000808000200208200820008000000828808000800200008820000000008808028200800a00220020020820808a00000200000008000000000a20200008808208200200028020008820a00200000200000008800000008020008200000000800008800000000200008000000000a20800020808008800200000008220020200800800208820008020020208a20000a08000000020000800808008020000000800200020008028020008000800208020220000808200020020800008028008000000008820000008000808220000008000800a00000000200008,
  0x28008000000000000020208820a00800800000200000000000200000000828008008a20200a20028000200000008800220800800200800000200200800820208800000000000200000200820008200820200028000000000a00000800000200808808000220220800020800008200800800000000800000200000020020208008820000800000000000000820000000028220000008a08008200a20800208000020200800008808020800200a00800008a20200008820008000208a00000028000200820808008020000000800220820008008000008800800220000028000200208020200000000028020200220000008000000820000000800020000008020008000820808008008200200800a00020228000a08000820000800000000800200020208820008020020008000020020020008a08000000220000208020028800800808008000000a00008820220000000800028208020008a00020020200808200000000000000000808000000200020800200000800008000020820800208800008a20200000800000200008000028020000000220000028200000000008020000208000000200200800000808208020000208820008200008000008000000000a20028000000000a00008020000008200008020200a00200800028a00800a20008228000000008000200200208800828000000208200000000220800000020020020000020800000a00800020800008000000a08028000020000808020020000008008828000220808008008000800000800020228200000200800000020a00028000000800200020020000000800008020000220000828000008000200a00000020000008800000200020800000008200020200020808208800800008020000020008000000000a00000820008008200200820000000820808020800000220000008800200020008000000228200000820000000020000000800200800000008020008820008008028008800000200008220200000828000020020200200008200200200800000000020808800020200a00008000000008020008008000000000000020800008000008800000200000808000800220000800208800028800808800020220800000008000208820800808000008800200000028000200800a00808000a002082080082000000008080202008008000000000200200080000080008200008280000200200080008202200000000088000208008080280200288002002200002288002008000200082000008008002082000008080000000008002008202000000000000080202200080280080200000002200082008000000080200082002000000000080208080000280200202008008000282000080208000208202080200202000002008280080000208008008000008002088000080,
  0x200000808000020020000008000820228020008220008020200800220008208800000020020000000000200800000800208000028200000208028020008a00200820820020000000a20000200020800228000208000000200000008020000a08020208220000800008000a20a00000008020220808000828020000008000008200220800008828000200000208000200800808a00020000000000808800200820000200020020000008020000220020000008800000000000020000220000200000800000020200000000000800200800808200000808028000028000a08220020028200000228008000220200028808200000800800808208020808000000000000008800020008020800028008008000a00200808208000800028000220200000020000008000800008000000000008200000208a00000008000000800008a20008020820200020020000000000208000020820208208020020200000008000228000800008000008800008028000208000200200028008020000200000208000008000800000200800200028020800200000020220800008800800000800000000800208200208200020020a00800800000020000800800008020200200000028028000a00020020000020208008000000020200828020000a00200000000028800208820008000220000008800000000008028000228a00000000808028000008200020008a20000000000008a20208020008020000200a00820000020008000000200020200008800020200a00208020020800000008000200020000008008000820200208008000820200000000220020808008008020800000000800200200800020820020800208000020000000008808000008020208808000008200800820020020220000208000220000a00020020000000a00200820208000800800000020800000800028000800000000000020a20a08000000000200000a20800000000800200028008000000220020000000200200000028800200000800200200208000028020800008000020008200000a08008200800808220008208a00200a08800000000000008000220000008800800000a00a00200008028000800a00800208200800820000000820008200028000800000828808200000000008000208000000800008008800000820020008000000220000208000800820000000200000200008000800200800820028020208208000220000200000800000000000a20000000a00a00200800228000000020808000a00208008808028000000228020000000200008000200000200008800208020000020000008020208a20800000020800a20000000a00008000820008000200a00000020020200208020208000000028028200000000000000008020808000020000200800820808020a2000,
  0x8000800000000200000800008000000000000020200000820020000800800820020008820800200000200020008000008200a20808200000000000a00028800200800000808000200a00000000800000020200228028028000000000000208000008828000020020208020828000200000820020008000200000000200800200000808008800000a08020020000200000808008220000000008220800000220800000200000008008028000000000800200800200008800008020208020000000220000200008008000800000808000200a00208000020000000028000228800000008800000800000800008200a00000000020008200800200008200220008820000220800000000828000000000200000020000200200000028000200020000000a00800008008000220800800000000020800808000020020808000000228800200a00828008000800200800200000208008800200000a08808020020000208020820200000008020008200000200020008028000800000828028000800800000208a20000008000000000008000020000a00808a00000208200800800008000020808228820008200200808020000800208000800000800200000800200800200000028000a20800000028000200800200000000000000200008008800000020000228800208000020000220200808000000020a00000000020000200200000000020008a00800000000800220820028800000220008008000800808020000200008020028000a00000220000000800a00000000000200000000800000a00000200008008200800208020208000008808020000020000028020000000a00800020020800008020020008020800008800020000008020008008000000a08008200020a00008020008820000020000008800000000008000000000200800028000800020000020020208008028200000a00000000208800000000820008800008800020200020800800028008a00200800008000000000000008020200000200020000800800028808020000808808800220000008020028000a00008028008020000000800808028000808200008220020a00000020000800000200000020000000008000028000000800800200200800a00028000020200800028220000000008000200a00200020808008000000828820000800200800000200800008020800000000800200000008a00800800000008200000808800220000800000000228800200220028008000a08008020200020000820820200800200000000020820008200820020220008800800000020008000028000a00200a00000000820000000000028220000820008000220a08828008008020808820020000000000a08800200200a08000020228000200800808008000200800000200800208820000,
  0x8208200008808000000a00800020008028200000028800000a00000020828200200000228000000020000a08800020800000000008000220000808008020220800000000020000008228000020000a00000800008800800000008220800000200000000020008800000000220200220028000a20000020000008200000820800200200808008800028000000a20008000820208000820208000200000800200200808208000020800808820028008020800820000200a20800000020208800000a00008000020000a00820020200200008800000000008020020020800200020000200000800208000020000808208008020000200800820020000000000000028a00000028000008800808020000028820000020008208220000000808220200000228020000a00800000800000800000008020000000008800008208000208200000008220200200028020200800220000000000800008008020000800000000008800800000800208800000000008208020200820000008000a00020000020220000800808220220008008000000000800020028020000808800800228200000820008200020800200000020000200000008200220008000800000220000028020008000200800020200800200a00000000000200020028200800800808028008800008220820008000008208800200a00800000008008000800008808008800808800000000a20200000828000820000228000020000208020020020200000028000000a00008220820200800800008028220000200000800000820200000020008020000020008028200a00200800200020000000808200800000020008200a00200820020020000800200000020800008820808008200000200008000200808000808028000800008000000020208008008200000000220020000000000808000228200000800000008800808a00000000000208200000220000800808000220200200020008028a00000208808000020008200800220000000020008200020a08008000008800008800000200020800028008020000800000020200800800200808008020008808820020000200000020000200a08200000028800000200800220000000200800200800808228000000200000808800008020000800000008200200020000008820000008000008000208800028000020008a00008200220200000020020200000800800028800208008020200020200800800000000800020000008000a00800008000220808008008000820000200000220a00000808020208000800000820008020208020820000200808a08020000000208820028000000000a08008020220000228808000000200008020000820000a08000000200000008020008800200220000008200a080200000000008008008000002008,
  0xa00200008028200000808800200000008808020028020208008020200020008000028000200800a20000228200000020800200820800000820200200200000808208820000000820028200208000020008000000020000008800200000000000000000a20000200000208000020000800200000000200800008808000020020000828008208220200000000028820000000008008200000208800220000800000800000200000208800020800000800020200000200000020000820208008008020200808000008000200008820000220820000020000200800200020020220820808800000000200000800000000020200220020000800a00000828000020008220808000220008028000020000a00000020000020000000820000020008020008000a00a00000000008200008820808200200808220800000820a00200000208000000820800000800000208800000a20000028028000a20800a08008020800000200008008200808a08000200000008020008028800a00000008000000200008800200220200020808208020000028028008200208020820200000008000008000000008000000000800000000028020000000008020200800208000000000200008000000008200000800808200000000000008000000200020800000800200008000200020a08208800208000200028800008800008008000000200808a20000208000800200008000800200200820000800000208008008000000000800220800008000028200220008a00000000800200a20828000020008200800000200200208000008000000220000220020800800820000000008028800008820200800008000020000200000008200800000000000000208028808028200800800820200020208800000220020008800820000800000200028008200200220808020000008220000020000008220020008200800000820020000800208000000820200828000008020008008000000a00200a00820000220000a00008020020808208020200200000a28000000020008800000200200200820000208000200028008000200a00800008020020800228000000000a00020000228a00800800000208000a00800020000000008008008200200200028020020800008a00000020200000800008020200208000020200800000000020000000000800800228000000008000008200000808000008220a08820808020000000000008200020a08020820220000000808000228000208000020000a20000028808000020200200008008800a00200000220000000800000000800800008020020800200a00000020020800008820000820208020800208000800028028000020000020000020000000208000020a20008000020000000a00a00020000800a0000002000000020800800,
  0x8208200a08000008020000a00000800008000008228008000000000200000008200000000800000800000808800200220000800020208020000020000000a20800800020208220008200000020800200000000008800800828800008000200800000208020208000020000200800008020020800000000000028000000000800000200200208028000800800228008008800200808020000200000020008200a20200000000028000800020020208000008220000000020800008800020000200000820220000a08800800000000208000820200200000a28008008000008000008020020000000000020800000008000228200a00808000000020000008000020200000000800000820a08028000008000208220000008000000000800000220208020020000a00800008000200820000208020008020008808828000800008200000008020800200808000000000828000020200800200828000000000800020020000000208000000000200828020000820208a08000000a00000800000000000000020008020200808208808020000000a00000008000800000800008000208000808000800008220020008820800220008000020808228800000200208008008008200000808800020000208200020208800200020000200020a00a00008000820000020020200000800200000200220008008808228200000000820000000808800000228200000020800000200008020008028a20000200000000020808000000000000800228800028000800200008008000800008000000200000800008000a20200020008008820000000828000200800028008000200800220820200800200800028000000200208020000200008000808200020200020000000020008000020008020000808000000a00200220000000000800020028000000800200000000a00000800800000200808800000020800200a00820000200000200008220800a00000020000800000028000020800200200000208200000800000000000000808008028200208000800220220000020008000020200028028000000200228020008000008a00800008020200808828000000008000000008820008020000220000000800808220220000220000028000800008000000820808800800228020008000008200000008008020020000200020000000000000828808000020200228028200000200220820008020008208000220800008800800208020808800020028000800800808220020000028800000800808220000208200a00020008000000008800800008800000020000000020000200008000000a00000020008020000020800020820200000000020000000808028000020200000000228020000800020008200000800000000800800020828008200008820800020000,
  0x208008808008000a00000028020820200008000008820008028020000020000028008000020a00000020008200000020808000800000208808000000800000000000000808800020020200008820020000800008008020000820000200008200200008800808200000000020020000200a00820000228820000008020208020000000020000020800208028020200208a00800000200800200000020000208200028020800000a20008220000000200820220020008000020000a00008a28000020a20800a00800220200000020000000200008200000208000000020000008020a00a00820208000000800008000000008000000000000008000000000020808008800200020000008808020000800020000200800000008000020800208000000200800000000028000200200020828208020008200000220000808208020000800200a00828200000000a08820028820200028020208200200208020000a20800220028020000800828008200a00a00020000200200000200828000020800800000228020008820800008000008828000000020000000000020020000200008200820800220800208200200a08000008800000a00020000220000000808000000000808020028a20808000820200000008800800000000200000020000000a00a00000028000000208020000200200828000200000000228020020200000800020000000008200008200020200208008220a00000828800028800208000800000220000000020000000808028020008200800820800008200000200808020020a08000000000000000000028208000000808820008a00000028000200800800808000008820008800020000000000a20000200000000228020028200800000800200000208208020020820000028008000000000200020008820800200028020000800800008220200800000008028000800028808020820208808000000020000000008000820800800028000220000820000028000000000800000800008200000000800800008008220800808000020020800208000000000200800000008028000000a20800200200808008008200000a00020800000800000228020208000a00800020028800208000828000800000000028000020208000000000020000208800000200a00208000208200000220028200800a00000000000820208008028008800200000000000800008020800228020000800800220200808008800000000200808020020820808000800000800200000020000020200200000020220008200000200000000800800000a00000000828200800200220020000020a08000820000020008000800200a00000828020020000200800000200000800808800020000a002080202008000000080202000208002000002080000000288,
  0xa20a00800008000020000020000208000008020800020200000000008020200000220808028000800200000028800008808000008000808008020020020000820000000200000000008000820a08000008008000200020000228000000208820000000008008800000820008a00000000a20000a00800028000800020008200800000000000028200800000000200800000008000020220000820028008000808220000000820208200000000000000a00800200800800000020008800000200020220000200a00820000800200000808208a20000000028008800000800020008000000028000000020208000008228200000220000008020008800800008200208800000000200200028008008820008800000200020000208808020000200008820200000800200000200000808800000028a20000808808008200208000028020a20800200020000000000200800200000008020800000200200808008000020200208020000800000828028200000208008020000800a00000028228000008800008220000800200008000a00200800000020800800000800008200008000828208000a00000000008800000820808008000008020000200220808008000020000200008820208820a00208000008820000008008000800a00220008008200000000800020000808800000000000200200000020000800228020000800008000000000220200020000000200008208008000820008020028008020808000808000a20008020020020200000020008008020000808800000a00200820028000200000200000008200008200800200000000800808020020000000000200a00200220020000000200008000008220008000000200020000020000000000000000808020000008028000020a00a00020000200000000020820000020200008800208000008020828008800200000028020a00800800000208020808000808000800000000000228000000208028000020000a00000200800000808000000200008000020008800200a20000008000000200000220000008208808000a00200828820220020000800800028820200008800000a00a08808000000200800000000200000000820008020000a08000020028000000800808000820000800820220200200008800008000a00020000020800008020000000020800a00008000820000028000220000000200028020800808008000020000200020000008820800020000000000200a20020200200800208000000220208000000028000200200008008020008000820200800000020820200020808020008000000000800020200200000a08000000a00200200008020200200800808200000800800020208820008028808008000200020000000a0080820002000800000080800000082,
  0x808200800200000800020008220000a00000000208a00000820008208820200a20000008200800220020028000000020000000200200000000020800000000008000000808000000020000008000000200a00208000008020220008a00000220020000000000000000800000028008800000000020208820200008020028020000020820000a00a00028008000000200a20008200220000200000220820800020020000000000200000000800000200020028a00000008000008200000808008000200800800028200200800808000020000808000800020000200200000008020000a00020000020000828008208800008200008028a20a08000820020200000a08000200800000028800200200800800820028000208200800008000208020800008020200200020000000800020000028200008228800000200800020028220000a00208000200800000a08020000800008000008000220200200000020000000020028000020800220808200000a08000020000200000200800020000000a08000028200008828000200200000808020028000008000800000000808200000020000000000000000800200200800000000000008800200a00008800008200220800a20008000000800000800028200800220008000000000228800020200200008800208000200200000228000000000000208820808a08020000000000200008020020808800000000000000020820000200000800800228000a08200000020000000028808008200000020028020200000000000008020008000800000a20a00008008200000000808020220000800800800208a00000020800008020200a20000008820808200820008020000a00000000800208028820008a00200000028000820a00808800020000000000000000000a08800000000200008220008008220000208008200000a08020800008000a00000808200000800200000000200208020000200800000200008008820200820820220020008808008000820000208000000000a00808000020020808a00020200000000800800208820a08000020028220000020808008000008008000000000a00000000200000800a00820000820000200000220800208800808008800000000008020200008a00000020200000208000220200800200800020200000820000000800008200800000820000000008008200800008000028000200800008020220000820800200820800228020000800800000028000000808008020208020000000000200020200208000000000200000000000200808000808200000008208828020000000020000008000208000820000200000000800000020a08008028008000208000808228200000000800200a00000200020028000800008008008820a00008020000a20208000,
  0x8000208000200800000020200208820820200220800008000000800000020008028200200000000000000008008000020800200800008008200000808000000820808000000208220000a28000220020200008820008800800800028028020200008800000800000000808200800208020028020800000200020000000000820000000a00000008800000800800020800020000208200020000220000808008200220008800000000000008000000008000008020808200200800020008000000000208008020000800000000020a20000000020208200000a20000028000208000808208200800000000000200000020008220000000020020020000000800800020220000800820200020000820000008020a08020008208200000008800000200000220020020200800200000220820a00800020008000000020020008800808000008020200008000800020200808000000000a00000200820200000000028028020020000200820000020008808000000000008000028008020200220000220020000008008000000808000820000200a00200020028000000800000000000208800808000200208008020000020008a00008000000000228808020020800000008208000800220000000020200808000228000008000000208a00200200000000a20000020808208000808800000000800000200008020200000a00820000800800000820000020000008820000020a08a00000008a20800220000000020000828800020020200028000008a00200800008200800200808800008020000000000000000208020008020200208000020000220000820800000800000200828208a00800800800208020800200000000020200008008208a20000000000020000808800020208220000000000020020008200000008800200220008000800000008000020020208020008000820000200020020200208000008020020808020000220a00000020000220200a00008028028000a08800000008800200828028000220a00820000008000a00020800000020000028008200820008000000208000800028000000020208800020228000000000000000820800808008028000000820020008200000020800200800208000028020000000220800200800000200820008000208808028000000000200000020000200200020220000008000800000020000000008200200000000800208820a00000020200200208000000008000800000020020200a00000000020000800200008000020200200000000a00800000000020020000000000208800000000820208200000208028020020800a20008000000800820808020220000200808208000000a008000000000088008202000000000008000000000000200080000008000200200200208080280002002,
  0x20a00020000220000200828808020820a00800020008200208008000200020808228000000200800800808008000008008000000200008000800020000200220828208800800000000208000008000008000800200208008000000000000000020020000a00808200200000000820200000a00028800000800008008000000000000020000000000200a28008000000208020800208220000200800000a00800020000220000000828800000000808000020220020208000808000200808a00000000000800000020228000808800800020800208000020000a00200028008000800000000800008a20000808000000a20000820020008800000000008200020800800800200020000220820200000a00000000220020200208000000a00200800808000220208820028000000808020820028000808000000220a00200200000000000800a28020000800000808800200020000000800008800808a00028000020000000808220200000028800000800a00200008020000200020000000800008200800200820200008020200000208008020000220008000000008000000208000020800808008028000a00800020000000820008000000028000000800820200200000a28000008000000a00020220000808a00000220020800000820000200000800000200020800808000008020000020808008000008820000028020800820000000000008200000000020000000020208200000a00028000020000a00000200800200028828008000800008020008200208800008000000000020000000820000008000008000a00800000220000208800800008800008000020008020008028020008000a00a20000000000000820800000800208008020200000a00008800200000800008800220200000020020200000a00220008000020000000808008000808000008000200208220820020200000000000200800208000820028020000800020000820800208008000000000200000020000008208800200000000008000020200800020000200020008800820020000008800000008a00a00000020020200a00000000000000008028808000220000028800220200a00820000208800208008000008000000008828000a20800000008028800200a20000000220000000000000020208020800000000000800808220000a08200020200200008000008000020200200008000800800000820008020800020000200200a08200000020a00000a28020208820800800000008020200808000008000008820000000800000000000000200800008800200200000220000000000000800028220020800000800000820000020008200000808208008008020000800028008000000020000020800800000028200000200a20000008020a0080000022800000880,
  0x28008000000000200000000820208220000200020008008008000000000000020208200200200800020000200008800000200208000820000000a08800020020200800000820228200800220000000800008000800000000800208808208000000008820020200008800808200800000200008000a20000020000200000808020000000820a08000000008200200000000028020800008820000000208000828000000200200000000020a00000008000020000228000000800800200028020000000208000208000000208800000020208000008000820800800028000a00008020028020220000220000000800800008808000000000228000220020a00808020000800000020000208020000208020028000808800008000020800828808020000000008008228800000800800000020a00000800220200000020020000000008020020000200008000028000200000200800220000800200828028200a00000800008020008008000000800000800000208820a08028000000800200000008200000000000000220220200200820200200000008020008020008000000020000000800008000800800028008000800808200000000000000800000200000800028800020000800828800020000208200000000820208008000000200800008000000800200a00020008200000a00000000200208220828200800000000020028000a08000800020200008028008008000000028008020000800000000228200000820008200820800220800028200200000020000800200800800008a00200000020200800000000000028020008000020220020808008008200820000208028008000200200808028000a00000020000000008820808000000200028000028020200820020000000808000000020200208008008000000800000800208020000000000208220200800020000800008008028020a00000a00000000000008000008200200808220020000800800020020000020208a08000020200008828820000020208028008020000000200020008000008208008020000000000000008800800828020200000200000800220a20000000028000200208220000008a20008800800028000800020800020200808208008020800200000800000800808008000020020000000028200220008208020020220000a00008220020800028000200820200008000000a00000800008200000008208000200000208028000008000000808020028800200820020220020008000008000020800200800020000800800008008020008000020008000200008800200800a08800000028800000a20000208200800028808020000000228000220800000008020020000200a08820000220008020808208800800200000000020000000800000020808800008000,
  0x820200020028208000800808800000020808800820200000200800008000020008008020000800200800800228020000220000020220200208800000200000800000020000000a08800020a00008000020200820a00020020000000a08200000200200808a08000200200200000020020200200a00000000800008000000208020008008008008800000200000028020008820028028200800800800220000a08008028200200000200800008800000200000000000008000820008800a08a00000000a00008000800000020000808800000020208228000000a00a00208020200000808008000000220200828800000820000800000000800a08000008200020800808008000000808028000208a00000000008028820000000800020020200808008000000008000000028020808000800020200808008000000220800200008008800800800028208000000a00020200820200820000000020008a08020000a00200220020000000008208800000000800000828200000a00020008020800008008000200800008800020000220800008008000a00008820020220020000020008200000200200800208000800228000000800000200820020020000000808200a00000208000020000808000008000000808800000000a20800208000000800800220008220000200808800028220000020020008200a00200020028000200220020020000000020000000200200208800000800000820028000000000000800020820008000808008020000028000020800000220000208020008000008000000800000800208000000a08020008000008808800200000000008020008800008a08020020000208000800200020800000800200200008000828000000000a08008020000000800000008a20008820808200000200020028000020200220800000020008800000000200008228828020200200028020020020208800000220000200000000000820008000028008220800800008020200000a00008200820208008820220800000200800000020800000000000000200800820200000808028020008220200020800020200000808800000000008028800228000200000820000000000208000020800200808800000a20a00000008008000008200028000000000800008200020008200800020a00000a20000000800008a00020020a00008028000008020200000000020000800000800208220008008000220800800028000020a00200028020220020a08a00000000200000000020008200208028000008800a08000800000200008208000000000000200020028000000000820008800800000000028820000028000008a20000820000000000208000000028220800a200000000000000200002080000008008002000008008008200208000088,
  0x20820008000200800008000a00800a20000020020800828008220800008020028028200000000000008820800a08800020020008008800000000a08020008000800000020800000000000808008000000008208828200800000008828000800008000020228800000008000000000000820000000220000000820208200008a00000200020a00220020008a00200a00000000820000800800020220000000000000000200028000000800200000000000020800000008000800200008008228a00000820028008800008200000000800000820800000020808800020000200a08200020020000000020800000a20200028800020800200228020208000008008800008020000008000000a20000220000008020008820808000200800000008000000208020008028200000008000020000a00a00020028200008020000200000000020028000800808000828020220808a00000220200800000020220000a00000808000000a00808020200820008020000008020200020020008220000a00000228000000200000020820008208000220000a00a08808000820800000020000200200800028200000000008008000820a00800008000200808008008200220200020800200000800008000008000000208000208800008800008000000000200008000a20200000808000000000208808000000000008820000800000a08028008000200200000028000000028800000a00000820000000a20a00800028200000000000000200000a08020000008200000000000020020808000020208820000020000008000208a00000020800800800028000200800208008020000000000800000a00a00200800008000200000000020000200028800208000a08028008020020008820020000000008800000220020208200000000000a00800808000000000008020028820200020000200000a00000008000000a00220008208020800a00000220200808000020028000000008020020000000008800220a20000800008000020808020020028000000800020008000800a08000200020a00020800000000200000000028000208000800200820008008808000200a08828020020000000000808008200008820800020800008000000020000800220000208020800200800000000000020028008800800800000008200808820020000000800000808000200000020008208000200a00800008000a00008000000a00000820020200000008208000020000800200020028020000000008020020008028000228000000a00008220000000800000220a00000820820000a00008220028008000a00020020208000000208808000220008000000020000a00a08000000000008200800228000000808828200000000800000008200a0020080000820000080800802,
  0x20008020020228000000008000008800200800000220200208020020200000200008008008020000800808008000000220008220000200208000000a00000000820000800000800020200200200000020208000000028020020000808220800020220000208800220200200028800200800000008000000020a00200020000800000000000208820800828000008220000820020008200808200008000800000000020028200000028800208000000000800028a00008020808000800200028008000020200000020008000800000008020820800200000208000000820000020020208008020000020200020008000200208008000000000800200000000200008028808020020000200028200200800820800008000808000000020200008000008200020008228008000020a00820808000020008000800020220808000008008800a00020000208000200200800000200000808000008a20000008000020200a08800000228000000008800200200008000820200000800200000000800800800800020800200008008008000000000020000820800000000228200000000000220000200228820008200000208008200000000000000000020208000800200800800000028008a00808800028008000000220008000200200020008000000a00a00000208020008200020028020208008000000a00000800020000220200020008000000800228000000800800000000220800200a00000228820008808020020000000008800000800000808000028000200a20008008200008200008020200800220800000800800820820008000000800020000800008008800200020008000000000800000200808008020000a20008000a00000028800008000200008028000820208800020200a00008008800008000208200000000000200000000020000000828800220000208000008008000a00028000028000800000820228020008800000008000200828000000820000000820208220000a00008200020200208820000000000808000208800000000000000a00200820020000000208208000008820808200008028020008208800000020800020008000800200028000000000800800020208000000000800200220200a20020028020008020000028200800200800000800008008020020a00000820000008000200000020000200000008028000220808000000028020200020000028220000020000000200200000800008000800a20028000000a00800000000800000828000000200000000008020200800200028200020008028800000800808208000020800000020000000020800000000028200208020000008a00808200000008000008800800200200008200000020200a00028008028800200a00008000020000a00020008000200,
  0x20008000220000200000000800808820000200220800000000000000a08220028008000a00000000008000200000800008200200808800000200a08800028008800a00200000020200000000000200800800028028200000000220800228800200000820200820000800008200020208020020008000000000820200200800200008000000200008000020000200000008020000a08000820200200008808000000220000020000000020800820008208000000000808200000200020800008200000200020028000a00000020200000200828008008a20000800008000a00000200028200000808208808000000008008000008200000228028028020000000000200800008828800008000800000008000800800800820200000000228000020800200000020008200000800820020820008200800020020008000020008200800200028008800008000000000000000200808200a00808020820220000000020808000800800808000000200008000000008800008a00020008020000800008000020000a28808220820200200008020000000808020228020000200000000800200020800000220208020008000200808a20008000200000800000000220000028800020000200220820020000000a00020000020008000820000020000008020000800200000000028220808000008200a20200208800008000800000008000800000000800008000008000028008220800800000020200a00000800008000000828008220020800220020020800000200008008020000008000008000000020000200000200020000000200808000800020000008200808000800800000800200200800a00820008800800008800020000008000008200000000800000008000200020000008020800800000000800800220020208000800200800008800200800000000000200000028208800008008000000020000220020020000808028800020800200000828000a00200220808028800800208000208820008008828200220000800000000000000000000208020000800000220020200000008008a00800028828200020000200000200200000808020000200000208020020200800820800028000008000000000a20200208000028000000220000008000800200000028200208800800200200808a00020000000008a20020020000000020000000200000208020020000200808020200020208200020000000200008028008000808200000028800008820000228220000000800000800208008800220800800020008208020808008000228200008808000000800000200008000820000020020200000000200800000000008028808008a00800800020000820808000020220a00000800008000200a000000080000000002200200000200002200080,
  0x20020200200020200200000000000200800a00200020220020208000020008000800008008000000a00820000008000008808800020000808200008200800a00028800008000800000820200800000000008008000008008000020020008200008020020000200800200220808000028008a00000008020228000200a00000020820000000008000020800020020000020000a00028208220808008000020a00808000820000000000808820020000808000000020800208008800008220a00808008000020008200000020220000020800000a00200000020000800000000008208820a08008000000220000008800000000000020020000020200200008200000800800008000020000008800228000000000008220000008000020008800200828808208800000008000020220a00820020208000000820000020020200200000008800000200000000800200800800200000200800808200820800000000000800a08a00828220020008208000200800800000000000200000008808008820800000000200200200820028000000808800000008000a00000000020020008a08000020800000008008208000800000008020820000808000020000000008020000820200200000008800808820800008000000000800000a20808228028008200200000800200000008000800008000200820828000220200008020000800200000000000020008200000200800800208020228a00200a08000220000000808800200000200000020200200000828008008000a00200800000000800008000020200200008808000a00000820008220000200000000000820000008020000000000800020020020000a00800000020800820800020220008220820000a00a00000008000000a08a08020200000008000000000a00008820000000800800220800020000800000000200000008008008000200800800000028020a00800800008200200000028208800200000020000000200020828220220000a28000220200200208020020800000200028000000008200820008000200000828200020800208008000000808800000200020000800000200020008000800028200200020000000820808008000220020200828800008200200820008008820000000828000220800008800200020800000808200a00800008000200000000800000000000200008800000000808800000028200000020020000000008820000020000200000800008200000a08020008000208a00020000220200020800200820008000028008220800000008220000000800000200a00800020008020200800800800008000008000000000020008800000200000208200000000000808020800008200000028000220820a0820802022800020022882020000000020800000080000,
  0x800020008000800000000000020008200800228020800200000220800000220820028800000000000000000a00008000220020008000800008200000000000020000800200000020000800200000000000008000820208000800820020000000008200020200200000800820000a00200800000020200008a00000020200000a00800020020000220000008800800a08008008800008008000028000000008800208820200008020000000208000020008020008820808200000800008000028a00000a00828008000200008000200800200020800208800808208020028000000200000208220800028000000200800000008008800800800820028020000000000200000200008800200220a00a20000000800208820020000200000a20000000000208000008220000800008000000020208200800000000000020000000800000800008020820200020828008000000a20800000800208208828220000000828000208800a08808000000020208000000200000000208020000000200200008228000000800000200a00808000028020000800a00008020000000808000028800008820000008000800000008020220200800800228000000020800020000000008028000800000000020020020800000020200000008000800000200000008008008a00200020000020200000800800220a00000000008008000000008000208000800800800000a00008000008000020000028000000a20208020020200020000000008000800000000000028000800a20000220000800000800208200000808008000820008020000000a20000200008020000808020000020000800028008020200200a20828000800008200020008020000000008000a00008808020008020000000020000000000008000200000800000008008000a00820800200820200a08800028020008828020200000000008000000a20200000808220000000808008000800808200800000a00200200820008800000800000008200000028008200000000000008020a00808800020000200808228000200020208220820000000800a28800000000200000020020800208800020000020800020000008a20808200820000000008000008020220800208008028000000020008208020008200800008020000008008008220000220020028200808000000008020000008800000200200028008200800200008020020000000800020220220000020000000800000200000000a00000820020028020008200008000200200220800000200800008000200000a00808000028000008000800200220800a20000000000800220028000000800008000000200000220008008200200800000020800008008000220a00008800020000a00a08800020028220200020800020200000028800,
  0x200000200220008000000800808020208000800008000208800000008008000000208800000008800000020808200000008028800000020200008000220200200208808020820000800800020200000000000000020200000000020000208800800220200808800000020220800008008200200800800800200800a00200020200820000020028008200800800020000000200220000008000000208000020020000000020228000000220028000800a00800820020200008000008008a00000200000020000200020828008220008020800200200008200820020200200828020020000800008800000000000020820200a20008200000000000800000808200000000000800000220800200008008a00000a20008020020008000000008a00200020800208020200800008008220800820020228200000820800000820000200000200000a00820020000800200000020220000008000000000000800a00000020020800820008028000000000008020800200000028008000800008800028020000208800228000200828820000200008828000000020200200000208000008228000000020a00008000200200000820008008020200800800020000208000008000220008220008000200008200028020000808820000200000200000020000000000828808000020000808800020020008000820008200008008000000a20008020008000000800808800200820800020008200000200220020200800a00008800000200008020000208800800000020028000008000008220000000008800000000200200808028200000208020028000800000020220000200800000208220800008008000000808200008000000000808000020220208208020220800000208020000800000a08000000a20000828828000800200220000000020a00200000000020800800008200220a00000008000000000000828008820000a00000008820200028020008000808200000008800800000000000200000000008220a00008200800200000000200000220000000800020020200000000020000000000020008020800a00800800200220808220808200000208028020000000000220020200800800200020008820000000808200200200828000008000008020008208200008000808020a00000228000000800000000808228000208000800008800000000808000800a08200000000000000200020020200808008808000200208008820200200a00000000200820a00200820200000000808000000220008a28000000800000800000000000800028000020000000020000200a00200a20008228000000000820000000208028000008a20008000028020000200000000000000000000000220020000008000220000000008020000000a002000000002200,
  0x8808820208000200a00000020200200800808000020000828800020800208220000008000a00008020000820a08000000000020000820000200000800000000008020808000000000220800000008000800800020800208000000a00020000800200800020020a20008808800000000808000028000000000200020200000000800808200220008000000028800000020800008800808000800200000208820000208800a00000020008020a08000000208000800028808000200000008000000a00000a28800208800208000000020820200000828200a20808000008020800200a00000228220000020008020000208020808000000200a00008008020208008020200200200820020008a20200020028000000008000800000020000208000000200008000020008a00000000008020000000808800200220000828800000000000800008000800200220008020020008208000220800208000828020000200800820020800808200000020800000000028000020008000000000820000220000000220000020000020220200008020200000000000820200000000200020028000008820800000000000020008000a20208800800000220800020000000000a00028808208a00800208000008000000008000200800200000008008800000828000000a00000200020000220800800808220020208200000220800800820008028000200200820200020200028800000000000000008000800800200020200200808000000220220000208800200000000028008220020a08000020000800000000008208000200208020008000000000828020020008020008000200800208028028000000200000220020808208000000020000800000000020000800008000000208000008208020000000800200200200000000220000800808000208000000200000028800000820028200200808808020000020a00220800200000800a00000200a00800000008008800a00200000028000000000000000000200000008000020808828000000020000020020200000000800000000800000020808200a00000008008220820000008020008020200008000200820808008028008a00800800800200000000000000000000000000020008200000220808200000200800800200200008008020008220000020020020820808800028008000000220000200020000008020228200000028000000000800808000020800000020028008020000000000000200000220008000000000008800020000000000008028000000000020200000800800020200800208020800000000800208020020000008220008000020000a08800000000208020800000000000200808000000800800020200020000020000000a00a0802000000082020020000002000000002880,
  0x200200000020020000200000820800020000000008820008220000000008200020800220008000220800020000000200008808008020220000000800200000200200828220000000200000008800008000808000800800200028028020000a20800008000008020800200020808020000208000200800820020000200200020008800208008020000820200008000020000000a20020208020800200808200000208000000200a00000a08000208800a00000800200020200020828000000208000008000000200a00008200000800000800000200008208020008200000000028000000000808000208800000020828000a20200008020020800800800008000200000820008000000008028820008800000020820000020208008800028000208020000000a00208008020000200208800800220200000808800200000008200000028000000008000200820800008000000800000008800200200a00000000020000808000000000020008000800220200000200020000a00a00200000020820000208000000000000820020000020000028000000220200a00000208020000020008000020a00000800000000200800020228800200000820008200008800008200200208228000008800008800020028000000020008200a00200000020028000000000000000820000208020008020000808020000820800208000020020200000028028000008a00008000820000200000200000200020800000000000208020020a00000008000000820000020000000800008000028208200008200000000820008000000228000a00808800028000800008000008a20200800000008200a00200000000000800800820000000000a20008000800000008800220800200200008220020000208000008020000008000008a00008820028008800200020000008020000828000020200800020028000000000808028200020000a08800020000008020008008000208220000000000000000808028020008200800200800008200820200000000820000228020000200800220200200800020200800200000000000a20200020008000220000820000200000808008820000000200800020200800a00808000200800208020000008800200800000008200000800020200000000200000020820200020028020800000020008008800a00200800000200208008000000200008808008000200008000000000000800000800200000808008800020200200808020020020000208000008200000020000200820000820020000a20008200820200000800208008000000000000000208000a00020808028000000208800000820000008008000020008028000008020208000008000000800808000000200800000000020800200028820000020a00000000208220,
  0x208008820000220008200020020820008a20008000000800220800000a00208200000028800800020008000020a00208800028800000000828000220008000008000000208000800020000800820000020000208008008000800200220800000820008000000020800008008808200200000a00028028a00800820020220200000200008220800800028028008000200820000200000800800800008200000800020008800a00820020008000008200020020000000228008200020800028008000200000808808200000000800000200020000800000008000000028020000000008a20808208000800208000000200808020000028000800a00008000020008808000200020008000000208820200008028020000a00000828200000000000000220820200008000020200200008020000800808a00820008800000028000208000000000000000200000020008008000008828808000800200220028208000a00020808208800008000800020200008000000000800a00828000000220800000008228220008200800000800000000028020200800220820008800808208000008000200800008000020808020020020800008020008008000008808000020200000008008028a00000828800208000008800020008020000000028000200200200000000000008a00800220000000008808000000200028820020200000208008020800000200820028800008008000000a00000228000000a20800800008000020008020000220220000200000008000800a28000200020800000020000000000020800000200200800008020a20800800000000000008008000220800800000008200200000220008200020800008000008a20208800000200020a00800020008020800000000020000000228800200000000228000000000000220008000000000808020000800208000820008000008a00008000200808020000008020000008000020000208020000000800200220000000820000008000000200200020800000200208020000008000008a00800220200800200000020000208208000008000800200800228020008000000008200000008800000000800800000020000000200000008000808820000220020000008820020200a00000800020000208200020000200200008000000020a00028020000a00a08000008220000008a00008000800200220808000000000020028220800a00a00000200800000008828000020000208000008000008800800008220000200008000820800208000200800800000028000000200000000000a20000808020008020a00828008000020800800020200200800000000200020008228008000000800008820000000a008008200200000080000082000008008200280280002000008280200200008008,
  0x800200200800000820020200a00000808000000008208000020200000820020000000000820020008020200220008020020000200000000800208008800000800000008008220020008000000000000000820008000a00808000028000020808000008008220000800008000000008000000000200800200020020020200008020000000000808020208020800200020028820000200808008000000208000000800200020800028000800028000020000208800000200220000028008008000800028000000000000020820020220000808808000000a00200800008800000220020008820800200020008800000828020200000000820000020a00a00800000200000000000000000a20808000028008200000200020200800a00208000008220000808808000800808000000020020200000020200220008000800000820000020028200000000008008000000a00008000200a00200000000008200a00008020020020208800000020000800228808000200008200800200000200220828000800808000800208200200000808208000000008000020800200a20000008020008820008220800800000020200800800800020008020000000800020000200008808000000008a28000020a00000200800200000008020000000020a00000800028a00000a00000220000200800000228000000000008200220800200000000a20208000008200020008208000000a00000028000008000000820000200820800200800200020008008000208820800800000008a00800000000200000000000000000000000020008220800000800800008020a08800020000220008000820208800200000008000000208200800200000000a20000220000008008028200000200800808000020008a00020200020000000008008800800800020000a00a00000020000000800820000000200200208800200000a00000000000800000000800020220000800020008020800200000008200800200020000000008220000220000800000008220800a00000800000820000000000000a00208020800200200808008000000200a00020008008220000828800220000200000808008800000020820028800008008000000020000800020000020200a28000008000000800808228220000800000200000008228008000200000a08000020000208000820020200000020000000000a00020000028820000000808000000800008008020200008008020008000200220000020800000800000200800200800008008020200200020008000a00800020000000808a20800000000000200008000200200800820220020008208800020020200008000208a20800208028000220000000808200000800000000200a0000822002000000080000802800800080020082000000,
  0x20200820000000800208200008000820808000020220000000208008020000a00220800000000a00008828000020000200000008020008020000000200000800020020800008020820008020000808008200800008028000000000200200020000020208000800220800008000008200a00a00200008000820808000800000000008020008200000000208008020200000228800200800200800020008220000008000000800808008020020820a08200000220000000208800000000800208000020200000808000200020a00800800000820000820008000220008020020008200a08000000008200008220808000000200208008200200000800808208000000000820020a00208008000000020000000020000820200a00800000220800808800200820200020028008800800a00000220020000800000000800000800800000800000020020020000800000000008000008020008000020000208800020000000000008020020000a00000200200200028000000000808a20028008000800220828000200000000800000800008200020000200200808800220000000008800208000000000800000820a00000000000820000020000208000000200800200020a00000808028000000200020200000a08200000028020000800020008800200008008020a00208a00808000200000008808000020000020020028200000a08800200000000a00000208200000020000008a00008000008008020200020828008200800800008000020008000000000000a00028000028020200008020000a20200808020000000000000000000000a08200808000000008820000000000000020008200000800000000000000000200000000020000828800208020208000020020000a08800008028200000200000000a00200008000228000a00000020200020a00200820000000008820008000200000008000020220a00020028020020800020000000200200200820020000a00200000008800000200000020220008000828000200200000020008800800200800228020000008008000800000000008200000000008800020800000808800020200200000820200a00000800000000200008800020200000008200008000a20208200000000a00800000000028800008000000000200208808800000820008200000028a20800800000000020800000000000000800020020208a00000808020028020808000800000000008000008000800008808028000a00a00020808000020008020008000a00000200000000000000a28000008000a00008000220820208000000208200000a20008000020208000800008200000800800220000000028000000800000008800020000a00008000028000000020800008000800a00008008000000220000000000000208,
  0x200800800228828000000800008000020800808200000000a20000820020000800a00028008000020800200008000000008a08000000020800208000200800800008008008020008008820220200000020808200020200000000000020008a00800020000008200800000000000000820200000a00820020000020000000020000000000800000200020000800000020a00000020008200000008008000200a20800220008000a00000a20828228000000800000200000000008020000820208800008000200000000808228000000000800020020800000000000800800820008020820a00208000000200000820020000000008800028008800000800000020220000208800220200808008800028800000200808200800008200800020020200000800008000200008028000000008000008000000000028000200000800020020028000800820820200000a00200800220200000808000200000800208008020000208020008220000800200000200000208020008228800000208020028820808a00000200a00200008800000020800820008000200008000800008220800028000200020208000820008000a00028000000820200800020000220208800008000020000008000028220008200020220000800a20000000200000008000000800800000808028800200000800008000008800008200020000828000020a00000020000020000000200808000020800220820000000000200020000800200208000000000000020000000000000820000008800808020000008220008000808000a00200028000228200a00020000208000200000800008000208800000000a00800000008020000800000800200000800000008000020000000000008800800a00808020800a00008820000020000000000208200008200000000000800200800000000008820000000800200220000220000000828020228000800200800208800200800020208000800a28008008200800000800008220008800000000800000000020200a00200800008000000808a00820028800008800800000220000228000020820208200000028000008008008220000208000020020000000808020008020000008000008000000828020200000800220000008020008000808200200008008800020200800028828000800000020000020000008800000000020000020008008200208000008028200800200020008000800808000020a20000000800000200800000008208020a00200020200000000028020208800000820028000820000800028000020008828000000800000028000020a00000a00000208000008000000020000200820800008200808020000020220a00800820000200808220000000220200020000220800a000280000000200008000000200,
  0x20000800008000000808800008020220800a00008200200808800000000000000020020000200000020020000000208008000000800200020028000200200028000000a00008a00000208020008000000220020200208028200000800220000008020200000000028000008000820000800800a00008008000008200000008200000800000220800a00000820020a00200a08000000020a00200000028000200020808008200000800000000220000220008028020000800000200200800008000220800000200000000000808808000200000000028820008800808000008008000208200808020220008028008000000000200808008a00a00200020020000800000000008800200820800000800008008028020800a00000800208020000000800020000000200020008200000a00820000000208200020020a20000808800200800200000000008200008000808028220000a08000220200200008008200000000020820020820808000820200800000820020008000200000000008800800a20028028220000000800000820200000028220000000008820020000000200000008200000000020208820a00200000000000000800008200000800000800200020208020008000200a00008800008000208808000020800008000000000220200028028028820208200020020000000200800200000008000000208000800000000008000800000820000800000000028008020a08a08000000220008820020028000000000008000000000200020200800a00820000200820200200020000200200808000200800000820000000200000000800020220008800800200a00008020028000000200220008020020000200800000200200800008000000000a28000000000a08800028020020008208000000000808208000000000000020008200000a00208000000200008800028008020000800028000020008000820220200808a20800200000a08020020000200000028000000800200000000000820000020000008220200000028000000000820000228200000020000200000000008820000a00a00200000200800000008020208000000008000000800208a08008008a20000200800200000808220808020800208200020000800000008000020020008208020000200200008000000200a08008020008200000000000008000000a28800000000000220820000200000820820020000208008820020820000828008208800808008008000200200800000008020000228000000a20000000008200000000008000200000800800800008800000008020200020a08a08020000800200820008000000000800808020220200200000020000200000808220000808008800028020008000028208200800000008000a0020800000800020080002,
  0x800000200000228800008200000000008020000a00000020008800008008000000000208200028008000000220000008220000800800020800008000028200a00800820800008000000208000020000000020820000000a00020008020200000820000220220800200008020000800008828220200200000820208000000008020000820000820808200200a00020000000800208800028000000808000800200000200200800200000000a20020000000208200820200000000000028000020800020000028020200a00008008000808808008000020200220000200200a00020008020820008200020008220000008020008000008800000008a00208a00020000020000020808200820808000820200800000000800220000808008820028820000028000008a20000200008000000a00000800200000808a00000000220808200020008000000020020200000000800000028200208000008000220208000008020000800200800028020800200008200800800020000208200000000808000820008008800020220000800828000020200000020028020808820020008200008808008020800200028828000800200a08000000800200000000000a00200808000200800000228008008000000020000208000800020000000020008020008000800200a00808000000000000000200000000000808000200000028020000220000000008228000800028000200820a00208828028200000028000008820000208000200000000028808000200008a20028000800800000008028200008008800020200a08200800028800200008800220020200000820028000200000000000a20800800020008820800200020000200000a00808020200008000000000800000200800000020000208000000000000800000200800808020000028220000200008000200800000000200820808200008220000000000008028820800808000020800200028000000000200008020000000200020008000000008a00000200000a00008820000000000220820028820000000000200800000000828208800008228000028020a00800008200000008a00008020000000020000028200000008000208820800000020000000000000028000020800800000000200208220000000020000208808220a20008000028020000800020800028000008800000028a20000020000000200200008000000020008000028228000008800000200220000028000000200800a20000220000808800020000000000800808200a20008a08000028020800000020000220800008000000800008028020008000000000800020000000000820008200208000000200000800808020008000000020000220000800220000000a00000008000000800a00220020000000000008800028,
  0x8800000020808000000808008000000820200200820200220800208808000200200200000020200000028808028800000008000200020008020800008020000000028028000800a00800000000800200000200820000000800008000800820800008000208200800008820000800008000200208000020000800000000028020000000800800000200008208800020000000028808020020000000820228200000820000200a00200008000028800000820028000000808020000000800200008020028000000020020200000808208000000a20200028020000000000000028028000a08200800028220000008000000a00800000008220800800000808220000808000020020200000800820008800008a08008000000800000020208000000000808000800200008020220200200000008000800808000820220000008008008008200808820000020800200220800008200000808000200200008220808000200000808000200000808800020028200200000020008020200800000000800200820000200000000200008000800808200020200800000000020000800000000000028000208800820200220000020008008020200020800228000000020000020200000020020008200000008820000020808008020020000200008000208a20000800008008000008800008020200800200000000200200020020008200800820020200800808000000020000008028000000000800000000028000200200020000020000820800000800200000020008200200200008020000000008000200800200800000208220000028020020000000000800000020008820808020220000028800000000000020020028000008208000000200000020808200800008200008000200800000008220220000028000200820800000000200000800820008208820000000000200000200008000200200800808020000000000200028028020000020800200000a00000820008000800008000028000a08000800000a20008800008008020000800000000020008000000228000808820000200000800200000000200800208800008000000208820000200000000800200820008020000028000008020800220200000a00808000020000000008020800800828000020000000800020228220008800000200820a08820020020000008000020000000800a00808000a20000008008020800000200800008820008200800000a00000008828000200808808000028800000000008000220000000000020220008200808208a00200000020208020200808820208800008000020000800000a00008020800000800800000000800220000200a000000000200202000008080280000208000088000288200080208000008008082200000082002082000200202008008,
  0x200000220000008020828200000800008020200800808200820020800000008028208020000a00008008820200820000020200000200800200a00008208800000000200808020028000808808020020200000000008000000800020020008020008020808000200000000008220220808020000020200200008000028820208000000000000000020008000220000a08008000200008020800200200808800800020a00208000800020a00000028020220000a00200800200820000008000000000808a20000020000000800800008000008828808200800200000820200000200000020208000008200800008000000028800008020000000020000000800800000000000000008000000200000200808208800800000020220800000000000020200000000808208020200a00028000200800020000208020000008800200800808000020000800000000820200820000800020028820000028008000020208000000000a00008200000000220000208000000000a00000020008200200000020008800a08800800020200000000000200000808808000000000008a00800200220800220008200000000220008008200000800800200000000808020000800200008000200200a00028020000800000800808000000000020808200000800220000000000000200800000000208200000020200200020000000800000220020008200000200028028000008020000200800200020008200a00000008820000020a00800000000200208008000008200000020020000000208000000028000008208000000000808208000208000200000808020000a00000820000000008808000000020200028008000020208020800000220000000808000020008020800208000000000000000800000800020008020008808020000000200000008008800200200020000000008208800020000000028028000200000808800200020200000020208820208800020200020808028000008000000800000200200000208000020220008000800020000200220808028820000000800220a00208000020000a00000000000028a00000000800228200800020000000000200000828208000800008820220000200800000008800200000828008800000020028000020200820028228000800200000000000800208028220000800008020028000000800000020000208008800008a00808020000000200200000800200020808820800020000208020820000000000028020200800208208820000800200008828208000208200000020020008a00028000020800208808200a00000000008000800000800020000820a08200800020220208020800200200008808000000000000020008020200000a28000000020800200028028000200200808000000000a0000000,
  0x8000200800020000800208008008020200800820000228000008028000000200008200000020000000000828000020008200000208820200000000000000000800008008020a00820000000000008800000000000208220808008000200000828000000008000000200800200008000000020200220008020000000200008000000800200808220200808000020028000000008008208000000208800000000200800000200200808a20020008800000820008008000000a08800200200200020020020800000028008000020000a08800000020208000020200a00800800008020000008000028000220800000000000200a00008000028800000200800000020008800000228200008028800008200800a20008020820008800000000220800800800020800000200800220000200000000200800000000020200800000020000008000a00000008028000800000020008020008020808220020200020020200200000800020000800200008800020000208000020000020000208020008a00000800800008000008a00008200020000208800200000a00828020000820800800820200200000020028200220200008000020a00000220808000200000208808020000008000008200000000020800200000808008000228000008008028008000a00000008028800008000008000020008800000000a00a00000008200000000200800020800000a00000008a00000020820000800000028000000020200000808000220800008000200820000200000208000a00828008000800000808020000000200000008000a00000828020020000808200020020000808020800020020000008800200800000a00000000020000200000028800008008808000a20800200028000000a00820000008000000000000000200800000020000000000a08800008000200208020220000200000808008020200a00020000220008220008008000000020000200000208000000020800000220000000800000000000220020000008020208020000020008000000800000020028000800000000220000800200808000000200a28028000020000000000200800000000020200020008000000020000000220008020000000820800200200800008028000000800000000008820000000020208020200000800008200000a20020020a20000820008000020808000008200800800020800000800200808028028820000200020020200000800000208200008800008000200000000028000000800200800000200008208000220a00000a00000020000000000820000a20000800000000000208220000020020800800000200020800008000020800200220008208a00000800828020020a08a00800008200000000808008000800200000020a00000200028008200008,
  0x8220020000000008200000000800020008020000008800220820000000000200000a00200008000800000820820208020000200000000800000008020000800200000000220020000808020000800008020820008800000000020000a00800020008000200000008808220200008020808020000200200000008000a00200020208000000000020200200200a00020000200008800020000200000800008020800800008000008200000008020020800000000000020800000020008008000008820000000020800a00008200220800800000000000a00000800228a00800020008008000200a08820000200000828808200800008028028008820200200008000020008000008220a00000228800228200000000008008000008000800000220008008800000220200a00020000000008800808008020000820000000a00800008000008000a00008028000820800200000200220000028000000a20a00800000020200200000800200200808020800200800200000028008000a00020820020000a08000800008200008020820000020800020008000800208020800200000000800000020020808028020000800000a28800200000000800800000800008800028200820808000020028020800820800020200000200000000000008020000000000000028000000800008000000208020000008028008200808008020008000000000000200000000820808200020000220808200a00200000800020020a00200820020000000828020008000008200028020200000220020000020800008800000000808000008000200000808020000000200008000220820000820800000200000020000000820800200000200220000008800000200008000008000a00000000000000000000200800228020000020008008000208800020020200000000020008000000800800000a20000028800200200000800000208820200a00000220020000820000008000808008000008800000800020200000000828000000020a00008828220000a00200008208800800008000000a00200020000208020800000000000200a00200000200020008220808020000200008020000800800000000000020008008000000020208020808200000200200000000220200000800008000800208000020200800200800008000800808828200800800800000200000000000020000020208020000000800000000820020020008008000000800200000000000800800208000028000808808800200000000000000000a00200000008028800008000820000020008220000200a20000220020200000800200000220800200000020028000000000800200000a00000000008020a08020800208220808a00800020220000208008000800200000008008020a000000000,
  0x208028020200000800200000000000008200008020220808208808000000000200808000000a00000808020020800200000028000000008808008000200800000000a00a00200820200000008a08008000000008220000200000a00800008008820000808800020000008000020000800800200000020800808200808000200000220008020820200200008008200800028008028800800800800008220000820000000000200000020000a00208800000000000000800800200020800200008000000200028808208820000a08000200a00000808000000a20000028000008200800020808000020000000808000a20800020808008200000200020020000000000000008200200020000000800000a00020028000008000008008020800200008200000008008020000200a00208800020000008808000000020000020028000a00008000000000020200200000000200800828000020000200028008020200200020020228000000000000220000008808008208800808000000008820800000808000020000000008020800a08000820200000800020820000020008008020020000200000028000820008228008020200000a00800220000800020008200200208000820008000800800000008800a00000000200000000020028000a20000820020000020200020808200200000a00000000200a00020020000200000000808200000000a00820208000008008820008800000208008000000808800000020000800808000020000208028800008200200a20008000000800808020200200200028020208800200228008020000000800800200020008a00008000800808000808228200000800820220000800000000028a20000800008000200000020008020020000800008008000800a00000020200008008020208000200220800000820000008800200020200008800200000208000020000a00200000020008000000200008020000800200008028800800008020000800008800800200220200800800200000200020020008200000800000020000000208000020000008020800200000000020008228800200808020000220008000020200200000a00008020820808000820208200008820008200220000208000008000200828000200800800800020000000200008008200000008800000020020800020028000000000808800200020800220020228000000808808020000200808020000020008020020008000008a20028028000000020800200000008020000020820200020008020200a00208020228020800008800000020208008800008820800a28000008020800200008000000800020000220020000220000000200000a00000220020008008000008200008800020000a0000800000000022020820000000002080,
  0x8200000020200000008808220200a00000008008800000800800000020000008020000000800200000000000800200820000020000a00000200a00000200808000800200020808200800800a08800028800008800020208200000220000020000000800808228200008000000000220008020828208000800808800000800200000020000800008028800200800200800000000000008200028200000800008008220220000200000000800000800000020000008800820028820000020820008000200028000000200000a20020208000800820008000000200208000020000800020020020000200000800200020200000808200800008000000008a20000000000020000800008808000220800220820200800200220800208000808000020020a00200800808000220200808000000200000020008008000008000800200200200208000208000000000020008000000000000008800208020020208220208800000000a00a00000808020000808820800020a00200200008008000000000000000000208000000028020008020000208200800008028028800008a20000000000800228008000000208008028000200000820020200020008208020220000000000020000000000000008020800000820020020200008020000220020200020020000200a00800000008020800200000008020200800800008800008808020020200a00000000208020800000000000200000000020028800000808000008800008208800200220000808020200800808028020008000208000828028000800200008000000800208800000800200828000000000808000000200a00000828020208220808808000000000808800020000000000028008200a00000020808020000a00200008020000800800800028800000800000000200800220000008200000020008000200008200808000a00a00208000028000000808820000000000208000000020008800000200020800228008000820800200000020200000800000020000008000028000200200220000200020000800000020200200000000000800200008000000000800220000008000800a28000020220000000000020200800008800020800a00008000000800008000008200820000820020000a00000800808200000808808808000000000000008208000000a00800000000208800820000200208008800000020000800008000000208220008000000008000800000820000008820028200000800028028800200208000200020000020820008820200a00008000220808000800220020008828000020200000228028020000200a00028200020008000000020000208008000000800200200020028220008000028028000800028800000220208028000000800200800800000000200808820,
  0xa20208000020000000208200000000020800220028228000000a00008200200800000008200200000008808020020200000000000a00000800028000000008028000028020a00200820200000800200008020020200000000000800a00000020200000000200000000a00008008808000000800a28008020a20000800008200200008820000000220000020000008000000800000220000008208800028200008000820000800200808000000220808200000000020000028008000a00200200028000a00000028020008000a00008800200820008828000000200008020000000000a00a20008200000800020000000000800228008020000000020808000020200808800028000200000820000820200000008000800008200028000020000208008000220000020800220200000000020200800000808020200200000800800000200200220008000200000020820000020800800008020800208208020028000000008028208020808000000208000000800000200800000020008000200000a00828000200000020808220220a08000800000a00200828800028820000008020220800000800000000000200208000000200a08200008200000008020000000020a00020000000800a00808000220800200200020208020208008020000020a00200000008a00200000020000000000000800020220a08200800028800000208820000800200000000208800008000020008000000828000008820000000000200000800820008200020a00000020208000800208000028800208000800000000200000008200220000200020028020000000020200020008a08800200a20000200020020800200800008008000a08008020000000208020000008020a00a00000020200a08020800200200000000800000a00008020028000800000820008000800800008020200a20008000000200020000800020000800200820000000000000028808000000000200000200000a00200020020000800200800000000208020800008000008000008020020000800000008020008208000020800808008800000000800000000000800000000000028200000008820000020808020020000200008820020020200000800800000000800000800000000000000800200000200000000008020208008000208000008008000000000008800020228020000200000000800800000000228000000a00808000020800200000220200000800800000a00008000008000800200000820200200800028000020820800008008008200000200808000000800008000200020200000800000800208020008028000a000008002082208000208080200200000080000208002008080000000200082080200008000088080200080000080200000280202002008000080200,
  0x800028808220a00200220020008200800008008020000008800800200a00000800008000800008208000000a00200000820020000008200800200000200008000020a00000a08028228020000800000008800000820820000000200220020008020808000800000200000a00000200000008008828008200200820000000000a00800000208800000028008000820000208000008a00000220000028200000800000020a20800000820000800800000020000000800a00000008000200000020008800008000008000a00200020020200000000020008220020208200000020000000800000228000800808000200200000028000000220200808020020020808800000200000008200808000220800200020028200800820020020000008208000020000000008008000800208208028020220000800000000020000208000200220000228000200000200008820000020800a00000000800200000008200220a00208000020200000220000020000008000800200000808000820020000000008000020000008800000020000000008008208220800820008008000000800020000000008820000200820a08000008000000a00008000208000008000000008800000000008200800800800008008000008020808208000808000008200020000008000028200000a08800220020a00000000208200000800800008020200a28000028000a08a00000008000800008000000220200220020200200200208028008820008000820020020200000020000200800800020000200a00820008220000000008800000a20000200000008000000800008208020008800000200000208000000000800208000028020820808820008208020800008808000220200008800008a00000800028000020000008000000a00000020800008a00200820020008020000000820028020800200000200000800000800008200200000820200820200008020020800000020008208000000a08008000020000220008200000000228800200020000000800220200a00020000000020008000820008000008820800000200808000000000200008200800200000008a20000020000800020000200200800a00000020800800a08020200020200800808208a00a00020000008000208000820200200000800800000000000008020200800800020008000000000800020020a20000008028008000000028008008200a00a00020008000008008000000800800008800008800000008020220820200200000000000000800008200200000228000008000000000000000000000000000200800008200828208000200220800000820200008000000800000800000208020800220008000020208020000008020800800800000020200028008208000800028020000000000a0880,
  0x8220020008000800000820008800000200000000800020008200000000808020020].foldr (fun h t => h + (t <<< 8192)) 0

def n : ℕ := 4928

def lastSmall : ℕ := 1368

end A357741Data

end

section

open Finset
open A357741Log A357741Grid A357741Sieve

namespace A357741Data

/-- Each packed word holds up to 64 consecutive entries at its stated bit width. -/
def atIndex (data : Array (ℕ × ℕ)) (i : ℕ) : ℕ :=
  let (w, digits) := data[i/64]?.getD (0,0)
  (digits >>> (w*(i%64))) % 2^w

def b (i : ℕ) : ℕ := atIndex cuts i

def tl (i : ℕ) : ℕ :=
  if i ≤ lastSmall then atIndex smallLo i else max (atIndex smallLo lastSmall) (θDown (b i))

def tu (i : ℕ) : ℕ :=
  if i ≤ lastSmall then atIndex smallHi i else θUp (b i)

def pl (i : ℕ) : ℕ := atIndex piLo i
def pu (i : ℕ) : ℕ := atIndex piHi i
def c (i : ℕ) : ℕ := atIndex smallCard i

def wL (i : ℕ) : ℕ := (tl (i+1)-tl i) * scale / logHigh (b (i+1))
def wU (i : ℕ) : ℕ := ((tu (i+1)-tu i)*scale+(logLow (b i+1)-1))/logLow (b i+1)

def check (i : ℕ) : Bool := decide (
  b i < b (i+1) ∧ tl i ≤ tl (i+1) ∧ tu i ≤ tu (i+1) ∧
  pl i + wL i = pl (i+1) ∧ pu i + wU i = pu (i+1) ∧
  (i+1 ≤ lastSmall → tl (i+1) = tl i + c (i+1)*logLow (b i+1) ∧
    tu (i+1) = tu i + c (i+1)*logHigh (b (i+1)) ∧
    c (i+1) = segCount mask (b i+1) (b (i+1)-b i)))

-- All data checks are independent of the analytic inequalities they certify.
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mask_checked : sieveW 0 500001 ds = mask := by decide +kernel

/-! ### Kernel checks for the packed grid -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk0 : (List.range' 0 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk1 : (List.range' 64 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk2 : (List.range' 128 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk3 : (List.range' 192 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk4 : (List.range' 256 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk5 : (List.range' 320 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk6 : (List.range' 384 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk7 : (List.range' 448 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk8 : (List.range' 512 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk9 : (List.range' 576 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk10 : (List.range' 640 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk11 : (List.range' 704 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk12 : (List.range' 768 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk13 : (List.range' 832 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk14 : (List.range' 896 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk15 : (List.range' 960 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk16 : (List.range' 1024 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk17 : (List.range' 1088 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk18 : (List.range' 1152 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk19 : (List.range' 1216 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk20 : (List.range' 1280 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk21 : (List.range' 1344 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk22 : (List.range' 1408 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk23 : (List.range' 1472 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk24 : (List.range' 1536 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk25 : (List.range' 1600 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk26 : (List.range' 1664 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk27 : (List.range' 1728 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk28 : (List.range' 1792 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk29 : (List.range' 1856 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk30 : (List.range' 1920 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk31 : (List.range' 1984 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk32 : (List.range' 2048 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk33 : (List.range' 2112 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk34 : (List.range' 2176 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk35 : (List.range' 2240 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk36 : (List.range' 2304 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk37 : (List.range' 2368 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk38 : (List.range' 2432 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk39 : (List.range' 2496 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk40 : (List.range' 2560 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk41 : (List.range' 2624 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk42 : (List.range' 2688 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk43 : (List.range' 2752 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk44 : (List.range' 2816 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk45 : (List.range' 2880 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk46 : (List.range' 2944 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk47 : (List.range' 3008 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk48 : (List.range' 3072 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk49 : (List.range' 3136 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk50 : (List.range' 3200 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk51 : (List.range' 3264 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk52 : (List.range' 3328 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk53 : (List.range' 3392 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk54 : (List.range' 3456 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk55 : (List.range' 3520 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk56 : (List.range' 3584 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk57 : (List.range' 3648 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk58 : (List.range' 3712 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk59 : (List.range' 3776 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk60 : (List.range' 3840 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk61 : (List.range' 3904 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk62 : (List.range' 3968 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk63 : (List.range' 4032 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk64 : (List.range' 4096 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk65 : (List.range' 4160 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk66 : (List.range' 4224 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk67 : (List.range' 4288 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk68 : (List.range' 4352 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk69 : (List.range' 4416 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk70 : (List.range' 4480 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk71 : (List.range' 4544 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk72 : (List.range' 4608 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk73 : (List.range' 4672 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk74 : (List.range' 4736 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk75 : (List.range' 4800 64).all check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rowChunk76 : (List.range' 4864 64).all check = true := by decide +kernel

set_option maxHeartbeats 800000 in
private theorem checked_chunk (j : ℕ) (hj : j < 77) :
    (List.range' (j * 64) 64).all check = true := by
  interval_cases j
  · exact rowChunk0
  · exact rowChunk1
  · exact rowChunk2
  · exact rowChunk3
  · exact rowChunk4
  · exact rowChunk5
  · exact rowChunk6
  · exact rowChunk7
  · exact rowChunk8
  · exact rowChunk9
  · exact rowChunk10
  · exact rowChunk11
  · exact rowChunk12
  · exact rowChunk13
  · exact rowChunk14
  · exact rowChunk15
  · exact rowChunk16
  · exact rowChunk17
  · exact rowChunk18
  · exact rowChunk19
  · exact rowChunk20
  · exact rowChunk21
  · exact rowChunk22
  · exact rowChunk23
  · exact rowChunk24
  · exact rowChunk25
  · exact rowChunk26
  · exact rowChunk27
  · exact rowChunk28
  · exact rowChunk29
  · exact rowChunk30
  · exact rowChunk31
  · exact rowChunk32
  · exact rowChunk33
  · exact rowChunk34
  · exact rowChunk35
  · exact rowChunk36
  · exact rowChunk37
  · exact rowChunk38
  · exact rowChunk39
  · exact rowChunk40
  · exact rowChunk41
  · exact rowChunk42
  · exact rowChunk43
  · exact rowChunk44
  · exact rowChunk45
  · exact rowChunk46
  · exact rowChunk47
  · exact rowChunk48
  · exact rowChunk49
  · exact rowChunk50
  · exact rowChunk51
  · exact rowChunk52
  · exact rowChunk53
  · exact rowChunk54
  · exact rowChunk55
  · exact rowChunk56
  · exact rowChunk57
  · exact rowChunk58
  · exact rowChunk59
  · exact rowChunk60
  · exact rowChunk61
  · exact rowChunk62
  · exact rowChunk63
  · exact rowChunk64
  · exact rowChunk65
  · exact rowChunk66
  · exact rowChunk67
  · exact rowChunk68
  · exact rowChunk69
  · exact rowChunk70
  · exact rowChunk71
  · exact rowChunk72
  · exact rowChunk73
  · exact rowChunk74
  · exact rowChunk75
  · exact rowChunk76

theorem rows_checked : (List.range n).all check = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hin := List.mem_range.mp hi
  have hj : i/64 < 77 := by unfold n at hin; omega
  apply List.all_eq_true.mp (checked_chunk (i/64) hj) i
  rw [List.mem_range'_1]
  omega

theorem facts {i : ℕ} (hi : i < n) :
  b i < b (i+1) ∧ tl i ≤ tl (i+1) ∧ tu i ≤ tu (i+1) ∧
  pl i + wL i = pl (i+1) ∧ pu i + wU i = pu (i+1) ∧
  (i+1 ≤ lastSmall → tl (i+1) = tl i + c (i+1)*logLow (b i+1) ∧
    tu (i+1) = tu i + c (i+1)*logHigh (b (i+1)) ∧
    c (i+1) = segCount mask (b i+1) (b (i+1)-b i)) :=
  of_decide_eq_true (List.all_eq_true.mp rows_checked i (List.mem_range.mpr hi))

def grid : Grid where
  n := n
  b := b
  base := by decide +kernel
  next := fun _ h => (facts h).1

theorem card_cert {i : ℕ} (hi : i+1 ≤ lastSmall) : ((window (b i) (b (i+1))).card : ℕ) = c (i+1) := by
  have hn : i < n := by unfold lastSmall n at *; omega
  have hM : b (i+1) ≤ 500000 := (grid.mono hi (by decide : lastSmall ≤ n)).trans
    (by decide +kernel : b lastSmall ≤ 500000)
  have he := ((facts hn).2.2.2.2.2 hi).2.2
  rw [he, ← mask_checked, segCount_eq]
  have hbound : 0+500001 ≤ NMax := by decide
  have hm : b i < b (i+1) := grid.next i hn
  have hprime : Nat.count (fun j => (sieveW 0 500001 ds).testBit (b i + 1 + j) = true)
      (b (i+1)-b i) = Nat.count (fun j => (b i + 1 + j).Prime) (b (i+1)-b i) := by
    apply count_congr_lt
    intro j hj
    simpa only [zero_add] using testBit_sieveW_ds hbound (b i+1+j) (by omega)
  rw [hprime]
  have hz := Nat.count_add (p := Nat.Prime) (b i+1) (b (i+1)-b i)
  have hh : b i+1+(b (i+1)-b i) = b (i+1)+1 := by omega
  rw [hh] at hz
  change (b (i+1)).primeCounting = (b i).primeCounting + _ at hz
  exact Nat.add_left_cancel ((window_card hm.le).trans hz)

theorem small_theta {i : ℕ} (hi : i ≤ lastSmall) :
    (tl i : ℝ) ≤ (scale : ℝ)*Chebyshev.theta (b i : ℝ) ∧
      (scale : ℝ)*Chebyshev.theta (b i : ℝ) ≤ tu i := by
  induction i with
  | zero =>
    have hb : b 0 = 1 := grid.base
    have hl : tl 0 = 0 := by decide +kernel
    have hu : tu 0 = 0 := by decide +kernel
    simp [hb,hl,hu,Chebyshev.theta_one]
  | succ i ih =>
    have hn : i < n := by unfold lastSmall n at *; omega
    obtain ⟨hl,hu,_⟩ := (facts hn).2.2.2.2.2 hi
    have hlo := (ih (by omega)).1
    have hhi := (ih (by omega)).2
    have hmass := logMass_bounds (a := b i) (b := b (i+1)) (grid.pos (show i ≤ n by omega))
    have hsplit : (scale : ℝ)*Chebyshev.theta (b i : ℝ) + logMass (b i) (b (i+1)) =
        (scale : ℝ)*Chebyshev.theta (b (i+1) : ℝ) := by
      rw [logMass, ← mul_sum, ← mul_add, window_theta ((facts hn).1.le)]
    rw [card_cert hi] at hmass
    rw [hl,hu, ← hsplit]
    push_cast
    exact ⟨add_le_add hlo hmass.1, add_le_add hhi hmass.2⟩

theorem theta_sound {i : ℕ} (hi : i ≤ n) :
    (tl i : ℝ) ≤ (scale : ℝ)*Chebyshev.theta (b i : ℝ) ∧
      (scale : ℝ)*Chebyshev.theta (b i : ℝ) ≤ tu i := by
  by_cases hh : i ≤ lastSmall
  · exact small_theta hh
  · have hs : (atIndex smallLo lastSmall : ℝ) ≤ (scale : ℝ) * Chebyshev.theta (b lastSmall : ℝ) := by
      simpa only [tl, if_pos (le_rfl : lastSmall ≤ lastSmall)] using (small_theta le_rfl).1
    have h := theta_down (b i) (grid.pos hi)
    have hm := grid.mono (Nat.le_of_not_ge hh) hi
    have ht := Chebyshev.theta_mono (by exact_mod_cast hm : (b lastSmall : ℝ) ≤ b i)
    rw [tl,tu, if_neg hh, if_neg hh, Nat.cast_max, max_le_iff]
    exact ⟨⟨hs.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)), h⟩, theta_up (b i)⟩

def θTable : ThetaTable grid where
  lower := tl
  upper := tu
  zero := by decide +kernel
  step := fun _ hi => ⟨(facts hi).2.1, (facts hi).2.2.1⟩
  sound := fun _ hi => theta_sound hi

end A357741Data

end

section

open Finset

namespace A357741Sweep

/-- `cum` is the prefix sum up to and including this row, in ascending order. -/
structure Atom where
  loc : ℕ
  mass : ℕ
  cum : ℕ
  deriving Inhabited, DecidableEq

def headCum : List Atom → ℕ
  | [] => 0
  | a::_ => a.cum

def consistent : List Atom → Bool
  | [] => true
  | a::as => (a.cum == a.mass+headCum as) && consistent as

def scan (y : ℕ) : List Atom → List Atom
  | [] => []
  | a::as => if a.loc ≤ y then a::as else scan y as

def cdf (l : List Atom) (y : ℕ) : ℕ := (l.map fun a => if a.loc ≤ y then a.mass else 0).sum

theorem cdf_of_all {l : List Atom} {y : ℕ} (h : ∀ a ∈ l, a.loc ≤ y) :
    cdf l y = (l.map Atom.mass).sum := by
  unfold cdf
  congr 1
  exact List.map_congr_left fun a ha => if_pos (h a ha)

theorem cum_eq_sum {l : List Atom} (hc : consistent l = true) : headCum l = (l.map Atom.mass).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [consistent, Bool.and_eq_true, beq_iff_eq] at hc
    change a.cum = a.mass + (as.map Atom.mass).sum
    rw [hc.1, ih hc.2]

theorem scan_cdf {l : List Atom} {y : ℕ} (hs : l.Pairwise (fun a b => b.loc ≤ a.loc))
    (hc : consistent l = true) : headCum (scan y l) = cdf l y := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.pairwise_cons] at hs
    by_cases h : a.loc ≤ y
    · rw [scan, if_pos h, cdf_of_all]
      · exact cum_eq_sum hc
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact h
        · exact (hs.1 _ hb).trans h
    · simp only [consistent, Bool.and_eq_true] at hc
      simpa [scan, cdf, h] using ih hs.2 hc.2

theorem scan_scan (l : List Atom) {a b : ℕ} (h : a ≤ b) : scan a (scan b l) = scan a l := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    by_cases hk : k.loc ≤ b
    · rw [scan, if_pos hk]
    · have hka : ¬ k.loc ≤ a := fun hh => hk (hh.trans h)
      rw [scan, if_neg hk, scan, if_neg hka, ih]

def sweep (x : ℕ) : List Atom → List Atom → ℕ
  | [], _ => 0
  | a::as, l =>
    let rem := scan (x / a.loc) l
    a.mass * headCum rem + sweep x as rem

theorem sweep_eq {x : ℕ} {a l : List Atom} (ha : a.Pairwise (fun u v => u.loc ≤ v.loc))
    (hl : l.Pairwise (fun u v => v.loc ≤ u.loc)) (hc : consistent l = true) {bound : ℕ}
    (hb : ∀ r ∈ a, x / r.loc ≤ bound) (hp : ∀ r ∈ a, 0 < r.loc) :
    sweep x a (scan bound l) = (a.map fun r => r.mass * cdf l (x / r.loc)).sum := by
  induction a generalizing bound with
  | nil => rfl
  | cons u us ih =>
    rw [List.pairwise_cons] at ha
    simp only [sweep, List.map_cons, List.sum_cons]
    rw [scan_scan l (hb _ List.mem_cons_self), scan_cdf hl hc, ih ha.2]
    · intro r hr
      exact Nat.div_le_div_left (ha.1 _ hr) (hp _ List.mem_cons_self)
    · exact fun r hr => hp r (List.mem_cons_of_mem _ hr)

theorem scan_all (l : List Atom) {n : ℕ} (h : ∀ a ∈ l, a.loc ≤ n) : scan n l = l := by
  cases l with
  | nil => rfl
  | cons a as => simp only [scan, if_pos (h _ List.mem_cons_self)]

end A357741Sweep

end

section

open Finset
open A357741Log A357741Grid A357741Data A357741Sweep A357741Rank

namespace A357741Final

def pref (up : Bool) (i : ℕ) : ℕ := if up then pu i else pl i

def atom (up : Bool) (i : ℕ) : Atom :=
  ⟨if up then b i+1 else b (i+1), pref up (i+1)-pref up i, pref up (i+1)⟩

def model (up : Bool) (k : ℕ) : List Atom := (List.range k).map (atom up)

def numeric (up : Bool) (x : ℕ) : ℕ :=
  let atoms := model up n
  let rev := atoms.reverse
  sweep x atoms rev + scale * headCum (scan x.sqrt rev)

def dn : ℕ := 2*scale^2

def bridge (a b : ℕ) : Bool := decide
  (a ≤ b ∧ 7*numeric true b < dn*a ∧ dn*b < 11*numeric false a)

def chain : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b::bs => bridge a b && chain b bs

theorem atomL (i : ℕ) (hi : i < n) : (atom false i).mass = wL i := by
  have h := (facts hi).2.2.2.1
  change pl (i+1)-pl i = _
  omega

theorem atomU (i : ℕ) (hi : i < n) : (atom true i).mass = wU i := by
  have h := (facts hi).2.2.2.2.1
  change pu (i+1)-pu i = _
  omega

theorem prefZero (up : Bool) : pref up 0 = 0 := by cases up <;> decide +kernel

theorem modelHead {k : ℕ} (up : Bool) : headCum (model up k).reverse = pref up k := by
  cases k with
  | zero => exact (prefZero up).symm
  | succ k => simp [model, List.range_succ, headCum, atom]

theorem modelValid (up : Bool) {k : ℕ} (hk : k ≤ n) : consistent (model up k).reverse = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [model, List.range_succ, List.map_append, List.reverse_append]
    change consistent (atom up k :: (model up k).reverse) = true
    simp only [consistent, Bool.and_eq_true, beq_iff_eq, modelHead, ih (by omega), and_true]
    cases up
    · have h := (facts (show k < n by omega)).2.2.2.1
      rw [atomL k (by omega)]
      change pl (k+1) = wL k + pl k
      omega
    · have h := (facts (show k < n by omega)).2.2.2.2.1
      rw [atomU k (by omega)]
      change pu (k+1) = wU k + pu k
      omega

theorem modelMono (up : Bool) {k : ℕ} (hk : k ≤ n) :
    (model up k).Pairwise (fun a z => a.loc ≤ z.loc) := by
  rw [model,List.pairwise_map]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hj' : j < k := by simpa using hj
  simp only [List.getElem_range]
  cases up with
  | false => exact grid.mono (by omega) (show j+1 ≤ n by omega)
  | true => exact Nat.add_le_add_right (grid.mono hij.le (show j ≤ n by omega)) 1

theorem modelRev (up : Bool) {k : ℕ} (hk : k ≤ n) :
    (model up k).reverse.Pairwise (fun a z => z.loc ≤ a.loc) := by
  rw [List.pairwise_reverse]
  exact modelMono up hk

theorem atom_pos (up : Bool) (a : Atom) (ha : a ∈ model up n) : 0 < a.loc := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h : i < n := List.mem_range.mp hi
  cases up with
  | false => exact grid.pos (show i+1 ≤ n by omega)
  | true => change 0 < b i + 1; omega

theorem modelBound (up : Bool) (a : Atom) (ha : a ∈ (model up n).reverse) : a.loc ≤ b n := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
  have h : i < n := List.mem_range.mp hi
  cases up with
  | false => exact grid.mono (show i+1 ≤ n by omega) (show n ≤ n by omega)
  | true =>
    have he : b i+1 ≤ b (i+1) := grid.next i h
    exact he.trans (grid.mono (show i+1 ≤ n by omega) (show n ≤ n by omega))

private theorem real_range_fold (f : ℕ → ℝ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ range k, f i := by
  have h := List.sum_toFinset f (List.nodup_range (n := k))
  rw [← h]
  change ∑ i ∈ (Multiset.range k).toFinset, _ = _
  rw [Multiset.toFinset_range]

private theorem numeric_eq_aux (up : Bool) (x k : ℕ) (hk : k ≤ n) :
    ((sweep x (model up k) (model up k).reverse +
      scale * headCum (scan x.sqrt (model up k).reverse) : ℕ) : ℝ) =
    total k (fun i => (atom up i).loc) (fun i => ((atom up i).mass : ℝ)) x := by
  let A := model up k
  let R := A.reverse
  have hvalid : consistent R = true := modelValid up hk
  have hrev : R.Pairwise (fun a z => z.loc ≤ a.loc) := modelRev up hk
  have hsub (a : Atom) (ha : a ∈ A) : a ∈ model up n := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr ((List.mem_range.mp hi).trans_le hk),rfl⟩
  have hpos : ∀ a ∈ A, 0 < a.loc := fun a ha => atom_pos up a (hsub a ha)
  have hbig : ∀ a ∈ R, a.loc ≤ b n := fun a ha =>
    modelBound up a (List.mem_reverse.mpr (hsub a (List.mem_reverse.mp ha)))
  have hrel (y : ℕ) : (A357741Sweep.cdf R y : ℝ) =
      A357741Rank.cdf (range k) (fun i => (atom up i).loc) (fun i => ((atom up i).mass : ℝ)) y := by
    rw [A357741Sweep.cdf, List.map_reverse, List.sum_reverse]
    unfold A model A357741Rank.cdf
    rw [Nat.cast_list_sum, List.map_map, List.map_map]
    rw [← real_range_fold _ k]
    congr 1
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp_apply]
    split_ifs <;> simp
  have hs : sweep x A R = (A.map fun a => a.mass * A357741Sweep.cdf R (x / a.loc)).sum := by
    let v := max x (b n)
    have he := sweep_eq (a := A) (l := R) (bound := v) (modelMono up hk) hrev hvalid
      (fun a _ => (Nat.div_le_self x a.loc).trans (le_max_left ..)) hpos
    have hall : scan v R = R := scan_all R fun a ha => (hbig a ha).trans (le_max_right ..)
    rw [hall] at he
    exact he
  unfold total
  change ((sweep x A R + scale*headCum (scan x.sqrt R) : ℕ) : ℝ) = _
  rw [hs, scan_cdf hrev hvalid, Nat.cast_add, Nat.cast_mul, hrel,
    pairMass_cdf _ _ _ _ _ _ _ (fun i hi => hpos _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (mem_range.mp hi),rfl⟩))]
  congr 1
  unfold A model
  rw [Nat.cast_list_sum, List.map_map, List.map_map]
  rw [← real_range_fold _ k]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.cast_mul, hrel]

theorem numeric_eq (up : Bool) (x : ℕ) : (numeric up x : ℝ) =
    total n (fun i => (atom up i).loc) (fun i => ((atom up i).mass : ℝ)) x :=
  numeric_eq_aux up x n le_rfl

-- The endpoint inequalities are monotone in the rank, not in the ratios themselves.
set_option maxRecDepth 6000 in
theorem rank_bracket (x : ℕ) (hx : x ≤ 10^17) :
    (numeric false x : ℝ) ≤ (dn : ℝ) * rank x ∧
      (dn : ℝ) * rank x ≤ (numeric true x : ℝ) := by
  have hC : A357741Rank.limit ≤ b n := by decide +kernel
  have hX : x ≤ 2*A357741Rank.limit := by unfold A357741Rank.limit; omega
  have hS : x.sqrt ≤ A357741Rank.limit := by
    apply Nat.le_of_lt
    apply Nat.sqrt_lt'.mpr
    unfold A357741Rank.limit
    omega
  have hb := rank_bounds grid θTable hX hC hS
  rw [numeric_eq, numeric_eq]
  have hm (i : ℕ) (hi : i ∈ range n) : lowMass grid θTable i = (atom false i).mass :=
    (atomL i (mem_range.mp hi)).symm
  have hp (i : ℕ) (hi : i ∈ range n) : upMass grid θTable i = (atom true i).mass :=
    (atomU i (mem_range.mp hi)).symm
  have total_congr (p : ℕ → ℕ) (u v : ℕ → ℝ) (h : ∀ i ∈ range n, u i = v i) :
      total n p u x = total n p v x := by
    unfold total pairMass A357741Rank.cdf
    congr 1
    · apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [h i hi, h j hj]
    · congr 1
      exact sum_congr rfl (fun i hi => by rw [h i hi])
  have heL : total n (fun i => (atom false i).loc) (fun i => ((atom false i).mass : ℝ)) x =
      total n (fun i => grid.b (i+1)) (fun i => (lowMass grid θTable i : ℝ)) x := by
    apply total_congr
    intro i hi
    rw [← hm i hi]
  have heU : total n (fun i => (atom true i).loc) (fun i => ((atom true i).mass : ℝ)) x =
      total n (fun i => grid.b i+1) (fun i => (upMass grid θTable i : ℝ)) x := by
    apply total_congr
    intro i hi
    rw [← hp i hi]
  rw [heL, heU, dn]
  push_cast
  exact hb

set_option maxRecDepth 6000 in
theorem bridge_sound {a b x : ℕ} (h : bridge a b = true) (hxa : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 10^17) :
    7 * rank x < x ∧ x < 11 * rank x := by
  obtain ⟨_,hu,hl⟩ := of_decide_eq_true h
  have hela := (rank_bracket a (hxa.trans (hxb.trans hb))).1
  have heub := (rank_bracket b hb).2
  have hrxa : (rank a : ℝ) ≤ rank x := by exact_mod_cast rank_mono hxa
  have hrxb : (rank x : ℝ) ≤ rank b := by exact_mod_cast rank_mono hxb
  have hxa' : (a : ℝ) ≤ x := by exact_mod_cast hxa
  have hxb' : (x : ℝ) ≤ b := by exact_mod_cast hxb
  have hU : (7 : ℝ) * numeric true b < (dn : ℝ)*a := by exact_mod_cast hu
  have hL : (dn : ℝ)*b < (11 : ℝ)*numeric false a := by exact_mod_cast hl
  have hd : (dn : ℝ) = 2000000000000 := by norm_num [dn,scale]
  rw [hd] at hela heub hU hL
  exact ⟨by exact_mod_cast (show (7 : ℝ)*rank x < x by linarith),
    by exact_mod_cast (show (x : ℝ) < 11 * rank x by linarith)⟩

def lastCut : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, b::bs => lastCut b bs

theorem chain_sound (a : ℕ) (l : List ℕ) (h : chain a l = true)
    {x : ℕ} (hx : a ≤ x) (hy : x ≤ lastCut a l) (hend : lastCut a l ≤ 10^17)
    (hn : l ≠ []) : 7 * rank x < x ∧ x < 11 * rank x := by
  induction l generalizing a with
  | nil => exact (hn rfl).elim
  | cons b bs ih =>
    simp only [chain, Bool.and_eq_true] at h
    have he : lastCut a (b::bs) = lastCut b bs := rfl
    have hb (s : ℕ) (l : List ℕ) (hh : chain s l = true) : s ≤ lastCut s l := by
      induction l generalizing s with
      | nil => exact le_rfl
      | cons t ts ih =>
        simp only [chain,Bool.and_eq_true] at hh
        have ht : s ≤ t ∧ 7*numeric true t < dn*s ∧ dn*t < 11*numeric false s := of_decide_eq_true hh.1
        have eq : lastCut s (t::ts) = lastCut t ts := rfl
        rw [eq]
        exact ht.1.trans (ih t hh.2)
    have hbnd : b ≤ 10^17 := (hb b bs h.2).trans (he ▸ hend)
    by_cases hz : x ≤ b
    · exact bridge_sound h.1 hx hz hbnd
    · have hbs : bs ≠ [] := by rintro rfl; simp [lastCut] at hy; omega
      exact ih b h.2 (by omega) (he ▸ hy) (he ▸ hend) hbs

end A357741Final

end

section

open A357741Data A357741Sweep A357741Log

namespace A357741Stream

def digit (p : ℕ×ℕ) (i : ℕ) : ℕ := (p.2 >>> (p.1*i)) % 2^p.1

def unpackBlock (p : ℕ×ℕ) : List ℕ := (List.range 64).map (digit p)

def unpack (l : List (ℕ×ℕ)) : List ℕ := l.flatMap unpackBlock

def fast (up : Bool) : List Atom :=
  let locs := unpack cuts.toList
  let vals := unpack (if up then piHi.toList else piLo.toList)
  let loc := if up then locs.map (·+1) else locs.drop 1
  let mass := List.zipWith (fun prev curr => (curr-prev,curr)) vals (vals.drop 1)
  (List.zipWith (fun p t => (⟨p,t.1,t.2⟩ : Atom)) loc mass).take n

def calculate (x : ℕ) (atoms : List Atom) : ℕ :=
  let rev := atoms.reverse
  sweep x atoms rev + scale * headCum (scan x.sqrt rev)

def intervalOK (lo hi : List Atom) (a b : ℕ) : Bool := decide
  (a ≤ b ∧ 7 * calculate b hi < (2*scale^2)*a ∧ (2*scale^2)*b < 11*calculate a lo)

end A357741Stream

namespace A357741Stream

private theorem unpackBlock_length (p : ℕ×ℕ) : (unpackBlock p).length = 64 := by simp [unpackBlock]

private theorem unpackBlock_get {p : ℕ×ℕ} {i : ℕ} (hi : i < 64) :
    (unpackBlock p).getD i 0 = digit p i := by
  rw [List.getD_eq_getElem?_getD, unpackBlock, List.getElem?_map,
    List.getElem?_range hi]
  rfl

private theorem unpack_get (l : List (ℕ×ℕ)) (i : ℕ) :
    (unpack l).getD i 0 = digit (l.getD (i/64) (0,0)) (i%64) := by
  induction l generalizing i with
  | nil => simp [unpack, digit, List.getD_eq_getElem?_getD]
  | cons p l ih =>
    change (unpackBlock p ++ unpack l).getD i 0 = _
    by_cases h : i < 64
    · rw [List.getD_append _ _ _ _ (by simpa only [unpackBlock_length] using h),
        Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, List.getD_cons_zero, unpackBlock_get h]
    · have h' : 64 ≤ i := by omega
      rw [List.getD_append_right _ _ _ _ (by simpa only [unpackBlock_length] using h'),
        unpackBlock_length, ih, Nat.div_eq_sub_div (by decide : 0 < 64) h', List.getD_cons_succ]
      rw [← Nat.mod_eq_sub_mod h']

theorem unpackArray_get (l : Array (ℕ×ℕ)) (i : ℕ) :
    (unpack l.toList).getD i 0 = atIndex l i := by
  rw [unpack_get, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rfl

theorem unpack_length (l : List (ℕ×ℕ)) : (unpack l).length = 64*l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    change (unpackBlock p ++ unpack ps).length = _
    rw [List.length_append, unpackBlock_length, ih, List.length_cons]
    omega

theorem enough (up : Bool) : n+1 ≤ 64*cuts.size ∧
    n+1 ≤ (64*(if up then piHi.size else piLo.size)) := by cases up <;> decide +kernel

end A357741Stream

end

section

open A357741Data A357741Sweep A357741Log A357741Final

namespace A357741Stream

private theorem cut_get (i : ℕ) (hi : i ≤ n) : (unpack cuts.toList)[i]? = some (b i) := by
  have hz : i < (unpack cuts.toList).length := by
    rw [unpack_length, Array.length_toList]
    have := (enough false).1
    omega
  rw [List.getElem?_eq_getElem hz, List.getElem_eq_getD (fallback := 0), unpackArray_get]
  rfl

private theorem vals_get (u : Bool) (i : ℕ) (hi : i ≤ n) :
    (unpack (if u then piHi.toList else piLo.toList))[i]? = some (pref u i) := by
  have hl := (enough u).2
  cases u
  · have hh : i < (unpack piLo.toList).length := by
      rw [unpack_length, Array.length_toList]
      simp only [Bool.false_eq_true, if_false] at hl
      omega
    change (unpack piLo.toList)[i]? = some (pl i)
    rw [List.getElem?_eq_getElem hh, List.getElem_eq_getD (fallback := 0), unpackArray_get]
    rfl
  · have hh : i < (unpack piHi.toList).length := by
      rw [unpack_length, Array.length_toList]
      simp only [if_true] at hl
      omega
    change (unpack piHi.toList)[i]? = some (pu i)
    rw [List.getElem?_eq_getElem hh, List.getElem_eq_getD (fallback := 0), unpackArray_get]
    rfl

set_option maxRecDepth 1000 in
theorem fast_eq (u : Bool) : fast u = model u n := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · change (fast u)[i]? = ((List.range n).map (atom u))[i]?
    rw [List.getElem?_map, List.getElem?_range hi]
    unfold fast
    simp only [List.getElem?_take_of_lt hi, List.getElem?_zipWith, List.getElem?_drop]
    rw [vals_get _ _ hi.le, Nat.add_comm 1 i, vals_get _ _ (by omega)]
    cases u
    · simp only [Bool.false_eq_true, if_false, List.getElem?_drop, Nat.add_comm 1 i,
        cut_get (i+1) (by omega)]
      rfl
    · simp only [if_true, List.getElem?_map, cut_get i hi.le]
      rfl
  · have hlen : (fast u).length ≤ n := by unfold fast; exact List.length_take_le _ _
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none]
    simpa [model] using (Nat.le_of_not_gt hi)

theorem intervalOK_eq (a b : ℕ) : intervalOK (fast false) (fast true) a b = bridge a b := by
  unfold intervalOK
  rw [fast_eq,fast_eq]
  rfl

end A357741Stream

end

section

open A357741Log A357741Data A357741Rank A357741Final A357741Stream

namespace A357741HopHigh

def upper (x : ℕ) : ℕ := min (10^17) (x+x/128)

theorem upper_mono : Monotone upper := by
  intro a b h
  exact min_le_min_left _ (Nat.add_le_add h (Nat.div_le_div_right h))

theorem upper_le (x : ℕ) : upper x ≤ 10^17 := min_le_left ..

/-- Each direction uses its own grid of checkpoints, finer where its margin is smaller. -/
def checkPair (up : Bool) (atoms : List A357741Sweep.Atom) (a b : ℕ) : Bool := decide
  (a ≤ b ∧ if up then 7*calculate (upper b) atoms < dn*a else dn*(upper b) < 11*calculate a atoms)

def scanChain (up : Bool) (atoms : List A357741Sweep.Atom) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b::bs => checkPair up atoms a b && scanChain up atoms b bs

theorem scanChain_join (up : Bool) (atoms : List A357741Sweep.Atom) (a : ℕ) (l r : List ℕ)
    (hl : scanChain up atoms a l = true) (hr : scanChain up atoms (lastCut a l) r = true) :
    scanChain up atoms a (l++r) = true := by
  induction l generalizing a with
  | nil => exact hr
  | cons b bs ih =>
    simp only [scanChain, Bool.and_eq_true, lastCut] at hl hr
    change (checkPair up atoms a b && scanChain up atoms b (bs++r)) = true
    simp only [Bool.and_eq_true]
    exact ⟨hl.1, ih b hl.2 hr⟩

private theorem pair_ok (up : Bool) {a b x : ℕ}
    (h : checkPair up (fast up) a b = true) (hax : a ≤ x) (hxb : x ≤ b) (hx : x ≤ 10^17) :
    if up then 7*rank (upper x) < x else upper x < 11*rank x := by
  have h' : a ≤ b ∧ if up then 7*calculate (upper b) (fast up) < dn*a
      else dn*(upper b) < 11*calculate a (fast up) := of_decide_eq_true h
  rw [fast_eq] at h'
  have hd : (dn : ℝ) = 2000000000000 := by norm_num [dn,scale]
  cases up
  · have hL : dn*(upper b) < 11*numeric false a := h'.2
    have hk := (rank_bracket a (hax.trans hx)).1
    have hLx : (rank a : ℝ) ≤ rank x := by exact_mod_cast rank_mono hax
    have hxb' : (upper x : ℝ) ≤ upper b := by exact_mod_cast upper_mono hxb
    have HL : (dn : ℝ)*(upper b) < (11 : ℝ)*numeric false a := by exact_mod_cast hL
    rw [hd] at hk HL
    change upper x < 11*rank x
    exact_mod_cast (show (upper x : ℝ) < 11 * rank x by linarith)
  · have hU : 7*numeric true (upper b) < dn*a := h'.2
    have hl := (rank_bracket (upper b) (upper_le b)).2
    have hUx : (rank (upper x) : ℝ) ≤ rank (upper b) := by exact_mod_cast rank_mono (upper_mono hxb)
    have hxa' : (a : ℝ) ≤ x := by exact_mod_cast hax
    have HU : (7 : ℝ)*numeric true (upper b) < (dn : ℝ)*a := by exact_mod_cast hU
    rw [hd] at hl HU
    change 7*rank (upper x) < x
    exact_mod_cast (show (7 : ℝ)*rank (upper x) < x by linarith)

theorem scanChain_sound (up : Bool) (a : ℕ) (l : List ℕ) (h : scanChain up (fast up) a l = true)
    {x : ℕ} (hax : a ≤ x) (hxl : x ≤ lastCut a l) (hx : x ≤ 10^17)
    (hne : l ≠ []) : if up then 7*rank (upper x) < x else upper x < 11*rank x := by
  induction l generalizing a with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
    simp only [scanChain, Bool.and_eq_true] at h
    by_cases hxb : x ≤ b
    · exact pair_ok up h.1 hax hxb hx
    · have hbs : bs ≠ [] := by rintro rfl; simp [lastCut] at hxl; omega
      exact ih b h.2 (by omega) hxl hbs

end A357741HopHigh

end

section

open A357741Data A357741Log A357741Final A357741Stream

namespace A357741HopHigh

def upperInterval0 : List ℕ := [1003034752936, 1005522018413, 1009819737719, 1012541633947, 1017032925653, 1019902573984, 1024363727205, 1027603260725, 1031912114372, 1035913903760, 1039522554314, 1043649709499, 1046947715415, 1051893874878]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify0 : scanChain true (fast true) 1000000000000 upperInterval0 = true := by decide +kernel

def upperInterval1 : List ℕ := [1055074515974, 1060030574148, 1064127998234, 1069296378284, 1075009645665, 1079585476213, 1084863533939, 1090991679497, 1096646729040, 1101107181483, 1107961912022, 1115311245246, 1122234970316, 1129617979738]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify1 : scanChain true (fast true) 1051893874878 upperInterval1 = true := by decide +kernel

def upperInterval2 : List ℕ := [1136497198877, 1143081440353, 1148929228927, 1156538735871, 1164638169882, 1172957013950, 1181373637569, 1189938431119, 1198548067784, 1207109125409, 1215731333447, 1224415128685, 1233160951032, 1242079338349]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify2 : scanChain true (fast true) 1129617979738 upperInterval2 = true := by decide +kernel

def upperInterval3 : List ℕ := [1251029597311, 1260321083864, 1270267297754, 1281663869368, 1294935548067, 1305705729674, 1318065864611, 1332880353438, 1346033809616, 1361692054424, 1376403077528, 1391771928250, 1408807350753, 1424666931384]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify3 : scanChain true (fast true) 1242079338349 upperInterval3 = true := by decide +kernel

def upperInterval4 : List ℕ := [1442060793110, 1461209026232, 1481010545828, 1501190612447, 1521445109156, 1542205127371, 1563317349607, 1585059413658, 1607559830154, 1631229425142, 1656968960285, 1685505133929, 1711012449587, 1739004129371]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify4 : scanChain true (fast true) 1424666931384 upperInterval4 = true := by decide +kernel

def upperInterval5 : List ℕ := [1770237589666, 1799473653619, 1833627667537, 1866425788129, 1903160130193, 1941776656466, 1982105092174, 2023752378147, 2067204446831, 2113803795895, 2162920535343, 2210487564857, 2259702602220, 2313805254857]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify5 : scanChain true (fast true) 1739004129371 upperInterval5 = true := by decide +kernel

def upperInterval6 : List ℕ := [2372786553213, 2433156311352, 2494803730162, 2563015765053, 2634934090056, 2710639657920, 2790517143928, 2875332626918, 2959526493977, 3048221486293, 3146418211051, 3246431419431, 3357783544310, 3473888968608]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify6 : scanChain true (fast true) 2313805254857 upperInterval6 = true := by decide +kernel

def upperInterval7 : List ℕ := [3594384983404, 3720447091260, 3853494778522, 3995856303885, 4151677513421, 4315680764312, 4495591614397, 4684318871150, 4883946135615, 5097992098635, 5332178509955, 5576068279859, 5840848219527, 6117170426015]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify7 : scanChain true (fast true) 3473888968608 upperInterval7 = true := by decide +kernel

def upperInterval8 : List ℕ := [6426733102548, 6755959428977, 7102720096283, 7479597395078, 7898642189020, 8350462873088, 8839733360699, 9371356816983, 9928636276949, 10553984374164, 11220656066918, 11942428800426, 12731893948600, 13596579391549]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify8 : scanChain true (fast true) 6117170426015 upperInterval8 = true := by decide +kernel

def upperInterval9 : List ℕ := [14567297071453, 15636082429977, 16801377349521, 18052475856634, 19469840185734, 21019329845187, 22734483153760, 24665524825180, 26781057426836, 29101567297555, 31676351123157, 34589380222274, 37829255129097, 41486964720607]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify9 : scanChain true (fast true) 13596579391549 upperInterval9 = true := by decide +kernel

def upperInterval10 : List ℕ := [45530640016501, 50187311090463, 55445844876134, 61365022215025, 68059913697223, 75614578790415, 84261114463434, 94077472928535, 105400518188663, 118170227070799, 133094361179080, 150390015140807, 170021353567601, 193011990293584]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify10 : scanChain true (fast true) 41486964720607 upperInterval10 = true := by decide +kernel

def upperInterval11 : List ℕ := [219444046681089, 250644986141810, 287104814125871, 329241969560875, 379397167259703, 437720378895049, 507912447782453, 590178661567646, 688935041984927, 806741069789707, 947465031564482, 1117097999016244, 1319176498566624, 1564713826839615]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify11 : scanChain true (fast true) 193011990293584 upperInterval11 = true := by decide +kernel

def upperInterval12 : List ℕ := [1863664179139319, 2229492298600617, 2671534740512672, 3212507176143914, 3888855698220794, 4716045434763482, 5752351353462894, 7026155560815531, 8632913398752780, 10643993806460829, 13182326261185341, 16387641379896034, 20445598715624285, 25653945772564048]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify12 : scanChain true (fast true) 1564713826839615 upperInterval12 = true := by decide +kernel

def upperInterval13 : List ℕ := [32341790253752232, 40991617277932500, 52185887940400064, 66603509276343597, 85437062923879300, 100000000000000000]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem upperVerify13 : scanChain true (fast true) 25653945772564048 upperInterval13 = true := by decide +kernel

def upperTail : List ℕ := upperInterval0 ++ upperInterval1 ++ upperInterval2 ++ upperInterval3 ++ upperInterval4 ++ upperInterval5 ++ upperInterval6 ++ upperInterval7 ++ upperInterval8 ++ upperInterval9 ++ upperInterval10 ++ upperInterval11 ++ upperInterval12 ++ upperInterval13

set_option maxRecDepth 6000 in
theorem upperVerified : scanChain true (fast true) (10^12) upperTail = true := by
  unfold upperTail
  refine scanChain_join _ _ _ upperInterval0 _ upperVerify0 ?_
  refine scanChain_join _ _ _ upperInterval1 _ upperVerify1 ?_
  refine scanChain_join _ _ _ upperInterval2 _ upperVerify2 ?_
  refine scanChain_join _ _ _ upperInterval3 _ upperVerify3 ?_
  refine scanChain_join _ _ _ upperInterval4 _ upperVerify4 ?_
  refine scanChain_join _ _ _ upperInterval5 _ upperVerify5 ?_
  refine scanChain_join _ _ _ upperInterval6 _ upperVerify6 ?_
  refine scanChain_join _ _ _ upperInterval7 _ upperVerify7 ?_
  refine scanChain_join _ _ _ upperInterval8 _ upperVerify8 ?_
  refine scanChain_join _ _ _ upperInterval9 _ upperVerify9 ?_
  refine scanChain_join _ _ _ upperInterval10 _ upperVerify10 ?_
  refine scanChain_join _ _ _ upperInterval11 _ upperVerify11 ?_
  refine scanChain_join _ _ _ upperInterval12 _ upperVerify12 ?_
  exact upperVerify13

theorem upperLast : lastCut (10^12) upperTail = 10^17 := by decide +kernel

theorem upperNonempty : upperTail ≠ [] := by decide +kernel

def lowerInterval0 : List ℕ := [1313561816265, 1712052455088, 2219141109520, 2854180893718, 3644512688969, 4632198260670, 5840324006687, 7327738138696, 9144900927386, 11344715553262, 13986769386622, 17184736568993, 21010468432539, 25543799798090]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowerVerify0 : scanChain false (fast false) 1000000000000 lowerInterval0 = true := by decide +kernel

def lowerInterval1 : List ℕ := [30865518542938, 37173317404302, 44547736317070, 53095134759946, 63076925434146, 74606377593637, 87975683245148, 103271785727471, 120922260736829, 141050650702349, 163658288025005, 189251379170260, 218518395275913, 251330371026732]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowerVerify1 : scanChain false (fast false) 25543799798090 lowerInterval1 = true := by decide +kernel

def lowerInterval2 : List ℕ := [288005427065588, 329374861347849, 374882399098762, 426110450881184, 482945112046469, 544808170849136, 613014859690376, 688958997283337, 771211619889096, 861504269110966, 961505788306987, 1068946151821379, 1186177068362772, 1312971338157792]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowerVerify2 : scanChain false (fast false) 251330371026732 lowerInterval2 = true := by decide +kernel

def lowerInterval3 : List ℕ := [1450972577523447, 1599752113322687, 1761108889681125, 1931962778959479, 2115548354196036, 2313696901145975, 2521207687928020, 2743667589091606, 2979599264823218, 3233560165053969, 3497829885344562, 3779981876289279, 4076698936345777, 4393977861696958]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowerVerify3 : scanChain false (fast false) 1312971338157792 lowerInterval3 = true := by decide +kernel

def lowerInterval4 : List ℕ := [4728907766258807, 5083532069137008, 5453306626106967, 5844538965843605, 6259802756108725, 6680799703319422, 7118408114468395, 7577929672791053, 8059768191266168, 8570728569196263, 9084701061826714, 9641753800711578, 10208585660101853, 10794423005319838]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowerVerify4 : scanChain false (fast false) 4393977861696958 lowerInterval4 = true := by decide +kernel

def lowerInterval5 : List ℕ := [11407282874145831, 12046850558592213, 12682798003503611, 13330459702085161, 13997000027304056, 14693047817394277, 15412996310030482, 16166506848071927, 16935455152468294, 17716656763367139, 18497350900871084, 19309015033621107, 20140179826686881, 20971446874156531]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowerVerify5 : scanChain false (fast false) 10794423005319838 lowerInterval5 = true := by decide +kernel

def lowerInterval6 : List ℕ := [21840994398009242, 22748798423634494, 23666228015852800, 24587672310938871, 25510935626468895, 26504627955222815, 27477899741706010, 28464140005573553, 29464084905987489, 30497151565448097, 31562069165866716, 32618028775978790, 33657999119759051, 34778328259279933]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowerVerify6 : scanChain false (fast false) 20971446874156531 lowerInterval6 = true := by decide +kernel

def lowerInterval7 : List ℕ := [35838890969030464, 36890480383862009, 37969573295494969, 39066721145445559, 40172638184323131, 41248765856347383, 42367158367310900, 43527549051840391, 44730800016933361, 45899567337946081, 47041057186776878, 48279510669012137, 49412746137969049, 50605089463090894]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowerVerify7 : scanChain false (fast false) 34778328259279933 lowerInterval7 = true := by decide +kernel

def lowerInterval8 : List ℕ := [51816945991990524, 52967121308671540, 54108108856206287, 55252001006432485, 56402196698846870, 57583006651600931, 58773071768012475, 59993610517252179, 61240350166618471, 62509658078204031, 63784039340678078, 64906641812521501, 66136215211911801, 67297572262117088]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowerVerify8 : scanChain false (fast false) 50605089463090894 lowerInterval8 = true := by decide +kernel

def lowerInterval9 : List ℕ := [68506753270159816, 69600919276808979, 70870267403072789, 71995786366646691, 73081401143768655, 74222146015410585, 75468564106915650, 76615327901824922, 77733025123669250, 78830005548046889, 79933422887212314, 81046367169148370, 82153890849847193, 83290398074159851]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowerVerify9 : scanChain false (fast false) 67297572262117088 lowerInterval9 = true := by decide +kernel

def lowerInterval10 : List ℕ := [84443661082744374, 85605781743087898, 86788702589028864, 87984985369606816, 89194476792567138, 90233458904967324, 91262360477221712, 92411544715055267, 93418234917757321, 94449922763111046, 95508336641251018, 96498061056029924, 97624862067087158, 98552343224420065]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowerVerify10 : scanChain false (fast false) 83290398074159851 lowerInterval10 = true := by decide +kernel

def lowerInterval11 : List ℕ := [100000000000000000]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowerVerify11 : scanChain false (fast false) 98552343224420065 lowerInterval11 = true := by decide +kernel

def lowerTail : List ℕ := lowerInterval0 ++ lowerInterval1 ++ lowerInterval2 ++ lowerInterval3 ++ lowerInterval4 ++ lowerInterval5 ++ lowerInterval6 ++ lowerInterval7 ++ lowerInterval8 ++ lowerInterval9 ++ lowerInterval10 ++ lowerInterval11

set_option maxRecDepth 6000 in
theorem lowerVerified : scanChain false (fast false) (10^12) lowerTail = true := by
  unfold lowerTail
  refine scanChain_join _ _ _ lowerInterval0 _ lowerVerify0 ?_
  refine scanChain_join _ _ _ lowerInterval1 _ lowerVerify1 ?_
  refine scanChain_join _ _ _ lowerInterval2 _ lowerVerify2 ?_
  refine scanChain_join _ _ _ lowerInterval3 _ lowerVerify3 ?_
  refine scanChain_join _ _ _ lowerInterval4 _ lowerVerify4 ?_
  refine scanChain_join _ _ _ lowerInterval5 _ lowerVerify5 ?_
  refine scanChain_join _ _ _ lowerInterval6 _ lowerVerify6 ?_
  refine scanChain_join _ _ _ lowerInterval7 _ lowerVerify7 ?_
  refine scanChain_join _ _ _ lowerInterval8 _ lowerVerify8 ?_
  refine scanChain_join _ _ _ lowerInterval9 _ lowerVerify9 ?_
  refine scanChain_join _ _ _ lowerInterval10 _ lowerVerify10 ?_
  exact lowerVerify11

theorem lowerLast : lastCut (10^12) lowerTail = 10^17 := by decide +kernel

theorem lowerNonempty : lowerTail ≠ [] := by decide +kernel

end A357741HopHigh

open A357741HopHigh in
theorem OMA.solution : OMA.R_oeis_a357741_R2_H4_R1.H3 := by
  intro x hxlo hxhi
  have hwU : x ≤ lastCut (10^12) upperTail := by rw [upperLast]; exact hxhi.le
  have hwL : x ≤ lastCut (10^12) lowerTail := by rw [lowerLast]; exact hxhi.le
  have hU := scanChain_sound true (10^12) upperTail upperVerified hxlo hwU hxhi.le upperNonempty
  have hL := scanChain_sound false (10^12) lowerTail lowerVerified hxlo hwL hxhi.le lowerNonempty
  change 7 * A357741Rank.rank (A357741HopHigh.upper x) < x at hU
  change A357741HopHigh.upper x < 11 * A357741Rank.rank x at hL
  exact ⟨hU,hL⟩

end
