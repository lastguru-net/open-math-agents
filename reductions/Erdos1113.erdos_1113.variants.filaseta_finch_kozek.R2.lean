import FormalConjectures.ErdosProblems.«1113»
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ReduceModChar

/-! Credit: @lastguru-net.

For a period m, test each exponent r against M = 2^m - 1. A common
factor greater than one persists in its entire residue class modulo m.
A residue with gcd one is called a gap here. If every period has a gap
in a uniformly bounded initial interval, then k+1 is a power of two.
Indeed every positive-exponent term is odd. Together with an odd divisor
of k+1, the odd numbers from any fixed initial interval all divide a
single Mersenne number. That period blocks the whole interval.

Every finite set of primes misses some term for a binary repunit
multiplier (Bispels et al., Integers 26 (2026), A12, Theorem 3.2). The other
branch asks for a prime when each period has a gap and a period can
block any prescribed initial interval. Explicit Proth certificates settle
the binary repunit branch for each exponent from 1 through 128. -/

namespace OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2

private theorem scale_mod (q c x y : Nat) (h : x % q = y % q) :
    c * x % q = c * y % q := by
  calc
    _ = (c % q * (x % q)) % q := Nat.mul_mod ..
    _ = (c % q * (y % q)) % q := by rw [h]
    _ = _ := (Nat.mul_mod ..).symm

private theorem cancel_double (q t x y : Nat) (hq : q = 2 * t + 1)
    (h : 2 * x % q = 2 * y % q) : x % q = y % q := by
  have inv : (t + 1) * 2 = q + 1 := by omega
  have hh := scale_mod q (t + 1) _ _ h
  simpa only [← Nat.mul_assoc, inv, Nat.add_mul, Nat.one_mul, Nat.mul_add_mod] using hh

private theorem cancel_power (q t j x y : Nat) (hq : q = 2 * t + 1)
    (h : 2 ^ j * x % q = 2 ^ j * y % q) : x % q = y % q := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    apply ih
    apply cancel_double q t _ _ hq
    simpa only [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc] using h

/-- Some positive power of two returns to one modulo any positive odd modulus. -/
theorem period_two (t : Nat) : ∃ d : Nat, 0 < d ∧ 2 ^ d % (2 * t + 1) = 1 % (2 * t + 1) := by
  let q := 2 * t + 1
  let xs := (List.range (q + 1)).map (fun i => 2 ^ i % q)
  have sub : xs ⊆ List.range q := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt _ (by dsimp [q]; omega))
  apply Classical.byContradiction
  intro no
  have distinct : xs.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [xs, List.getElem_map, List.getElem_range]
    intro heq
    apply no
    refine ⟨j - i, by omega, ?_⟩
    apply cancel_power q t i _ _ rfl
    rw [← Nat.pow_add, Nat.mul_one, show i + (j - i) = j by omega]
    exact heq.symm
  have hlen := distinct.length_le_of_subset sub
  simp only [xs, List.length_map, List.length_range] at hlen
  omega

private theorem odd_common_multiple (b : Nat) :
    ∃ t, ∀ i ≤ b, 2 * i + 1 ∣ 2 * t + 1 := by
  induction b with
  | zero =>
    refine ⟨0, ?_⟩
    intro i hi
    have : i = 0 := by omega
    simp [this]
  | succ b ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨2 * t * (b + 1) + t + (b + 1), ?_⟩
    rw [show 2 * (2 * t * (b + 1) + t + (b + 1)) + 1 = (2 * t + 1) * (2 * (b + 1) + 1) by grind]
    intro i hi
    by_cases h : i ≤ b
    · exact Nat.dvd_trans (ht i h) (Nat.dvd_mul_right ..)
    · have : i = b + 1 := by omega
      exact this ▸ Nat.dvd_mul_left ..

private theorem pow_remainder_one (b e q : Nat) (hq : 1 < q) (hb : b % q = 1) :
    b ^ e % q = 1 := by rw [Nat.pow_mod, hb, Nat.one_pow, Nat.mod_eq_of_lt hq]

private theorem residue_period (k r m j d : Nat) (hd : 1 < d) (h : d ∣ 2 ^ m - 1) :
    (k * 2 ^ (r + m * j) + 1) % d = (k * 2 ^ r + 1) % d := by
  have hx : 2 ^ m = (2 ^ m - 1) + 1 := by have := Nat.one_le_two_pow (n := m); omega
  have hper : 2 ^ m % d = 1 := by
    calc
      _ = ((2 ^ m - 1) + 1) % d := congrArg (· % d) hx
      _ = 1 := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.zero_add,
        Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd]
  rw [Nat.pow_add, Nat.pow_mul, ← Nat.mul_assoc]
  have hpow : (2 ^ m) ^ j % d = 1 % d := by rw [pow_remainder_one _ _ _ hd hper, Nat.mod_eq_of_lt hd]
  simpa only [Nat.mul_one] using Nat.add_mod_eq_add_mod_right 1 (scale_mod d (k * 2 ^ r) _ _ hpow)

private theorem two_power_or_odd_divisor (a : Nat) (ha : 0 < a) :
    (∃ e : Nat, a = 2 ^ e) ∨ ∃ t : Nat, 0 < t ∧ 2 * t + 1 ∣ a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : a % 2 = 0
    · have hlt : a / 2 < a := Nat.div_lt_self ha (by decide)
      have hd : a = 2 * (a / 2) := by omega
      obtain ⟨e, he⟩ | ⟨t, ht, hdiv⟩ := ih (a / 2) hlt (by omega)
      · exact Or.inl ⟨e + 1, by rw [Nat.pow_succ, Nat.mul_comm, ← he, ← hd]⟩
      · exact Or.inr ⟨t, ht, Nat.dvd_trans hdiv ⟨2, by rw [Nat.mul_comm (a / 2)]; exact hd⟩⟩
    · by_cases hone : a = 1
      · exact Or.inl ⟨0, by simpa using hone⟩
      · have ho : a = 2 * (a / 2) + 1 := by omega
        exact Or.inr ⟨a / 2, by omega, by simpa only [← ho] using Nat.dvd_refl a⟩

private theorem odd_multiple_in_mersenne (b : Nat) :
    ∃ m : Nat, 0 < m ∧ ∀ t ≤ b, 2 * t + 1 ∣ 2 ^ m - 1 := by
  obtain ⟨u, hu⟩ := odd_common_multiple (b + 1)
  let q := 2 * u + 1
  have hq : 1 < q := by
    have hh := Nat.le_of_dvd (by dsimp [q]; omega : 0 < q) (hu 1 (by omega))
    omega
  obtain ⟨m, hm, hmod⟩ := period_two u
  change 2 ^ m % q = 1 % q at hmod
  rw [Nat.mod_eq_of_lt hq] at hmod
  have hqM : q ∣ 2 ^ m - 1 := by
    exact ⟨2 ^ m / q, by have := Nat.div_add_mod (2 ^ m) q; omega⟩
  exact ⟨m, hm, fun t ht => Nat.dvd_trans (hu t (by omega)) hqM⟩

theorem bounded_gaps_force_mersenne (k : Nat) (hk : 0 < k)
    (hb : ∃ B : Nat, ∀ m : Nat, 0 < m → ∃ r ≤ B, Nat.Coprime (k * 2 ^ r + 1) (2 ^ m - 1)) :
    ∃ a : Nat, k + 1 = 2 ^ a := by
  obtain ⟨B, hgap⟩ := hb
  obtain power | ⟨t, ht, hdiv⟩ := two_power_or_odd_divisor (k + 1) (by omega)
  · exact power
  let L := k * 2 ^ B + 1
  obtain ⟨m, hm, hM⟩ := odd_multiple_in_mersenne (L + t)
  obtain ⟨r, hr, hcop⟩ := hgap m hm
  suffices ∃ d : Nat, 1 < d ∧ d ∣ k * 2 ^ r + 1 ∧ d ∣ 2 ^ m - 1 by
    obtain ⟨d, hd, h0, h1⟩ := this
    have hh := Nat.dvd_gcd h0 h1
    rw [hcop.gcd_eq_one] at hh
    have := Nat.eq_one_of_dvd_one hh
    omega
  by_cases hzero : r = 0
  · exact ⟨2 * t + 1, by omega, by simpa [hzero] using hdiv, hM t (by omega)⟩
  · let d := k * 2 ^ r + 1
    have hpar : d % 2 = 1 := by
      dsimp [d]
      simp [Nat.add_mod, Nat.mul_mod, Nat.two_pow_mod_two_eq_zero.mpr (Nat.pos_of_ne_zero hzero)]
    have hle : d ≤ L := Nat.add_le_add_right (Nat.mul_le_mul_left k
      (Nat.pow_le_pow_right (by decide) hr)) 1
    have hd : 1 < d := by dsimp [d]; have := Nat.mul_pos hk (Nat.two_pow_pos r); omega
    refine ⟨d, hd, Nat.dvd_refl _, ?_⟩
    simpa only [show 2 * (d / 2) + 1 = d by omega] using hM (d / 2) (by omega)

theorem cover_of_period (k m : ℕ) (hm : 0 < m)
    (htest : ∀ r < m, 1 < Nat.gcd (k * 2 ^ r + 1) (2 ^ m - 1)) :
    Erdos1113.HasFinitePrimeCoveringSet k := by
  let M := 2 ^ m - 1
  refine ⟨(Finset.range (M + 1)).filter Nat.Prime, fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
  intro n
  let r := n % m
  let d := Nat.gcd (k * 2 ^ r + 1) M
  have hd : 1 < d := htest r (Nat.mod_lt n hm)
  have hdM : d ∣ M := Nat.gcd_dvd_right ..
  have hM : 0 < M := by
    have := Nat.one_lt_pow (Nat.ne_of_gt hm) (by decide : 1 < 2)
    dsimp [M]
    omega
  have hp := Nat.minFac_prime (by omega : d ≠ 1)
  have hpM : d.minFac ≤ M := Nat.le_trans (Nat.minFac_le (by omega)) (Nat.le_of_dvd hM hdM)
  refine ⟨d.minFac, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩,
    Nat.dvd_trans (Nat.minFac_dvd d) (Nat.dvd_of_mod_eq_zero ?_)⟩
  have hper := residue_period k r m (n / m) d hd hdM
  rw [show r + m * (n / m) = n from Nat.mod_add_div n m] at hper
  exact hper.trans (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left ..))

/-- Proth's test in the finite monoid modulo the least prime divisor. -/
private theorem prime_of_proth_zmod (k s a : ℕ) (hk : 0 < k) (hlt : k < 2 ^ (s + 1))
    (h : (a : ZMod (k * 2 ^ (s+1) + 1)) ^ (k * 2 ^ s) = -1) :
    (k * 2 ^ (s + 1) + 1).Prime := by
  let N := k * 2 ^ (s+1) + 1
  let p := N.minFac
  have hN : 1 < N := Nat.lt_add_of_pos_left (Nat.mul_pos hk (Nat.two_pow_pos _))
  have hp := Nat.minFac_prime (by omega : N ≠ 1)
  have hpd : p ∣ N := Nat.minFac_dvd N
  have hpgt : 2 < p := by
    have h2 := hp.two_le
    change 2 ≤ p at h2
    have hodd : N % 2 = 1 := by
      change (k * 2 ^ (s+1) + 1) % 2 = 1
      rw [Nat.add_mod, Nat.mul_mod, Nat.two_pow_mod_two_eq_zero.mpr (Nat.succ_pos s)]
      simp
    exact Nat.lt_of_le_of_ne h2 (fun heq => by
      have := Nat.mod_eq_zero_of_dvd (heq ▸ hpd : 2 ∣ N)
      omega)
  let : NeZero p := ⟨by omega⟩
  let z : ZMod p := (a : ZMod p) ^ k
  have hminus : z ^ 2 ^ s = -1 := by
    have hh := congrArg (ZMod.castHom hpd (ZMod p)) h
    simpa only [map_pow, map_natCast, map_neg, map_one, pow_mul, z] using hh
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro heq
    have hz : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := (one_add_one_eq_two).symm
        _ = -1 + 1 := congrArg (· + 1) heq.symm
        _ = 0 := neg_add_cancel 1
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz))
    omega
  have horder : orderOf z = 2 ^ (s+1) := by
    apply orderOf_eq_prime_pow (hminus ▸ hne)
    rw [pow_succ 2, pow_mul, hminus]; simp
  have hsize := orderOf_le_card_univ (x := z)
  rw [horder, ZMod.card] at hsize
  by_contra hcomp
  have hsq := Nat.minFac_sq_le_self (Nat.lt_trans (by decide) hN) hcomp
  change p ^ 2 ≤ N at hsq
  have ht := Nat.mul_le_mul_right (2 ^ (s+1)) (Nat.succ_le_of_lt hlt)
  have htwo := Nat.one_lt_pow (Nat.succ_ne_zero s) (by decide : 1 < 2)
  have hbound := Nat.pow_le_pow_left hsize 2
  rw [Nat.succ_mul] at ht
  rw [Nat.pow_two] at hbound
  dsimp [N] at hsq
  omega

private theorem repunit_prime_of_check (a s w m e : ℕ) (ha : 0 < a) (hn : a ≤ s+1)
    (hm : m = (2^a - 1) * 2^(s+1) + 1) (he : e = (2^a - 1) * 2^s)
    (h : (w : ZMod m)^e = -1) :
    ((2 ^ a - 1) * 2 ^ (s+1) + 1).Prime := by
  subst m; subst e
  have ha2 := Nat.one_lt_pow ha.ne' (by decide : 1 < 2)
  have hn2 := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  exact prime_of_proth_zmod _ s w (by omega) (by omega) h

/-- Write the exponent minus one as 128*q+r. This keeps the individual
powers small enough for Mathlib to evaluate the certificate. -/
private theorem repunit_prime_of_blocks (a q r w : ℕ) (ha : 0 < a) (hn : a ≤ 128*q+r+1)
    (h : (w : ZMod ((2^a-1) * ((2^q)^128 * 2^r) * 2 + 1)) ^
      ((2^a-1) * ((2^q)^128 * 2^r)) = -1) :
    ((2^a-1) * 2^(128*q+r+1) + 1).Prime := by
  apply repunit_prime_of_check a (128*q+r) w _ _ ha hn _ _ h
  · rw [← pow_mul, Nat.mul_comm q 128, pow_succ 2, pow_add, Nat.mul_assoc]
  · rw [← pow_mul, Nat.mul_comm q 128, pow_add]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem small_repunits (a : ℕ) (ha : 0 < a) (hb : a ≤ 128) :
    ∃ n : ℕ, ((2 ^ a - 1) * 2 ^ n + 1).Prime := by
  interval_cases a
  · exact ⟨0, by decide⟩
  · exact ⟨2, repunit_prime_of_blocks 2 0 1 2 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨4, repunit_prime_of_blocks 3 0 3 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨4, repunit_prime_of_blocks 4 0 3 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨8, repunit_prime_of_blocks 5 0 7 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨9, repunit_prime_of_blocks 6 0 8 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨12, repunit_prime_of_blocks 7 0 11 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨32, repunit_prime_of_blocks 8 0 31 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨264, repunit_prime_of_blocks 9 2 7 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨13, repunit_prime_of_blocks 10 0 12 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨14, repunit_prime_of_blocks 11 0 13 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨16, repunit_prime_of_blocks 12 0 15 11 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨20, repunit_prime_of_blocks 13 0 19 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨17, repunit_prime_of_blocks 14 0 16 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨28, repunit_prime_of_blocks 15 0 27 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨19, repunit_prime_of_blocks 16 0 18 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨864, repunit_prime_of_blocks 17 6 95 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨21, repunit_prime_of_blocks 18 0 20 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨30, repunit_prime_of_blocks 19 0 29 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨45, repunit_prime_of_blocks 20 0 44 13 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨116, repunit_prime_of_blocks 21 0 115 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨25, repunit_prime_of_blocks 22 0 24 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨24, repunit_prime_of_blocks 23 0 23 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨30, repunit_prime_of_blocks 24 0 29 19 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨288, repunit_prime_of_blocks 25 2 31 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨29, repunit_prime_of_blocks 26 0 28 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨40, repunit_prime_of_blocks 27 0 39 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨58, repunit_prime_of_blocks 28 0 57 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨144, repunit_prime_of_blocks 29 1 15 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨34, repunit_prime_of_blocks 30 0 33 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨70, repunit_prime_of_blocks 31 0 69 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨32, repunit_prime_of_blocks 32 0 31 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨3264, repunit_prime_of_blocks 33 25 63 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨37, repunit_prime_of_blocks 34 0 36 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨90, repunit_prime_of_blocks 35 0 89 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨37, repunit_prime_of_blocks 36 0 36 11 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨64, repunit_prime_of_blocks 37 0 63 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨81, repunit_prime_of_blocks 38 0 80 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨40, repunit_prime_of_blocks 39 0 39 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨51, repunit_prime_of_blocks 40 0 50 19 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨72, repunit_prime_of_blocks 41 0 71 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨53, repunit_prime_of_blocks 42 0 52 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨62, repunit_prime_of_blocks 43 0 61 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨65, repunit_prime_of_blocks 44 0 64 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨56, repunit_prime_of_blocks 45 0 55 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨96, repunit_prime_of_blocks 46 0 95 11 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨198, repunit_prime_of_blocks 47 1 69 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨66, repunit_prime_of_blocks 48 0 65 11 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨1392, repunit_prime_of_blocks 49 10 111 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨104, repunit_prime_of_blocks 50 0 103 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨58, repunit_prime_of_blocks 51 0 57 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨68, repunit_prime_of_blocks 52 0 67 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨156, repunit_prime_of_blocks 53 1 27 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨60, repunit_prime_of_blocks 54 0 59 17 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨346, repunit_prime_of_blocks 55 2 89 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨57, repunit_prime_of_blocks 56 0 56 11 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨528, repunit_prime_of_blocks 57 4 15 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨66, repunit_prime_of_blocks 58 0 65 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨314, repunit_prime_of_blocks 59 2 57 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨64, repunit_prime_of_blocks 60 0 63 19 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨192, repunit_prime_of_blocks 61 1 63 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨65, repunit_prime_of_blocks 62 0 64 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨72, repunit_prime_of_blocks 63 0 71 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨68, repunit_prime_of_blocks 64 0 67 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨384, repunit_prime_of_blocks 65 2 127 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨74, repunit_prime_of_blocks 66 0 73 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨90, repunit_prime_of_blocks 67 0 89 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨96, repunit_prime_of_blocks 68 0 95 11 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨200, repunit_prime_of_blocks 69 1 71 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨108, repunit_prime_of_blocks 70 0 107 17 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨90, repunit_prime_of_blocks 71 0 89 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨115, repunit_prime_of_blocks 72 0 114 29 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨80, repunit_prime_of_blocks 73 0 79 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨114, repunit_prime_of_blocks 74 0 113 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨76, repunit_prime_of_blocks 75 0 75 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨200, repunit_prime_of_blocks 76 1 71 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨180, repunit_prime_of_blocks 77 1 51 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨185, repunit_prime_of_blocks 78 1 56 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨192, repunit_prime_of_blocks 79 1 63 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨131, repunit_prime_of_blocks 80 1 2 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨4976, repunit_prime_of_blocks 81 38 111 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨116, repunit_prime_of_blocks 82 0 115 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨84, repunit_prime_of_blocks 83 0 83 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨98, repunit_prime_of_blocks 84 0 97 11 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨100, repunit_prime_of_blocks 85 0 99 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨108, repunit_prime_of_blocks 86 0 107 17 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨212, repunit_prime_of_blocks 87 1 83 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨132, repunit_prime_of_blocks 88 1 3 19 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨368, repunit_prime_of_blocks 89 2 111 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨200, repunit_prime_of_blocks 90 1 71 43 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨222, repunit_prime_of_blocks 91 1 93 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨114, repunit_prime_of_blocks 92 0 113 13 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨116, repunit_prime_of_blocks 93 0 115 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨98, repunit_prime_of_blocks 94 0 97 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨144, repunit_prime_of_blocks 95 1 15 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨108, repunit_prime_of_blocks 96 0 107 41 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨7552, repunit_prime_of_blocks 97 58 127 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨828, repunit_prime_of_blocks 98 6 59 11 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨122, repunit_prime_of_blocks 99 0 121 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨129, repunit_prime_of_blocks 100 1 0 13 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨264, repunit_prime_of_blocks 101 2 7 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨109, repunit_prime_of_blocks 102 0 108 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨150, repunit_prime_of_blocks 103 1 21 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨180, repunit_prime_of_blocks 104 1 51 23 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨2696, repunit_prime_of_blocks 105 21 7 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨184, repunit_prime_of_blocks 106 1 55 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨110, repunit_prime_of_blocks 107 0 109 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨120, repunit_prime_of_blocks 108 0 119 23 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨284, repunit_prime_of_blocks 109 2 27 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨138, repunit_prime_of_blocks 110 1 9 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨124, repunit_prime_of_blocks 111 0 123 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨126, repunit_prime_of_blocks 112 0 125 11 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨320, repunit_prime_of_blocks 113 2 63 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨210, repunit_prime_of_blocks 114 1 81 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨196, repunit_prime_of_blocks 115 1 67 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨269, repunit_prime_of_blocks 116 2 12 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨1500, repunit_prime_of_blocks 117 11 91 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨122, repunit_prime_of_blocks 118 0 121 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨120, repunit_prime_of_blocks 119 0 119 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨121, repunit_prime_of_blocks 120 0 120 19 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨784, repunit_prime_of_blocks 121 6 15 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨188, repunit_prime_of_blocks 122 1 59 7 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨212, repunit_prime_of_blocks 123 1 83 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨270, repunit_prime_of_blocks 124 2 13 29 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨3684, repunit_prime_of_blocks 125 28 99 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨158, repunit_prime_of_blocks 126 1 29 5 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨144, repunit_prime_of_blocks 127 1 15 3 (by decide) (by decide) (by reduce_mod_char)⟩
  · exact ⟨213, repunit_prime_of_blocks 128 1 84 11 (by decide) (by decide) (by reduce_mod_char)⟩

/-- Prime existence for binary repunit multipliers beyond the verified range. -/
def H1 : Prop := ∀ a : ℕ, 128 < a → ∃ n : ℕ, ((2 ^ a - 1) * 2 ^ n + 1).Prime

/-- Prime existence when every period has a gap and the first gap can
occur beyond any given bound. -/
def H2 : Prop := ∀ k : ℕ, ¬ 2 ∣ k → ¬ k.IsPerfectPower →
    (∀ m : ℕ, 0 < m → ∃ r < m, Nat.Coprime (k * 2 ^ r + 1) (2 ^ m - 1)) →
    (∀ B : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ r ≤ B, ¬ Nat.Coprime (k * 2 ^ r + 1) (2 ^ m - 1)) →
    ∃ n : ℕ, (k * 2 ^ n + 1).Prime

theorem main : H1 → H2 → type_of% @Erdos1113.erdos_1113.variants.filaseta_finch_kozek := by
  intro h₁ h₂ k hk
  by_cases power : k.IsPerfectPower
  · exact Or.inl power
  apply Or.inr
  apply Classical.byContradiction
  intro nocover
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact hk.1 (Nat.dvd_zero 2)
  have gap : ∀ m : ℕ, 0 < m → ∃ r < m, Nat.Coprime (k * 2 ^ r + 1) (2 ^ m - 1) := by
    intro m hm
    apply Classical.byContradiction
    intro misses
    apply nocover (cover_of_period k m hm ?_)
    intro r hr
    have hbad : Nat.gcd (k * 2 ^ r + 1) (2 ^ m - 1) ≠ 1 := fun h => misses ⟨r, hr, h⟩
    have hpos := Nat.gcd_pos_of_pos_left (2 ^ m - 1) (by omega : 0 < k * 2 ^ r + 1)
    omega
  by_cases bounded : ∃ B : ℕ, ∀ m : ℕ, 0 < m → ∃ r ≤ B, Nat.Coprime (k * 2 ^ r + 1) (2 ^ m - 1)
  · obtain ⟨a, ha⟩ := bounded_gaps_force_mersenne k hkpos bounded
    have ha0 : 0 < a := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      simp only [Nat.pow_zero] at ha
      omega
    obtain ⟨n, hp⟩ : ∃ n : ℕ, ((2 ^ a - 1) * 2 ^ n + 1).Prime := by
      by_cases hlarge : 128 < a
      · exact h₁ a hlarge
      · exact small_repunits a ha0 (Nat.le_of_not_gt hlarge)
    rw [show 2 ^ a - 1 = k by omega] at hp
    exact (hk.2 n).2 hp
  · obtain ⟨n, hp⟩ := h₂ k hk.1 power gap (by
      intro B
      apply Classical.byContradiction
      intro no
      apply bounded
      refine ⟨B, fun m hm => ?_⟩
      apply Classical.byContradiction
      intro misses
      exact no ⟨m, hm, fun r hr h => misses ⟨r, hr, h⟩⟩)
    exact (hk.2 n).2 hp

end OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2
