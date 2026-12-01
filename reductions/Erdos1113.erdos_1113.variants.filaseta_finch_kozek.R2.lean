import FormalConjectures.ErdosProblems.«1113»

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
the binary repunit branch for exponents from 1 through 256, except 129, 177 and 193. -/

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

/-- Repeated squaring modulo N with a natural-number iteration count. -/
private def squares (N x : ℕ) : ℕ → ℕ
  | 0 => x%N
  | s+1 => (squares N x s)^2 % N

/-- Binary exponentiation for the exponent whose a digits are all ones. -/
private def ones (N w : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => (w*(ones N w a)^2) % N

private theorem squares_mod (N x s : ℕ) : squares N x s ≡ x^(2^s) [MOD N] := by
  induction s with
  | zero => simpa [squares] using Nat.mod_modEq x N
  | succ s ih =>
    rw [squares,pow_succ 2 s,pow_mul]
    exact (Nat.mod_modEq _ N).trans (ih.pow 2)

private theorem ones_mod (N w a : ℕ) : ones N w a ≡ w^(2^a-1) [MOD N] := by
  induction a with
  | zero => simp [ones,Nat.ModEq]
  | succ a ih =>
    have he : 2^(a+1)-1=1+(2^a-1)*2 := by rw [pow_succ]; have := Nat.two_pow_pos a; omega
    rw [ones,he,pow_add,pow_mul,pow_one]
    exact (Nat.mod_modEq _ N).trans ((ih.pow 2).mul_left _)

/-- A certificate needs only its two exponents and a Proth witness. The
kernel checks the single modular equality using bounded integer residues. -/
private theorem prime_of_certificate (a n w : ℕ) (ha : 0<a) (han : a≤n)
    (hc : let k := 2^a-1; let N := k*2^n+1; squares N (ones N w a) (n-1)=N-1) :
    ((2^a-1)*2^n+1).Prime := by
  let k := 2^a-1
  let N := k*2^n+1
  have heq : n-1+1=n := by omega
  have hmod := (squares_mod N (ones N w a) (n-1)).trans ((ones_mod N w a).pow (2^(n-1)))
  change squares N (ones N w a) (n-1)=N-1 at hc
  rw [← pow_mul,hc] at hmod
  have hN : 0<N := by dsimp [N]; omega
  have hsum := hmod.symm.add_right 1
  rw [Nat.sub_add_cancel hN] at hsum
  have hdiv : N ∣ w^(k*2^(n-1))+1 :=
    Nat.modEq_zero_iff_dvd.mp (hsum.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl N)))
  have hlt := Nat.pow_le_pow_right (by decide : 0<2) han
  have hk := Nat.one_lt_pow ha.ne' (by decide : 1<2)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have hminus : (w:ZMod N)^(k*2^(n-1)) = -1 := eq_neg_of_add_eq_zero_left (by simpa using hz)
  have hcert := prime_of_proth_zmod k (n-1) w (by dsimp [k]; omega)
    (by rw [heq]; dsimp [k]; omega) (by rw [heq]; exact hminus)
  simpa [k,heq] using hcert

/-- Entry a contains the exponent n and Proth witness w for 2^a-1.
Zero entries mark unused or unresolved indices. -/
private def witnesses : List (ℕ × ℕ) :=
  [(0,0), (0,0), (2,2), (4,3), (4,7), (8,3), (9,5), (12,3),
   (32,7), (264,3), (13,5), (14,3), (16,11), (20,3), (17,5), (28,3),
   (19,7), (864,3), (21,5), (30,3), (45,13), (116,3), (25,5), (24,3),
   (30,19), (288,3), (29,5), (40,3), (58,7), (144,3), (34,5), (70,3),
   (32,7), (3264,3), (37,5), (90,3), (37,11), (64,3), (81,5), (40,3),
   (51,19), (72,3), (53,5), (62,3), (65,7), (56,3), (96,11), (198,3),
   (66,11), (1392,3), (104,7), (58,3), (68,7), (156,3), (60,17), (346,3),
   (57,11), (528,3), (66,5), (314,3), (64,19), (192,3), (65,5), (72,3),
   (68,7), (384,3), (74,5), (90,3), (96,11), (200,3), (108,17), (90,3),
   (115,29), (80,3), (114,5), (76,3), (200,7), (180,3), (185,5), (192,3),
   (131,7), (4976,3), (116,7), (84,3), (98,11), (100,3), (108,17), (212,3),
   (132,19), (368,3), (200,43), (222,3), (114,13), (116,3), (98,5), (144,3),
   (108,41), (7552,3), (828,11), (122,3), (129,13), (264,3), (109,5), (150,3),
   (180,23), (2696,3), (184,7), (110,3), (120,23), (284,3), (138,5), (124,3),
   (126,11), (320,3), (210,5), (196,3), (269,7), (1500,3), (122,5), (120,3),
   (121,19), (784,3), (188,7), (212,3), (270,29), (3684,3), (158,5), (144,3),
   (213,11), (0,0), (193,5), (548,3), (256,11), (800,3), (392,7), (138,3),
   (139,7), (152,3), (142,5), (362,3), (201,13), (308,3), (174,5), (212,3),
   (578,11), (9968,3), (153,5), (242,3), (166,7), (708,3), (190,5), (242,3),
   (242,7), (5136,3), (164,7), (252,3), (164,11), (164,3), (180,17), (208,3),
   (166,7), (960,3), (173,5), (314,3), (962,7), (224,3), (197,5), (374,3),
   (233,11), (672,3), (369,5), (334,3), (298,7), (284,3), (312,11), (622,3),
   (177,11), (0,0), (182,5), (248,3), (208,23), (240,3), (390,5), (184,3),
   (212,7), (3464,3), (244,11), (198,3), (273,11), (284,3), (224,7), (320,3),
   (251,11), (0,0), (1424,7), (200,3), (273,11), (252,3), (230,5), (218,3),
   (204,19), (528,3), (242,5), (294,3), (305,11), (248,3), (270,5), (220,3),
   (263,7), (1824,3), (286,5), (282,3), (228,11), (356,3), (220,7), (240,3),
   (244,11), (240,3), (468,11), (282,3), (237,13), (1188,3), (230,5), (234,3),
   (288,11), (2720,3), (230,5), (432,3), (229,11), (2512,3), (270,5), (292,3),
   (300,29), (2960,3), (332,11), (310,3), (246,11), (440,3), (269,5), (414,3),
   (304,19), (816,3), (248,7), (404,3), (284,7), (1128,3), (296,11), (338,3),
   (401,7), (368,3), (256,7), (5330,3), (352,11), (300,3), (1098,5), (268,3),
   (270,37)]

private def passes (a : ℕ) : Bool :=
  let c := (witnesses[a]?).getD (0,0)
  let k := 2^a-1
  let N := k*2^c.1+1
  decide (0<a ∧ a≤c.1 ∧ squares N (ones N c.2 a) (c.1-1)=N-1)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
private theorem witnesses_checked : ∀ a : Fin 257,
    a.val≤1 ∨ a.val=129 ∨ a.val=177 ∨ a.val=193 ∨ passes a.val=true := by decide +kernel

private theorem small_repunits (a : ℕ) (ha : 0<a) (hb : a≤256)
    (known : ¬ (a=129 ∨ a=177 ∨ a=193)) : ∃ n : ℕ, ((2^a-1)*2^n+1).Prime := by
  by_cases hone : a=1
  · subst a
    exact ⟨0,by decide⟩
  have hc := witnesses_checked ⟨a,by omega⟩
  change a≤1 ∨ a=129 ∨ a=177 ∨ a=193 ∨ passes a=true at hc
  have hn : ¬ a≤1 := by omega
  have hp : passes a=true := by tauto
  simp only [passes,decide_eq_true_eq] at hp
  exact ⟨_,prime_of_certificate a _ _ hp.1 hp.2.1 hp.2.2⟩

/-- Prime existence for the remaining binary repunit multipliers. -/
def H1 : Prop := ∀ a : ℕ, (a=129 ∨ a=177 ∨ a=193 ∨ 256<a) →
    ∃ n : ℕ, ((2^a-1)*2^n+1).Prime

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
      by_cases pending : a=129 ∨ a=177 ∨ a=193 ∨ 256<a
      · exact h₁ a pending
      · exact small_repunits a ha0 (by omega) (by tauto)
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
