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
the binary repunit branch for 504 of the first 512 positive repunit lengths
using exponents at most 32624. The exceptions are listed in H1.
Every odd multiplier below 4847 also has a certified prime term. -/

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

/-- Proth's criterion applied to a checked residue of w^k, followed by
n-1 squarings. The initial residue may be computed by any valid method. -/
private theorem prime_of_checked_residue (k n w x : ℕ) (hk : 0<k) (hn : 0<n)
    (hlt : k<2^n) (hx : x ≡ w^k [MOD k*2^n+1])
    (hc : squares (k*2^n+1) x (n-1) = k*2^n) : (k*2^n+1).Prime := by
  let N := k*2^n+1
  have heq : n-1+1=n := by omega
  have hmod := (squares_mod N x (n-1)).trans (hx.pow (2^(n-1)))
  change squares N x (n-1)=k*2^n at hc
  rw [←pow_mul,hc] at hmod
  have hsum := hmod.symm.add_right 1
  have hd : N ∣ w^(k*2^(n-1))+1 :=
    Nat.modEq_zero_iff_dvd.mp (hsum.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl N)))
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hminus : (w:ZMod N)^(k*2^(n-1)) = -1 := eq_neg_of_add_eq_zero_left (by simpa using hz)
  have hc' := prime_of_proth_zmod k (n-1) w hk (by rw [heq]; exact hlt) (by rw [heq]; exact hminus)
  simpa only [heq] using hc'

/-- For a repunit coefficient, use its binary expansion to compute w^k. -/
private theorem prime_of_certificate (a n w : ℕ) (ha : 0<a) (han : a≤n)
    (hc : let k := 2^a-1; let N := k*2^n+1; squares N (ones N w a) (n-1)=N-1) :
    ((2^a-1)*2^n+1).Prime := by
  have hlarge := Nat.one_lt_pow ha.ne' (by decide : 1<2)
  have hbound := Nat.pow_le_pow_right (by decide : 0<2) han
  exact prime_of_checked_residue (2^a-1) n w _ (by omega) (by omega) (by omega)
    (ones_mod _ w a) hc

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
   (270,37),
   (0,0), (286,5), (330,3), (482,7), (1832,3), (446,5), (384,3), (277,11),
   (5376,3), (284,7), (1344,3), (273,11), (680,3), (273,5), (274,3), (282,11),
   (2400,3), (708,11), (434,3), (344,11), (304,3), (813,5), (588,3), (310,7),
   (2912,3), (344,19), (876,3), (485,7), (1196,3), (306,5), (302,3), (297,31),
   (14528,3), (378,5), (340,3), (338,7), (432,3), (430,5), (552,3), (368,7),
   (7704,3), (342,5), (320,3), (360,23), (400,3), (408,11), (1136,3), (527,7),
   (1040,3), (536,11), (418,3), (372,17), (1472,3), (321,5), (416,3), (322,11),
   (640,3), (825,5), (322,3), (474,11), (548,3), (321,5), (384,3), (450,13),
   (1664,3), (332,7), (762,3), (437,11), (736,3), (560,7), (504,3), (419,7),
   (6872,3), (360,47), (426,3), (846,11), (476,3), (440,7), (756,3), (535,19),
   (1008,3), (368,7), (468,3), (520,7), (584,3), (350,5), (532,3), (462,11),
   (3144,3), (401,5), (2660,3), (413,11), (788,3), (540,17), (380,3), (392,7),
   (0,0), (382,5), (448,3), (3104,7), (1104,3), (492,17), (420,3), (455,23),
   (1368,3), (576,11), (392,3), (369,13), (476,3), (580,13), (838,3), (1773,11),
   (480,3), (450,5), (374,3), (612,11), (464,3), (672,11), (580,3), (505,7),
   (1584,3), (1260,59), (1060,3), (438,13), (1632,3), (409,5), (1304,3), (410,19),
   (0,0), (669,5), (582,3), (432,23), (5544,3), (400,13), (978,3), (599,7),
   (32624,3), (528,11), (762,3), (417,11), (2460,3), (441,5), (520,3), (432,29),
   (528,3), (418,5), (714,3), (717,11), (4004,3), (413,5), (7560,3), (430,19),
   (672,3), (653,5), (684,3), (482,7), (792,3), (504,11), (504,3), (606,11),
   (608,3), (485,5), (800,3), (432,53), (716,3), (1080,23), (1142,3), (439,7),
   (2328,3), (541,5), (952,3), (561,13), (5108,3), (524,7), (698,3), (610,29),
   (8224,3), (1104,11), (506,3), (444,11), (1224,3), (452,17), (480,3), (983,7),
   (552,3), (450,5), (2112,3), (742,11), (2488,3), (920,7), (464,3), (592,7),
   (0,0), (594,5), (470,3), (570,13), (516,3), (572,7), (980,3), (459,19),
   (512,3), (825,5), (704,3), (582,19), (2844,3), (509,5), (580,3), (1425,11),
   (27104,3), (748,7), (554,3), (513,11), (1164,3), (1172,7), (980,3), (503,7),
   (12696,3), (608,11), (604,3), (681,11), (612,3), (640,7), (678,3), (608,23),
   (0,0), (1458,5), (520,3), (512,7), (2220,3), (505,5), (542,3), (513,11),
   (9912,3), (554,5), (842,3), (534,19), (1260,3), (1325,5), (680,3), (503,7),
   (18960,3), (877,5), (774,3), (974,7), (660,3), (525,5), (804,3), (977,11),
   (896,3), (1494,5), (1494,3), (972,17), (7844,3), (1160,23), (880,3), (566,7)]

private def passes (a : ℕ) : Bool :=
  let c := (witnesses[a]?).getD (0,0)
  let k := 2^a-1
  let N := k*2^c.1+1
  decide (0<a ∧ a≤c.1 ∧ c.1≤32624 ∧ squares N (ones N c.2 a) (c.1-1)=N-1)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
private theorem witnesses_checked : ∀ a : Fin 513,
    a.val≤1 ∨ a.val∈([129, 177, 193, 257, 353, 385, 449, 481] : List ℕ) ∨ passes a.val=true := by decide +kernel

/-- A prime witness occurs by exponent 32624 for each certified length through 512. -/
theorem certified_repunit_witness (a : ℕ) (ha : 0<a) (hb : a≤512)
    (known : a∉([129, 177, 193, 257, 353, 385, 449, 481] : List ℕ)) : ∃ n ≤ 32624, ((2^a-1)*2^n+1).Prime := by
  by_cases hone : a=1
  · subst a
    exact ⟨0,by decide,by decide⟩
  have hc := witnesses_checked ⟨a,by omega⟩
  change a≤1 ∨ a∈([129, 177, 193, 257, 353, 385, 449, 481] : List ℕ) ∨ passes a=true at hc
  have hn : ¬ a≤1 := by omega
  have hp : passes a=true := by tauto
  simp only [passes,decide_eq_true_eq] at hp
  exact ⟨_,hp.2.2.1,prime_of_certificate a _ _ hp.1 hp.2.1 hp.2.2.2⟩

/-- Exponents for k=2*j+1 below 4847, taken from OEIS A040076.
Each entry is checked against the corresponding coefficient. -/
private def oddExponents : Array (Array ℕ) := #[
  #[
    0, 1, 1, 2, 1, 1, 2, 1, 3, 6, 1, 1, 2, 2, 1, 8, 1, 1, 2, 1, 1, 2, 2, 583,
    2, 1, 1, 4, 2, 5, 4, 1, 1, 2, 1, 3, 2, 1, 3, 2, 1, 1, 4, 2, 1, 8, 2, 1,
    2, 1, 3, 16, 1, 3, 6, 1, 1, 2, 3, 1, 8, 6, 1, 2, 3, 1, 4, 1, 3, 2, 1, 53,
    6, 8, 3, 4, 1, 1, 8, 6, 3, 2, 1, 7, 2, 8, 1, 2, 2, 1, 4, 1, 3, 6, 1, 1,
    2, 4, 15, 2, 3, 13, 2, 2, 1, 20, 2, 1, 66, 1, 1, 8, 3, 11, 6, 1, 1, 2, 4, 1,
    36, 1, 1, 6, 1, 1, 2, 2],
  #[
    279, 38, 1, 29, 2, 2, 3, 4, 1, 7, 2, 2, 1, 30, 1, 3, 10, 4, 1, 2, 3, 1, 4, 1,
    3, 2, 1, 9, 4, 1, 7, 2, 1, 1, 2, 3, 1, 4, 5, 19, 4, 3, 1, 2, 1, 3, 10, 12,
    21, 6, 2, 1, 28, 1, 5, 12, 1, 1, 2, 1, 11, 14, 3, 6393, 8, 2, 11, 4, 1, 5, 4, 2,
    3, 2, 1, 3, 2, 1, 1, 6, 2, 1, 4, 2, 7, 2, 1, 1, 2, 2, 23, 6, 1, 1, 4, 2,
    3, 12, 1, 1, 8, 1, 5, 6, 2, 19, 2, 3, 1, 2, 6, 3, 64, 1, 1, 2, 5, 1, 2, 1,
    7, 2, 4, 5, 4, 2, 1, 8],
  #[
    2, 1, 2, 1, 5, 4, 1, 3, 6, 1, 13, 2, 3, 7, 8, 1, 1, 4, 5, 1, 2, 2, 3, 2,
    1, 9, 4, 2, 15, 4, 2, 1, 2, 6, 1, 2, 1, 227, 2, 3, 1, 2, 2, 3, 16, 4, 11, 12,
    2, 1, 6, 1, 3, 2, 3, 5, 8, 6, 1, 144, 9, 3, 2, 1, 1, 4, 1, 15, 22, 1, 1, 2,
    4, 1, 8, 1, 7, 6, 2, 7, 2, 5, 3, 6, 3, 1, 2, 2, 15, 4, 8, 9, 2, 1, 5, 8,
    3, 3, 2, 1, 1, 2, 3, 1, 8, 1, 1, 2, 1, 3, 12, 1, 3, 2, 1, 1, 6, 4, 1, 12,
    4, 1, 4, 2, 1, 8, 1, 23],
  #[
    14, 1, 53, 4, 2, 1, 4, 1, 1, 8, 1, 1, 4, 2, 35, 6, 5, 1, 2, 2, 1, 16, 1, 3,
    6, 3, 3, 6, 2, 19, 18, 1, 1, 6, 6, 5, 4, 2, 3, 2, 1, 7, 2, 3, 3, 10, 1, 5,
    2, 2, 5, 8, 1, 3, 4, 1, 1027, 2, 2, 7, 2, 1, 1, 2, 3, 3, 12, 2, 1, 6, 2, 1,
    18, 1, 27, 2, 3, 1, 2, 2, 3, 4, 1, 1, 8, 1, 3, 6, 3, 3, 2, 4, 1, 2, 4, 3,
    4, 2, 1, 4, 2, 9, 4, 1, 3, 2, 5, 9, 4, 7, 1, 16, 1, 9, 2, 1, 1, 2, 1, 23,
    6, 3, 1, 8, 4, 1, 112, 2],
  #[
    5, 4, 3, 1, 2, 4, 3, 2, 1, 1, 8, 3, 1, 8, 14, 1, 2, 5, 9, 2, 1, 3, 10, 1,
    5, 8, 19, 7, 12, 6, 3, 2, 1, 5, 2, 3, 7, 2, 1, 1, 2, 4, 41, 12, 5, 9, 8, 1,
    1, 2, 1, 15, 2, 3, 1, 36, 2, 9, 4, 1, 3, 4, 2, 3, 18, 1, 3, 2, 7, 5, 6, 3,
    1, 8, 1, 1, 6, 3, 7, 2, 1, 3, 10, 1, 5, 4, 2, 1, 960, 2, 1, 6, 6, 1, 32, 2,
    7, 2, 3, 1, 6, 2, 1, 4, 1, 5, 4, 2, 3, 2, 5, 7, 14, 1, 17, 2, 4, 5, 4, 6,
    1, 12, 1, 1, 4, 1, 143, 22],
  #[
    5, 5, 6, 4, 1, 12, 10, 1, 2, 2, 11, 4, 5, 3, 2, 5, 5, 2, 8, 5, 12, 1, 3, 2,
    1, 1, 2, 1, 15, 10, 1, 1, 2, 6, 1, 4, 1, 1, 4, 1, 3, 16, 1, 3, 2, 4, 45, 2,
    6, 5, 12, 1, 11, 4, 2, 39, 2, 1, 3, 10, 1, 9, 4, 3, 1, 8, 2, 3, 2, 3, 1, 2,
    1, 7, 2, 9, 9, 2, 2, 1, 4, 1, 15, 70, 3, 1, 2, 2, 3, 6, 3, 1, 2, 2, 1, 4,
    5, 3, 4, 3, 1, 8, 1, 3, 18, 4, 5, 2, 10, 1, 8, 4, 1, 2, 1, 1, 2, 5, 15, 34,
    4, 145, 2, 6, 9, 16, 1, 3],
  #[
    4, 1, 1, 2, 10, 3, 2, 3, 5, 2, 2, 1, 4, 12, 13, 2, 2, 3, 4, 2, 35, 2, 1, 1,
    14, 3, 3, 4, 1, 1, 2, 2, 1, 6, 2, 11, 10, 3, 9, 4, 2, 3, 8, 4, 1, 8, 1, 3,
    6, 1, 31, 10, 8, 1465, 2, 3, 1, 4, 1, 3, 4, 1, 1, 2, 1, 3, 230, 1, 1, 2, 2, 1,
    12, 2, 1, 4, 3, 37, 16, 1, 3, 426, 15, 1, 4, 2, 11, 8, 4, 3, 2, 5, 5, 6, 5, 367,
    2, 1, 1, 88, 2, 3, 304, 10, 1, 4, 1, 3, 2, 1, 3, 6, 8, 1, 10, 2, 1, 8, 1, 11,
    2, 1, 3, 6, 1, 7, 54, 1],
  #[
    29, 8, 4, 7, 4, 1, 7, 2, 2, 1, 2, 1, 3, 14, 1, 5, 4, 2, 1, 4, 2, 1, 2, 3,
    5, 12, 1, 11, 10, 5, 25, 16, 43, 1, 92, 1, 11, 4, 1, 3, 8, 10, 3, 2, 4, 1, 2, 2,
    1, 12, 2, 3, 2, 3, 1, 4, 2, 27, 18, 1, 9, 6, 2, 5, 24, 1, 1, 8, 2, 1, 8, 2,
    3, 2, 8, 9, 4, 2, 9, 132, 1, 1, 2, 1, 1, 2, 1, 3, 2, 1, 1, 2, 3, 9, 8, 1,
    3, 2, 3, 15, 12, 5, 7, 14, 1, 1, 6, 3, 1, 32, 1, 7, 2, 5, 81, 2, 1, 3, 2, 3,
    221, 4, 6, 1, 8, 13, 1, 6],
  #[
    1, 5, 10, 1, 295, 2, 9, 1, 14, 2, 1, 8, 2, 21, 6, 1, 3, 4, 5, 11, 6, 3, 5, 4,
    2, 5, 4, 6, 1, 2, 1, 3, 4, 1, 3, 6, 1, 13, 2, 4, 1, 44, 4, 1, 6, 5, 1, 2,
    2, 7, 2, 3, 5, 28, 2, 11, 12, 1, 3, 2, 1, 5, 2, 3, 3, 6, 1, 5, 2, 3, 15, 8,
    4, 1, 4, 13, 3, 12, 2, 3, 2, 1, 13, 2, 3, 9, 4, 1, 1, 6, 5, 1, 2, 2, 19, 10,
    1, 5, 24, 3, 7, 4, 1, 3, 2, 1, 1, 4, 3, 11, 10, 3, 1, 6, 2, 3, 4, 1, 5, 6,
    2, 1, 2, 1, 31, 6, 1, 189],
  #[
    2, 3, 7, 76, 5, 3, 16, 1, 1, 2, 1, 3, 6, 1, 21, 2, 2, 1, 12, 4, 1, 6, 2, 1,
    2, 2, 31, 2, 1, 5, 2, 7, 21, 12, 5, 1, 10, 1, 15, 2, 3, 11, 6, 1, 1, 4, 6, 1,
    8, 2, 5, 2, 3, 3, 4, 1, 67, 2, 4, 881, 6, 3, 3, 8, 2, 1, 2, 5, 15, 4, 2, 3,
    10, 1, 5, 30, 2, 1, 8, 4, 1, 6, 3, 1, 4, 1, 11, 6, 5, 1, 2, 2, 3, 4, 1, 3,
    4, 1, 1, 40, 1, 15, 2, 1, 9, 2, 2, 1, 32, 2, 1, 4, 1, 3, 2, 2, 3, 18, 7, 1,
    2, 8, 1, 8, 1, 3, 8, 1],
  #[
    5, 2, 3, 27, 22, 7, 1, 2, 4, 5, 12, 1, 1, 6, 1, 5, 14, 4, 7, 14, 3, 73, 4, 2,
    3, 4, 1, 1, 14, 2, 5, 4, 2, 3, 22, 7, 25, 18, 4, 1, 4, 18, 19, 2, 2, 1, 2, 5,
    15, 110, 1, 21, 4, 6, 9, 4, 1, 1, 2, 3, 5, 2, 3, 19, 6, 3, 1, 2, 2, 1, 64, 1,
    5, 4, 1, 5, 2, 1, 3, 6, 1, 9, 8, 2, 7, 12, 8, 1, 2, 1, 1, 2, 3, 3, 6, 1,
    1, 6, 35, 1, 12, 1, 1, 2, 3, 7, 2, 5, 7, 2, 1, 5, 8, 2, 9, 4, 2, 1, 4, 2,
    3, 2, 3, 7, 14, 1, 5, 2],
  #[
    6, 1, 4, 1, 1, 4, 1, 105, 4, 4, 3, 10, 1, 5, 12, 3, 13, 12, 5, 1, 14, 2, 19, 10,
    3, 3, 26, 1, 9, 18, 3, 7, 8, 17, 3, 2, 1, 1, 6, 1, 9715, 2, 3, 1, 2, 6, 5, 40,
    1, 3, 6, 1, 1, 4, 1, 3, 2, 7, 1, 12, 3, 1, 4, 8, 3, 2, 3, 1, 2, 2, 95, 6,
    1, 1, 4, 7, 1, 20, 4, 3, 2, 3, 5, 2, 2, 123, 6, 3, 1, 2, 3, 3, 4, 1, 1, 34,
    2, 5, 6, 3, 3, 10, 1, 1, 2, 2, 15, 4, 1, 3, 2, 1, 3, 10, 1, 11, 2, 4, 9, 18,
    12, 3, 33288, 2, 1, 2, 2, 1],
  #[
    4, 1, 7, 26, 1, 21, 6, 3, 5, 24, 2, 5, 12, 1, 1, 2, 1, 7, 2, 3, 9, 12, 6, 3,
    4, 1, 17, 4, 2, 1, 4, 1, 3, 26, 7, 1, 4, 2, 1, 4, 2, 1, 4, 2, 1, 2, 3, 83,
    6, 1, 5, 12, 4, 1, 8, 1, 5, 4, 1, 17, 6, 2, 3, 14, 3, 5, 2, 2, 3, 12, 1, 5,
    4, 7, 7, 2, 1, 27, 2, 3, 5, 2, 6, 3, 92, 2, 1, 10, 5, 5, 30, 3, 23, 2, 4, 5,
    6, 6, 3, 8, 1, 1, 2, 6, 1, 4, 1, 3, 274, 8, 9, 4, 11, 1, 4, 1, 5, 2, 1, 3,
    12, 6, 7, 70, 5, 37, 4, 2],
  #[
    1, 172, 5, 3, 36, 1, 3, 6, 1, 3, 2, 1, 33, 2, 6, 1, 4, 8, 3, 2, 2, 5, 16, 4,
    3, 66, 1, 13, 6, 4, 1, 24, 10, 1, 6, 2, 1, 2, 3, 7, 106, 1, 1, 52, 2, 15, 12, 2,
    7, 2, 7, 1, 14, 1, 27, 2, 1, 3137, 2, 2, 1, 4, 1, 1, 2, 3, 3, 16, 4, 3, 2, 7,
    1, 2, 3, 1, 4, 1, 1, 4, 11, 1, 4, 1, 7, 2, 12, 5, 4, 2, 1, 40, 1, 5, 6, 1,
    1, 4, 3, 19, 122, 21, 261, 6, 2, 1, 8, 2, 71, 24, 2, 1, 6, 2, 71, 14, 7, 1, 4, 3,
    17, 64, 2, 1, 6, 1, 3, 4],
  #[
    2, 3, 118, 3, 1, 6, 2, 3, 12, 1, 1, 4, 1, 5, 4, 2, 31, 18, 1, 1, 8, 3, 3, 12,
    2, 7, 2, 2, 1, 8, 4, 15, 26, 3, 1, 2, 2, 7, 28, 2, 1, 2, 11, 29, 18, 1, 99, 2,
    4, 97, 2, 28, 7, 8, 8, 25, 6, 2, 7, 2, 1, 7, 10, 4, 21, 4, 2, 3, 444, 16, 1, 6,
    1, 19, 4, 3, 19, 2, 21, 1, 4, 27, 1, 4, 1, 9, 28, 7, 1, 2, 2, 3, 2, 3, 1, 2,
    8, 1, 4, 36, 31, 2, 3, 1, 2, 1, 315, 6, 1, 1, 6, 4, 5, 32, 6, 5, 2, 1, 1, 4,
    5, 207, 1230, 3, 77, 16, 2, 3],
  #[
    12, 1, 1, 4, 1, 1, 2, 3, 11, 42, 1, 1, 2, 3, 9, 16, 2, 5, 8, 1, 5, 4, 2, 7,
    18, 5, 5, 2, 3, 3, 4, 5, 13, 2, 9, 1, 6, 2, 3, 14, 7, 21, 4, 8, 21, 4, 1, 3,
    2, 1, 1, 2, 5, 11, 2, 5, 1, 4, 3, 1, 4, 1, 3, 4, 2, 3, 10, 1, 3, 50, 1, 389,
    4, 4, 5, 4, 2, 7, 12, 7, 3, 28, 1, 3, 6, 3, 21, 2, 2, 1, 24, 6, 9, 4, 1, 5,
    6, 2, 3, 26, 5, 1, 20, 2, 9, 4, 4, 1, 2, 7, 1, 2, 9, 3, 6, 3, 1, 2, 12, 3,
    8, 1, 1, 2, 1, 11, 10, 1],
  #[
    15, 6, 4, 5, 2, 4, 1, 4, 2, 1, 6, 2, 1, 2, 5, 11, 10, 1, 5, 4, 6, 3, 8, 1,
    1, 12, 9, 5, 4, 1, 11, 6, 3, 9, 2, 6, 3, 8, 2, 21, 24, 7, 1, 6, 2, 7, 114, 3,
    1, 4, 3, 5, 4, 6, 3, 2, 1, 1, 4, 1, 15, 10, 1, 1, 2, 11, 5, 72, 1, 7, 6, 5,
    11, 6, 2, 7, 10, 5, 9, 2, 2, 17, 36, 1, 5, 8, 1, 1, 2, 6, 3, 2, 1, 689, 14, 3,
    3, 12, 10, 3, 2, 1, 5, 6, 4, 3, 14, 1, 1, 14, 3, 5, 8, 1, 5, 4, 2, 1, 2, 2,
    103, 94, 3, 5, 12, 2, 1, 20],
  #[
    1, 3, 6, 1, 7, 4, 1, 715, 2, 15, 1, 4, 2, 21, 16, 6, 3, 6, 1, 1, 2, 2, 11, 2,
    1, 1, 4, 3, 1, 8, 8, 1, 2, 1, 7, 4, 3, 15, 342, 1, 1, 26, 2, 5, 8, 1, 13, 2,
    3, 5, 4, 6, 7, 2, 1, 9, 16, 4, 3, 4, 4, 1, 2, 5, 1, 12, 1, 3, 2, 12, 13, 2,
    2, 1, 12, 1, 1, 16, 3, 9, 6, 2, 3, 2, 1, 5, 8, 3, 1, 4, 1, 5, 2, 3, 33, 4,
    1, 7, 10, 1, 41, 6, 2, 3, 4, 1, 15, 2, 15, 5, 6, 1, 7, 10, 15, 21, 2, 3, 3, 8,
    1, 3, 4, 1, 1, 2, 4, 3],
  #[
    14, 9, 1, 2, 10, 1, 12, 2, 13, 6, 2, 3, 8, 2, 3, 34, 1, 49, 8, 4, 7, 72, 4, 1,
    6, 1, 1, 4, 2, 3, 6, 1, 21, 2, 6, 5, 4, 4, 1, 2, 2, 3, 2, 1, 11, 2, 1, 5,
    10, 3, 1, 4, 8, 1, 2, 1, 9, 6, 5, 227, 2, 1, 1, 18, 3, 1, 12, 2, 1, 20, 3, 7,
    2, 1, 7, 2, 11, 5, 6, 2, 1, 56, 1, 1, 8, 6, 5, 14, 2, 7, 2, 3, 1, 2, 3, 3,
    752, 2, 45, 4, 1, 1, 10, 1, 23, 54, 1, 13, 2, 2, 31, 8, 2, 63, 8, 1, 3, 2, 2]]

private def oddExponent (j : ℕ) :=
  (((oddExponents[j/128]?).getD #[])[j%128]?).getD 0

/-- Base 3 works for all but the following Proth certificates. -/
private def oddBase : ℕ → ℕ
  | 1053 | 1077 | 1857 | 2043 | 2643 | 2757 | 2883 | 3531 | 3687 | 3741 | 3747 | 4569 => 5
  | 2199 | 3723 => 7
  | 4371 | 4581 => 11
  | 1701 => 13
  | 3783 => 19
  | _ => 3

/-- Trial division in a single gcd. Any composite N up to B² has a prime
divisor at most B and hence a common divisor with B!. -/
private theorem prime_of_factorial_test {N B : ℕ} (hn : 1<N) (hb : N≤B^2)
    (hc : N.Coprime B.factorial) : N.Prime := by
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega : 0<N) hnp
  have hle : N.minFac≤B := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (hsq.trans hb)
  have hp := Nat.minFac_prime (by omega : N≠1)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd N) (Nat.dvd_factorial hp.pos hle)
  exact hp.ne_one (Nat.dvd_one.mp (hc.gcd_eq_one ▸ hd))

private def trialBound (N : ℕ) := if N≤256 then 16 else if N≤65536 then 256 else 4500

private def smallPrimeCheck (N : ℕ) : Bool :=
  if N≤16 then decide N.Prime else
    decide (N≤(trialBound N)^2 ∧ N.Coprime (trialBound N).factorial)

private theorem smallPrimeCheck_sound {N : ℕ} (h : smallPrimeCheck N=true) : N.Prime := by
  unfold smallPrimeCheck at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hb,hc⟩ := of_decide_eq_true h
    exact prime_of_factorial_test (by omega) hb hc

private def oddCheck (j : ℕ) : Bool :=
  let k := 2*j+1
  let n := oddExponent j
  let N := k*2^n+1
  if n≤12 then smallPrimeCheck N else
    decide (k<2^n ∧ squares N ((oddBase k)^k%N) (n-1)=N-1)

private def oddBlock (b : ℕ) : Bool :=
  (List.range (min 128 (2423-128*b))).all (fun i => oddCheck (128*b+i))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock0 : oddBlock 0=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock1 : oddBlock 1=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock2 : oddBlock 2=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock3 : oddBlock 3=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock4 : oddBlock 4=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock5 : oddBlock 5=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock6 : oddBlock 6=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock7 : oddBlock 7=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock8 : oddBlock 8=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock9 : oddBlock 9=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock10 : oddBlock 10=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock11 : oddBlock 11=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock12 : oddBlock 12=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock13 : oddBlock 13=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock14 : oddBlock 14=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock15 : oddBlock 15=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock16 : oddBlock 16=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock17 : oddBlock 17=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 75000 in
private theorem oddBlock18 : oddBlock 18=true := by decide +kernel

private theorem oddBlocks_checked (b : Fin 19) : oddBlock b.val=true := by
  fin_cases b
  · exact oddBlock0
  · exact oddBlock1
  · exact oddBlock2
  · exact oddBlock3
  · exact oddBlock4
  · exact oddBlock5
  · exact oddBlock6
  · exact oddBlock7
  · exact oddBlock8
  · exact oddBlock9
  · exact oddBlock10
  · exact oddBlock11
  · exact oddBlock12
  · exact oddBlock13
  · exact oddBlock14
  · exact oddBlock15
  · exact oddBlock16
  · exact oddBlock17
  · exact oddBlock18

/-- Each odd multiplier below 4847 has a prime term. -/
private theorem small_odd_prime (k : ℕ) (ho : ¬2∣k) (hb : k<4847) :
    ∃ n : ℕ, (k*2^n+1).Prime := by
  let j := k/2
  have hj : j<2423 := by dsimp [j]; omega
  have hk : 2*j+1=k := by dsimp [j]; omega
  have hh := oddBlocks_checked ⟨j/128,by omega⟩
  have hi : j%128 ∈ List.range (min 128 (2423-128*(j/128))) := by
    apply List.mem_range.mpr
    omega
  have hc := List.all_eq_true.mp hh _ hi
  rw [Nat.div_add_mod j 128] at hc
  simp only [oddCheck,hk] at hc
  refine ⟨oddExponent j,?_⟩
  split at hc
  · exact smallPrimeCheck_sound hc
  · obtain ⟨hlt,hs⟩ := of_decide_eq_true hc
    exact prime_of_checked_residue k (oddExponent j) (oddBase k) _ (by omega) (by omega) hlt
      (Nat.mod_modEq _ _) hs

/-- Prime existence for the remaining binary repunit multipliers. -/
def H1 : Prop := ∀ a : ℕ, (a∈([129, 177, 193, 257, 353, 385, 449, 481] : List ℕ) ∨ 512<a) →
    ∃ n : ℕ, ((2^a-1)*2^n+1).Prime

/-- Prime existence for odd nonpowers above the verified coefficient range
when gaps persist and the first gap can occur beyond any given bound. -/
def H2 : Prop := ∀ k : ℕ, 4847 ≤ k → ¬ 2 ∣ k → ¬ k.IsPerfectPower →
    (∀ m : ℕ, 0 < m → ∃ r < m, Nat.Coprime (k * 2 ^ r + 1) (2 ^ m - 1)) →
    (∀ B : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ r ≤ B, ¬ Nat.Coprime (k * 2 ^ r + 1) (2 ^ m - 1)) →
    ∃ n : ℕ, (k * 2 ^ n + 1).Prime

theorem main : H1 → H2 → type_of% @Erdos1113.erdos_1113.variants.filaseta_finch_kozek := by
  intro h₁ h₂ k hk
  by_cases small : k<4847
  · obtain ⟨n,hp⟩ := small_odd_prime k hk.1 small
    exact ((hk.2 n).2 hp).elim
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
      by_cases pending : a∈([129, 177, 193, 257, 353, 385, 449, 481] : List ℕ) ∨ 512<a
      · exact h₁ a pending
      · obtain ⟨n,_,hp⟩ := certified_repunit_witness a ha0
          (le_of_not_gt fun h => pending (Or.inr h)) (fun h => pending (Or.inl h))
        exact ⟨n,hp⟩
    rw [show 2 ^ a - 1 = k by omega] at hp
    exact (hk.2 n).2 hp
  · obtain ⟨n, hp⟩ := h₂ k (by omega) hk.1 power gap (by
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
