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
block any prescribed initial interval. Both prime-existence steps are open. -/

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

/-- Prime existence for binary repunit multipliers. -/
def H1 : Prop := ∀ a : ℕ, 0 < a → ∃ n : ℕ, ((2 ^ a - 1) * 2 ^ n + 1).Prime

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
    obtain ⟨n, hp⟩ := h₁ a ha0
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
