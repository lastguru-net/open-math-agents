import research.Resolution.InseparablePreparation

/-! Preparation of formal Artin–Schreier equations with a monomial
ramification factor. For Z^p − M Z + F, suppose the support of M lies
above (p−1)b. Translation removes all coefficients at exponent pe for
which e is outside the orthant above b. -/

noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries
universe u v
variable {k : Type u} [Field k] {σ : Type v} (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Constant term after replacing Z by Z − t in Z^p − M Z + F. -/
def translate (M F t : MvPowerSeries σ k) := F - t^p + M*t

theorem equation_translate {R : Type*} [CommRing R] [CharP R p] (M F z t : R) :
    (z-t)^p - M*(z-t) + F = z^p - M*z + (F-t^p+M*t) := by
  rw [sub_pow_char]
  ring

theorem translate_add (M F s t : MvPowerSeries σ k) :
    translate p M F (s+t) = translate p M (translate p M F s) t := by
  have : CharP (MvPowerSeries σ k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  simp only [translate,add_pow_char s t p,mul_add]
  ring

omit [Fact p.Prime] [CharP k p] in
/-- A nonzero coefficient of M t detects a nonzero coefficient of t at
an exponent at least (p−1)b below it. -/
theorem correction_witness (M t : MvPowerSeries σ k) (b : σ →₀ ℕ)
    (bound : ∀ a, coeff a M ≠ 0 → (p-1) • b ≤ a) {d : σ →₀ ℕ} (h : coeff d (M*t) ≠ 0) :
    ∃ e, coeff e t ≠ 0 ∧ (p-1) • b + e ≤ d := by
  classical
  rw [coeff_mul] at h
  obtain ⟨⟨a,e⟩,hae,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨e,right_ne_zero_of_mul hn,(add_le_add (bound a (left_ne_zero_of_mul hn)) (le_refl e)).trans_eq
    (Finset.mem_antidiagonal.mp hae)⟩

/-- All divisible exponents which survive are already in the orthant
contributed by the coefficient of Z. -/
def IsPrepared (b : σ →₀ ℕ) (F : MvPowerSeries σ k) : Prop :=
  ∀ e : σ →₀ ℕ, coeff (p • e) F ≠ 0 → b ≤ e

variable [PerfectField k]

private theorem bounded_preparation (M : MvPowerSeries σ k) (b : σ →₀ ℕ)
    (bound : ∀ a, coeff a M ≠ 0 → (p-1) • b ≤ a) (n : ℕ) (F : MvPowerSeries σ k)
    (deficit : ∀ e : σ →₀ ℕ, coeff (p • e) F ≠ 0 → ∀ i, p*b i ≤ n + p*e i) :
    ∃ t, IsPrepared p b (translate p M F t) := by
  have hp := (Fact.out : p.Prime).pos
  have hpp := (Fact.out : p.Prime).one_lt
  induction n generalizing F with
  | zero =>
    refine ⟨0,fun e hn i => ?_⟩
    have H := deficit e (by simpa [translate,zero_pow hp.ne'] using hn) i
    exact Nat.le_of_mul_le_mul_left (by simpa using H) hp
  | succ n ih =>
    let s := Inseparable.rootPart p F
    let F' := translate p M F s
    have next (d : σ →₀ ℕ) (hn : coeff (p • d) F' ≠ 0) (i : σ) : p*b i ≤ n+p*d i := by
      have corr : coeff (p • d) (M*s) ≠ 0 := by
        change coeff (p • d) (Inseparable.prepared p F + M*s) ≠ 0 at hn
        simpa only [map_add,Inseparable.coeff_prepared_multiple,zero_add] using hn
      obtain ⟨e,he,ed⟩ := correction_witness p M s b bound corr
      have old : coeff (p • e) F ≠ 0 := by
        intro z
        apply he
        change (frobeniusEquiv k p).symm (coeff (p • e) F) = 0
        rw [z,map_zero]
      have h := deficit e old i
      have div : b i ≤ (n+1)/p + e i := by
        have h' := Nat.div_le_div_right (c := p) h
        simpa [Nat.add_mul_div_left, hp] using h'
      have lt : (n+1)/p ≤ n := Nat.le_of_lt_succ (Nat.div_lt_self (Nat.succ_pos n) hpp)
      have edi : (p-1)*b i + e i ≤ p*d i := by simpa using ed i
      have pp : (p-1)*b i + b i = p*b i := by rw [← Nat.succ_mul,show (p-1).succ = p by omega]
      omega
    obtain ⟨t,ht⟩ := ih F' next
    exact ⟨s+t,translate_add p M F s t ▸ ht⟩

/-- One formal translation prepares all coordinates simultaneously.
The induction bounds the coordinate deficits of p-divisible exponents. -/
theorem exists_prepared_translation (M F : MvPowerSeries σ k) (b : σ →₀ ℕ)
    (bound : ∀ a, coeff a M ≠ 0 → (p-1) • b ≤ a) : ∃ t, IsPrepared p b (translate p M F t) := by
  classical
  let B := ∑ i ∈ b.support, b i
  apply bounded_preparation p M b bound (p*B) F
  intro e _ i
  apply Nat.le_add_right_of_le
  apply Nat.mul_le_mul_left
  by_cases hi : i ∈ b.support
  · exact Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

end Resolution.ArtinSchreier
