import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Normality of regular local rings, adapted to the pinned Mathlib from
tamnd/singularity-lean at 3c7e33e5a727e311d688db5f81cd597d1ace4754. -/

section

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.

Sections 1 to 4 of this file are adapted from `Hironaka/Algebra/Local/Regular.lean` of
resolutionorg/hironaka at commit 044d89c9455859446fc5e986667319f910e15f4b, by Chris Elliott
(Resolution), released under the Apache 2.0 licence. The changes are the namespace, the names
and the comments.
-/


open IsLocalRing Ideal

universe u

namespace Singularity.Algebra

variable {R : Type u} [CommRing R]

/- ### 1. Dimension and quotients -/

/-- A ring of finite Krull dimension has a natural number as its dimension. -/
theorem exists_ringKrullDim_eq_natCast (R : Type u) [CommRing R] [FiniteRingKrullDim R] :
    ∃ n : ℕ, ringKrullDim R = n := by
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (ringKrullDim_ne_bot (R := R))
  have ha' : a ≠ ⊤ := by
    rintro rfl
    exact ringKrullDim_ne_top (R := R) ha.symm
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ha'
  exact ⟨n, by rw [← ha, ← hn]; rfl⟩

section Quotient

variable [IsLocalRing R]

/-- The quotient of a local ring by a proper ideal is local. -/
theorem isLocalRing_quotient_of_le_maximalIdeal {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    IsLocalRing (R ⧸ I) := by
  have : Nontrivial (R ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- The maximal ideal of a local quotient is the image of `𝔪`. -/
theorem maximalIdeal_quotient_eq_map (I : Ideal R) [IsLocalRing (R ⧸ I)] :
    maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) :=
  (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm

variable [IsNoetherianRing R]

/-- The exchange step. Let `x ∈ 𝔪 \ 𝔪²`. Then `x` replaces one element of a minimal set of
generators of `𝔪`: `𝔪 = (x) + (t)` with `t.card + 1 = spanFinrank 𝔪`. -/
theorem exists_span_insert_eq_maximalIdeal {x : R} (mem : x ∈ maximalIdeal R)
    (nmem : x ∉ maximalIdeal R ^ 2) :
    ∃ t : Finset R, (t : Set R) ⊆ maximalIdeal R ∧ t.card + 1 = (maximalIdeal R).spanFinrank ∧
      maximalIdeal R = span (insert x (t : Set R)) := by
  classical
  obtain ⟨s, hcard, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
  have hspan : span (s : Set R) = maximalIdeal R := hspan
  have hs : (s : Set R) ⊆ maximalIdeal R := hspan ▸ Ideal.subset_span
  obtain ⟨f, -, hf⟩ :=
    Submodule.mem_span_finset.mp (show x ∈ span (s : Set R) from hspan ▸ mem)
  simp only [smul_eq_mul] at hf
  have : ∃ i ∈ s, f i ∉ maximalIdeal R := by
    by_contra hall
    push Not at hall
    apply nmem
    rw [← hf, pow_two]
    exact Ideal.sum_mem _ fun i hi => Ideal.mul_mem_mul (hall i hi) (hs hi)
  obtain ⟨i₀, hi₀, hu⟩ := this
  rw [IsLocalRing.notMem_maximalIdeal] at hu
  refine ⟨s.erase i₀, fun y hy => hs (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hy)),
    (Finset.card_erase_add_one hi₀).trans hcard, le_antisymm ?_ ?_⟩
  · rw [← hspan, Ideal.span_le]
    intro i hi
    by_cases h : i = i₀
    · subst h
      have hsum : f i * i + ∑ j ∈ s.erase i, f j * j = x := by
        rw [← hf]; exact Finset.add_sum_erase s (fun j => f j * j) hi
      have hx' : x ∈ span (insert x ((s.erase i : Finset R) : Set R)) :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hsum' : ∑ j ∈ s.erase i, f j * j ∈ span (insert x ((s.erase i : Finset R) : Set R)) :=
        Ideal.sum_mem _ fun j hj =>
          Ideal.mul_mem_left _ _
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hj)))
      have hfi : f i * i = x - ∑ j ∈ s.erase i, f j * j := eq_sub_of_add_eq hsum
      have : f i * i ∈ span (insert x ((s.erase i : Finset R) : Set R)) := by
        rw [hfi]; exact Ideal.sub_mem _ hx' hsum'
      exact (Ideal.unit_mul_mem_iff_mem _ hu).mp this
    · exact Ideal.subset_span
        (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h, hi⟩)))
  · rw [Ideal.span_le]
    rintro y (rfl | hy)
    · exact mem
    · exact hs (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hy)))

/-- For `x ∈ 𝔪 \ 𝔪²` the maximal ideal of `R / (x)` needs one generator fewer than `𝔪`. -/
theorem spanFinrank_maximalIdeal_quotient_add_one_le {x : R} (mem : x ∈ maximalIdeal R)
    (nmem : x ∉ maximalIdeal R ^ 2) [IsLocalRing (R ⧸ span {x})] :
    (maximalIdeal (R ⧸ span {x})).spanFinrank + 1 ≤ (maximalIdeal R).spanFinrank := by
  obtain ⟨t, -, hcard, hspan⟩ := exists_span_insert_eq_maximalIdeal mem nmem
  rw [← hcard, maximalIdeal_quotient_eq_map, hspan, Ideal.map_span, Set.image_insert_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x), Ideal.span_insert_zero]
  refine Nat.add_le_add_right ?_ 1
  calc (span ((Ideal.Quotient.mk (span {x})) '' (t : Set R))).spanFinrank
      ≤ ((Ideal.Quotient.mk (span {x})) '' (t : Set R)).ncard :=
        Submodule.spanFinrank_span_le_ncard_of_finite (t.finite_toSet.image _)
    _ ≤ (t : Set R).ncard := Set.ncard_image_le t.finite_toSet
    _ = t.card := Set.ncard_coe_finset t


end Quotient

/- ### 2. Prime avoidance -/

/-- In a Noetherian local ring of positive dimension there is `x ∈ 𝔪 \ 𝔪²` that is in no
minimal prime. The reason is that `𝔪` is not a subset of `𝔪² ∪ P₁ ∪ ... ∪ P_k`, where the
`Pᵢ` are the finitely many minimal primes (prime avoidance, with `𝔪²` in one of the two places
for an ideal that is not prime). -/
theorem exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes [IsLocalRing R]
    [IsNoetherianRing R] (h : 0 < ringKrullDim R) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
  classical
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing (R := R)
  set S : Finset (Ideal R) := insert (maximalIdeal R ^ 2) hfin.toFinset with hS
  have hprime : ∀ i ∈ S, i ≠ maximalIdeal R ^ 2 → i ≠ maximalIdeal R ^ 2 → i.IsPrime := by
    intro i hi hne _
    rcases Finset.mem_insert.mp hi with h' | h'
    · exact absurd h' hne
    · exact IsMinimalPrime.isPrime (hfin.mem_toFinset.mp h')
  have hnot : ¬ ((maximalIdeal R : Set R) ⊆ ⋃ i ∈ (S : Set (Ideal R)), (i : Set R)) := by
    rw [Ideal.subset_union_prime (maximalIdeal R ^ 2) (maximalIdeal R ^ 2) hprime]
    rintro ⟨i, hi, hle⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact lt_irrefl _
        ((IsLocalRing.maximalIdeal_sq_lt_of_ringKrullDim_ne_zero h.ne').trans_le hle)
    · have hmin : i ∈ minimalPrimes R := hfin.mem_toFinset.mp hi'
      have hip : i.IsPrime := IsMinimalPrime.isPrime hmin
      have heq : i = maximalIdeal R := le_antisymm (IsLocalRing.le_maximalIdeal hip.ne_top) hle
      rw [heq] at hmin
      have h0 : (maximalIdeal R).height = 0 := Ideal.height_eq_zero_iff.mpr hmin
      have : ringKrullDim R = 0 := by
        rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h0]; rfl
      exact h.ne' this
  rw [Set.not_subset] at hnot
  obtain ⟨x, hx, hxU⟩ := hnot
  refine ⟨x, hx, fun hx2 => hxU ?_, fun p hp hxp => hxU ?_⟩
  · exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hx2
  · exact Set.mem_biUnion
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hp))) hxp

/- ### 3. The quotient by a parameter, and the converse -/

/-- Let `R` be a regular local ring and let `x ∈ 𝔪 \ 𝔪²`. Then `R / (x)` is a regular local ring
and `dim R / (x) + 1 = dim R` (Stacks tag 00NQ). -/
theorem quotient_span_singleton [IsRegularLocalRing R] {x : R}
    (mem : x ∈ maximalIdeal R) (nmem : x ∉ maximalIdeal R ^ 2) :
    IsRegularLocalRing (R ⧸ span {x}) ∧ ringKrullDim (R ⧸ span {x}) + 1 = ringKrullDim R := by
  have : IsLocalRing (R ⧸ span {x}) :=
    isLocalRing_quotient_of_le_maximalIdeal ((span_singleton_le_iff_mem _).mpr mem)
  have hsf := spanFinrank_maximalIdeal_quotient_add_one_le mem nmem
  have hreg : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  have hle : ringKrullDim R ≤ ringKrullDim (R ⧸ span {x}) + 1 := by
    refine (ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank (span {x}) ?_).trans
      (add_le_add le_rfl ?_)
    · rw [IsLocalRing.ringJacobson_eq_maximalIdeal R]
      exact (span_singleton_le_iff_mem _).mpr mem
    · have h1 : (span {x}).spanFinrank ≤ 1 :=
        (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)).trans_eq
          (Set.ncard_singleton x)
      exact_mod_cast h1
  have hQle : ringKrullDim (R ⧸ span {x}) ≤
      ((maximalIdeal (R ⧸ span {x})).spanFinrank : WithBot ℕ∞) :=
    ringKrullDim_le_spanFinrank_maximalIdeal _
  obtain ⟨m, hm⟩ := exists_ringKrullDim_eq_natCast (R ⧸ span {x})
  rw [hm] at hle hQle
  rw [← hreg] at hle
  have h1 : (maximalIdeal R).spanFinrank ≤ m + 1 := by exact_mod_cast hle
  have h2 : m ≤ (maximalIdeal (R ⧸ span {x})).spanFinrank := by exact_mod_cast hQle
  have h3 : (maximalIdeal (R ⧸ span {x})).spanFinrank = m := by omega
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, ?_⟩
  · rw [hm, h3]
  · rw [hm, ← hreg]
    have : m + 1 = (maximalIdeal R).spanFinrank := by omega
    exact_mod_cast this


/- ### 4. A regular local ring is a domain -/

/-- A regular local ring of dimension `n` is a domain. The proof is by induction on `n`, as in
[Mat89, Theorem 14.3]. -/
theorem isDomain_of_isRegularLocalRing_of_ringKrullDim_eq (n : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R], ringKrullDim R = n → IsDomain R := by
  induction n with
  | zero =>
    intro R _ _ h
    have h0 : (maximalIdeal R).spanFinrank = 0 := by
      have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
      rw [h] at this
      exact_mod_cast this
    have hbot : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal R).fg_of_isNoetherianRing).mp h0
    have : (⊥ : Ideal R).IsPrime := hbot ▸ (maximalIdeal.isMaximal R).isPrime
    exact IsDomain.of_bot_isPrime R
  | succ n ih =>
    intro R _ _ h
    have hpos : 0 < ringKrullDim R := by
      rw [h]; exact_mod_cast Nat.succ_pos n
    obtain ⟨x, mem, nmem, hmin⟩ :=
      exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes hpos
    obtain ⟨hQ, hdim⟩ := quotient_span_singleton mem nmem
    have := hQ
    have hQn : ringKrullDim (R ⧸ span {x}) = n := by
      obtain ⟨m, hm⟩ := exists_ringKrullDim_eq_natCast (R ⧸ span {x})
      rw [hm, h] at hdim
      have : m + 1 = n + 1 := by exact_mod_cast hdim
      rw [hm, Nat.succ_inj.mp this]
    have hdom : IsDomain (R ⧸ span {x}) := ih _ hQn
    have hprime : (span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hdom
    obtain ⟨P, hP, hPle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := span {x}) bot_le
    have hPprime : P.IsPrime := IsMinimalPrime.isPrime hP
    have hxP : x ∉ P := hmin P hP
    have hle : P ≤ span {x} • P := by
      intro y hy
      obtain ⟨z, rfl⟩ := mem_span_singleton'.mp (hPle hy)
      have hz : z ∈ P := (hPprime.mem_or_mem hy).resolve_right hxP
      rw [mul_comm]
      exact Submodule.smul_mem_smul (mem_span_singleton_self x) hz
    have hjac : span {x} ≤ Ideal.jacobson ⊥ :=
      ((span_singleton_le_iff_mem _).mpr mem).trans (maximalIdeal_le_jacobson _)
    have hPbot : P = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (span {x}) P P.fg_of_isNoetherianRing hle hjac
    have : (⊥ : Ideal R).IsPrime := hPbot ▸ hPprime
    exact IsDomain.of_bot_isPrime R

/-- A regular local ring is a domain (Stacks tag 00NP, [Mat89, Theorem 14.3]). -/
theorem isDomain_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R := by
  obtain ⟨n, hn⟩ := exists_ringKrullDim_eq_natCast R
  exact isDomain_of_isRegularLocalRing_of_ringKrullDim_eq n R hn

end Singularity.Algebra

end

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
open IsLocalRing Ideal
open scoped nonZeroDivisors

universe u

namespace Singularity.Algebra

variable {R : Type u} [CommRing R]

/-! ### 1. Property (D) -/

/-- **Property (D)**. A ring `R` has property (D) when for all `a b c : R` with `b ≠ 0` and `c ≠ 0`, if `b ^ n ∣ c * a ^ n` for all `n`, then `b ∣ a`. For a domain this says that `R` is completely integrally closed: if the powers of `a / b` have the common denominator `c`, then `a / b ∈ R`. -/
def IsDvdClosed (R : Type u) [CommRing R] : Prop :=
  ∀ a b c : R, b ≠ 0 → c ≠ 0 → (∀ n : ℕ, b ^ n ∣ c * a ^ n) → b ∣ a

/-- **Property (D) gives complete integral closure.** Let `R` be a domain with property (D) and let `K` be its fraction field. Then each almost integral element of `K` is in `R`. -/
theorem IsDvdClosed.mem_range_of_isAlmostIntegral [IsDomain R] (hD : IsDvdClosed R)
    {K : Type*} [CommRing K] [Algebra R K] [IsFractionRing R K] {g : K}
    (hg : IsAlmostIntegral R g) : g ∈ (algebraMap R K).range := by
  obtain ⟨r, hr, hrg⟩ := hg
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ g
  have key : ∀ n : ℕ, (b : R) ^ n ∣ r * a ^ n := by
    intro n
    obtain ⟨s, hs⟩ := hrg n
    have h1 := congrArg (· ^ n) (IsLocalization.mk'_spec K a b)
    simp only [mul_pow] at h1
    refine ⟨s, IsFractionRing.injective R K ?_⟩
    rw [map_mul, map_mul, map_pow, map_pow, hs, Algebra.smul_def, ← h1]
    ring
  obtain ⟨q, hq⟩ := hD a b r (nonZeroDivisors.ne_zero b.2) (nonZeroDivisors.ne_zero hr) key
  refine ⟨q, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, hq, map_mul, mul_comm]

/-- **Property (D) gives integral closure.** A domain with property (D) is integrally closed. -/
theorem IsDvdClosed.isIntegrallyClosed [IsDomain R] (hD : IsDvdClosed R) :
    IsIntegrallyClosed R :=
  (isIntegrallyClosed_iff (FractionRing R)).mpr fun hx =>
    RingHom.mem_range.mp (hD.mem_range_of_isAlmostIntegral hx.isAlmostIntegral)

/-! ### 2. Cancellation of a prime and the reduction step -/

/-- **Cancellation of a prime.** Let `x` be a prime element of a domain and let `¬ x ∣ d`. If `d ∣ x ^ e * y`, then `d ∣ y`. -/
theorem dvd_of_dvd_prime_pow_mul [IsDomain R] {x d y : R} (hx : Prime x) (hd : ¬ x ∣ d)
    (e : ℕ) (h : d ∣ x ^ e * y) : d ∣ y := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    obtain ⟨t, ht⟩ := h
    have hxt : x ∣ d * t := ⟨x ^ e * y, by rw [← ht]; ring⟩
    obtain ⟨t', rfl⟩ := (hx.dvd_or_dvd hxt).resolve_left hd
    refine ih ⟨t', mul_left_cancel₀ hx.ne_zero ?_⟩
    linear_combination ht

/-- **The reduction step.** Let `R` be a Noetherian domain and let `x` be a prime element. Let `b = x ^ e * b'` and `c = x ^ f * c'` with `¬ x ∣ b'` and `¬ x ∣ c'`, and let `b ^ n ∣ c * a ^ n` for all `n`. Then `a = x ^ e * a'` for some `a'` with `b' ^ n ∣ c' * a' ^ n` for all `n`. -/
theorem exists_eq_pow_mul_forall_pow_dvd [IsDomain R] [IsNoetherianRing R] {x : R}
    (hx : Prime x) {a b c b' c' : R} {e f : ℕ} (hb : b = x ^ e * b') (hc : c = x ^ f * c')
    (hb' : ¬ x ∣ b') (hc' : ¬ x ∣ c') (h : ∀ n : ℕ, b ^ n ∣ c * a ^ n) :
    ∃ a' : R, a = x ^ e * a' ∧ ∀ n : ℕ, b' ^ n ∣ c' * a' ^ n := by
  subst hb hc
  by_cases ha : a = 0
  · refine ⟨0, by simp [ha], fun n => ?_⟩
    rcases n with _ | n
    · simp
    · simp
  obtain ⟨g, a'', ha'', rfl⟩ := WfDvdMonoid.max_power_factor ha hx.irreducible
  have heg : e ≤ g := by
    by_contra hlt
    push Not at hlt
    have h2 : x ^ (f + g * (f + 1)) * x ∣ x ^ (f + g * (f + 1)) * (c' * a'' ^ (f + 1)) := by
      have h3 : x ^ (f + g * (f + 1) + 1) ∣ (x ^ e * b') ^ (f + 1) := by
        rw [mul_pow, ← pow_mul]
        exact (pow_dvd_pow x (by nlinarith)).mul_right _
      rw [← pow_succ]
      exact h3.trans ((h (f + 1)).trans (dvd_of_eq (by ring)))
    rw [mul_dvd_mul_iff_left (pow_ne_zero _ hx.ne_zero)] at h2
    exact (hx.dvd_or_dvd h2).elim hc' fun h3 => ha'' (hx.dvd_of_dvd_pow h3)
  have hg : x ^ g = x ^ e * x ^ (g - e) := by rw [← pow_add, Nat.add_sub_cancel' heg]
  refine ⟨x ^ (g - e) * a'', by rw [hg, mul_assoc], fun n => ?_⟩
  refine dvd_of_dvd_prime_pow_mul hx (fun h' => hb' (hx.dvd_of_dvd_pow h')) f ?_
  have h2 := h n
  rw [hg] at h2
  have h3 : (x ^ e) ^ n * b' ^ n ∣ (x ^ e) ^ n * (x ^ f * (c' * (x ^ (g - e) * a'') ^ n)) :=
    (dvd_of_eq (by ring)).trans (h2.trans (dvd_of_eq (by ring)))
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (pow_ne_zero _ hx.ne_zero))).mp h3

/-- If `b ^ i ∣ c * u ^ i` for all `i`, then `b ^ n ∣ c * (u - b * r) ^ n` for all `n`. The proof uses the binomial formula. -/
theorem pow_dvd_mul_sub_mul_pow {b c u : R} (h : ∀ i : ℕ, b ^ i ∣ c * u ^ i) (r : R) (n : ℕ) :
    b ^ n ∣ c * (u - b * r) ^ n := by
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
  refine Finset.dvd_sum fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show b ^ n = b ^ i * b ^ (n - i) by rw [← pow_add, Nat.add_sub_cancel' hi]]
  have h2 : b ^ (n - i) ∣ (-(b * r)) ^ (n - i) := pow_dvd_pow_of_dvd ⟨-r, by ring⟩ _
  exact (mul_dvd_mul (h i) h2).trans ⟨n.choose i, by ring⟩

/-! ### 3. The main step -/

/-- **The main step.** Let `R` be a Noetherian local domain and let `x ∈ 𝔪` be a prime element. If `R / (x)` has property (D), then `R` has property (D). -/
theorem isDvdClosed_of_isDvdClosed_quotient [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    {x : R} (hx : Prime x) (hxm : x ∈ maximalIdeal R) (hD : IsDvdClosed (R ⧸ span {x})) :
    IsDvdClosed R := by
  have key : ∀ a b c : R, ¬ x ∣ b → ¬ x ∣ c → (∀ n : ℕ, b ^ n ∣ c * a ^ n) → b ∣ a := by
    intro a b c hb hc h
    have hmk : ∀ y : R, ¬ x ∣ y → Ideal.Quotient.mk (span {x}) y ≠ 0 := fun y hy h0 =>
      hy (mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    have claim : ∀ N : ℕ, ∃ r t : R, a = b * r + x ^ N * t ∧ ∀ n : ℕ, b ^ n ∣ c * t ^ n := by
      intro N
      induction N with
      | zero => exact ⟨0, a, by ring, h⟩
      | succ N ih =>
        obtain ⟨r, t, hrt, ht⟩ := ih
        obtain ⟨q, hq⟩ := hD (Ideal.Quotient.mk _ t) (Ideal.Quotient.mk _ b)
          (Ideal.Quotient.mk _ c) (hmk b hb) (hmk c hc) fun n => by
            simpa only [map_pow, map_mul] using map_dvd (Ideal.Quotient.mk (span {x})) (ht n)
        obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective q
        have hmem : t - b * r' ∈ span {x} := Ideal.Quotient.eq.mp (by rw [hq, map_mul])
        obtain ⟨t', ht'⟩ := mem_span_singleton'.mp hmem
        refine ⟨r + x ^ N * r', t', by linear_combination hrt - x ^ N * ht', fun n => ?_⟩
        refine dvd_of_dvd_prime_pow_mul hx (fun h' => hb (hx.dvd_of_dvd_pow h')) n ?_
        have h2 := pow_dvd_mul_sub_mul_pow ht r' n
        rw [← ht'] at h2
        exact h2.trans (dvd_of_eq (by ring))
    have hI : span {x} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      ((span_singleton_le_iff_mem _).mpr hxm)
    have hK := (span {x}).iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ span {b}) hI
    have hmem : Ideal.Quotient.mk (span {b}) a ∈
        (⨅ i : ℕ, span {x} ^ i • ⊤ : Submodule R (R ⧸ span {b})) := by
      refine Submodule.mem_iInf _ |>.mpr fun N => ?_
      obtain ⟨r, t, hrt, -⟩ := claim N
      have h1 : Ideal.Quotient.mk (span {b}) a = x ^ N • Ideal.Quotient.mk (span {b}) t := by
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq, hrt]
        exact mem_span_singleton.mpr ⟨r, by ring⟩
      rw [h1]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (mem_span_singleton_self x) N)
        Submodule.mem_top
    rw [hK, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at hmem
    exact hmem
  intro a b c hb hc h
  obtain ⟨e, b', hb', rfl⟩ := WfDvdMonoid.max_power_factor hb hx.irreducible
  obtain ⟨f, c', hc', rfl⟩ := WfDvdMonoid.max_power_factor hc hx.irreducible
  obtain ⟨a', rfl, h'⟩ := exists_eq_pow_mul_forall_pow_dvd hx rfl rfl hb' hc' h
  exact mul_dvd_mul_left _ (key a' b' c' hb' hc' h')

/-! ### 4. Regular local rings -/

/-- A regular local ring of dimension `n` has property (D). The proof is by induction on `n`. -/
theorem isDvdClosed_of_isRegularLocalRing_of_ringKrullDim_eq (n : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R], ringKrullDim R = n → IsDvdClosed R := by
  induction n with
  | zero =>
    intro R _ _ h a b c hb _ _
    have h0 : (maximalIdeal R).spanFinrank = 0 := by
      have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
      rw [h] at this
      exact_mod_cast this
    have hbot : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal R).fg_of_isNoetherianRing).mp h0
    have hu : IsUnit b := IsLocalRing.notMem_maximalIdeal.mp fun hm =>
      hb ((Submodule.mem_bot R).mp (hbot ▸ hm))
    exact hu.dvd
  | succ n ih =>
    intro R _ _ h
    have := isDomain_of_isRegularLocalRing R
    have hpos : 0 < ringKrullDim R := by
      rw [h]; exact_mod_cast Nat.succ_pos n
    obtain ⟨x, mem, nmem, -⟩ := exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes hpos
    obtain ⟨hQ, hdim⟩ := quotient_span_singleton mem nmem
    have := hQ
    have hQn : ringKrullDim (R ⧸ span {x}) = n := by
      obtain ⟨m, hm⟩ := exists_ringKrullDim_eq_natCast (R ⧸ span {x})
      rw [hm, h] at hdim
      have : m + 1 = n + 1 := by exact_mod_cast hdim
      rw [hm, Nat.succ_inj.mp this]
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact nmem (zero_mem _)
    have hprime : Prime x := (Ideal.span_singleton_prime hx0).mp
      ((Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_of_isRegularLocalRing _))
    exact isDvdClosed_of_isDvdClosed_quotient hprime mem (ih _ hQn)

/-- **A regular local ring has property (D).** Let `R` be a regular local ring and let `a b c : R` with `b ≠ 0` and `c ≠ 0`. If `b ^ n ∣ c * a ^ n` for all `n`, then `b ∣ a`. -/
theorem dvd_of_forall_pow_dvd_mul_pow [IsRegularLocalRing R] (a b c : R) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : ∀ n : ℕ, b ^ n ∣ c * a ^ n) : b ∣ a := by
  obtain ⟨n, hn⟩ := exists_ringKrullDim_eq_natCast R
  exact isDvdClosed_of_isRegularLocalRing_of_ringKrullDim_eq n R hn a b c hb hc h

/-- **A regular local ring is integrally closed** (Volume 1, Section 1.3 of the handbook). The handbook cites this from the theorem of Auslander-Buchsbaum ([Mat89, Theorem 20.3]). The proof here goes through property (D) and does not use unique factorization. -/
theorem isIntegrallyClosed_of_isRegularLocalRing (R : Type u) [CommRing R]
    [IsRegularLocalRing R] : IsIntegrallyClosed R := by
  have := isDomain_of_isRegularLocalRing R
  exact IsDvdClosed.isIntegrallyClosed fun a b c hb hc h =>
    dvd_of_forall_pow_dvd_mul_pow a b c hb hc h

end Singularity.Algebra
