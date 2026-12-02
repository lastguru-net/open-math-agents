import OMAReductions.R_Erdos5_erdos_5_variants_dense_R2
import Mathlib

/-!
# Many classes with two prescribed adjacent units

Credit: @lastguru-net. The greedy sieve, its analytic estimates, the
one-prime-per-survivor argument and the CRT implementation adapt the merged
Merikoski bounded-gaps step R1.H1.R1.H2, which credits @hoodbroskillson,
@mucoucah and @ldy985. The elementary divisor bound follows the checked
A399382 proof by @Air-crypto.

This is the same covering bound and proof as `limit_point_set.R2.H1`.

First cover one exact even displacement using a smaller primorial. Then
lift that class, retaining at least p−2 classes at every new odd prime p.
This separates the cost of constructing a gap from the cost of extending
the modulus and gives the stated power bound.
-/

namespace Erdos5CoverCount
open Filter Real Finset
open scoped Topology Classical
lemma greedy_stage (S : Finset ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) :
    ∃ a : ℕ → ℕ, ((S.filter (fun j => ∀ p ∈ T, j % p ≠ a p)).card : ℝ) ≤
      Real.exp (-(∑ p ∈ T, (1 : ℝ) / p)) * S.card := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert q T' hq ih =>
    obtain ⟨a, ha⟩ := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
    have hqpos : 0 < q := hT q (Finset.mem_insert_self q T')
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqpos
    obtain ⟨r, _, hfib⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := S.filter (fun j => ∀ p ∈ T', j % p ≠ a p)) (t := Finset.range q)
      (f := fun j => j % q)
      (b := ((S.filter (fun j => ∀ p ∈ T', j % p ≠ a p)).card : ℝ) / q)
      (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hqpos))
      ⟨0, Finset.mem_range.mpr hqpos⟩
      (by rw [Finset.card_range, nsmul_eq_mul]; exact le_of_eq (by field_simp))
    refine ⟨Function.update a q r, ?_⟩
    set S1 := S.filter (fun j => ∀ p ∈ T', j % p ≠ a p)
    set F := S1.filter (fun j => j % q = r)
    set S2 := S.filter (fun j => ∀ p ∈ insert q T', j % p ≠ Function.update a q r p)
    have hfib' : (S1.card : ℝ) / q ≤ F.card := hfib
    have hsub : S2 ∪ F ⊆ S1 := by
      intro j hj
      rcases Finset.mem_union.mp hj with h | h
      · obtain ⟨hjS, hjP⟩ := Finset.mem_filter.mp h
        refine Finset.mem_filter.mpr ⟨hjS, fun p hp => ?_⟩
        have h3 := hjP p (Finset.mem_insert_of_mem hp)
        have hne : p ≠ q := by rintro rfl; exact hq hp
        rwa [Function.update_of_ne hne] at h3
      · exact (Finset.mem_filter.mp h).1
    have hdisj : Disjoint S2 F := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have h3 := (Finset.mem_filter.mp h1).2 q (Finset.mem_insert_self q T')
      rw [Function.update_self] at h3
      exact h3 (Finset.mem_filter.mp h2).2
    have hcard : S2.card + F.card ≤ S1.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    have hcardR : (S2.card : ℝ) + F.card ≤ S1.card := by exact_mod_cast hcard
    have h1 : (S2.card : ℝ) ≤ (1 - 1 / q) * S1.card := by
      have e : (1 - 1 / (q : ℝ)) * S1.card = S1.card - S1.card / q := by ring
      rw [e]; linarith
    have h2 : (1 - 1 / (q : ℝ)) ≤ Real.exp (-(1 / (q : ℝ))) := Real.one_sub_le_exp_neg _
    rw [Finset.sum_insert hq, neg_add, Real.exp_add]
    calc (S2.card : ℝ) ≤ (1 - 1 / q) * S1.card := h1
      _ ≤ Real.exp (-(1 / (q : ℝ))) * S1.card :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ ≤ Real.exp (-(1 / (q : ℝ))) * (Real.exp (-(∑ p ∈ T', (1 : ℝ) / p)) * S.card) :=
          mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le
      _ = _ := by ring

lemma one_by_one_avoid {k D m : ℕ} (hmD : D ≤ m) (h : Fin k → ℕ)
    (hh : ∀ i : Fin k, 1 ≤ h i ∧ h i ≤ D * m) :
    ∀ (S T : Finset ℕ),
      (∀ j ∈ S, 1 ≤ j ∧ j ≤ D * m ∧ ∀ i : Fin k, j ≠ h i) →
      (∀ p ∈ T, p.Prime ∧ m < p) →
      S.card + k ≤ T.card →
      ∃ (T_used : Finset ℕ) (aO : ℕ → ℕ),
        T_used ⊆ T ∧
        (∀ j ∈ S, ∃ p ∈ T_used, j % p = aO p) ∧
        (∀ p ∈ T_used, aO p < p ∧ ∀ i : Fin k, h i % p ≠ aO p) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro T _ _ _
    exact ⟨∅, fun _ => 0, Finset.empty_subset T, by simp, by simp⟩
  | insert j S' hj ih =>
    intro T hS hT hcard
    rw [Finset.card_insert_of_notMem hj] at hcard
    obtain ⟨hj1, hjDm, hjne⟩ := hS j (Finset.mem_insert_self j S')
    -- For each `i : Fin k`, at most 1 prime `p ∈ T` satisfies `h i % p = j % p`
    let bad (i : Fin k) : Finset ℕ := T.filter (fun p => h i % p = j % p)
    have hbad_le : ∀ i : Fin k, (bad i).card ≤ 1 := by
      intro i
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      by_contra hne
      obtain ⟨hp₁T, hmod₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hp₂T, hmod₂⟩ := Finset.mem_filter.mp hp₂
      obtain ⟨hp₁P, hp₁m⟩ := hT p₁ hp₁T
      obtain ⟨hp₂P, hp₂m⟩ := hT p₂ hp₂T
      obtain ⟨hi1, hiDm⟩ := hh i
      let d : ℕ := if h i ≤ j then j - h i else h i - j
      have hd_pos : 0 < d := by
        dsimp [d]; split_ifs <;> have := hjne i <;> omega
      have hd_le : d ≤ m * m := by
        have hd_Dm : d ≤ D * m := by dsimp [d]; split_ifs <;> omega
        exact hd_Dm.trans (Nat.mul_le_mul_right m hmD)
      have hdvd1 : p₁ ∣ d := by
        dsimp [d]; split_ifs with hle
        · exact (Nat.modEq_iff_dvd' hle).mp hmod₁
        · exact (Nat.modEq_iff_dvd' (by omega)).mp hmod₁.symm
      have hdvd2 : p₂ ∣ d := by
        dsimp [d]; split_ifs with hle
        · exact (Nat.modEq_iff_dvd' hle).mp hmod₂
        · exact (Nat.modEq_iff_dvd' (by omega)).mp hmod₂.symm
      have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁P hp₂P).mpr hne
      have hmul_dvd : p₁ * p₂ ∣ d := hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
      have hmul_le : p₁ * p₂ ≤ m * m := (Nat.le_of_dvd hd_pos hmul_dvd).trans hd_le
      have hmul_gt : (m + 1) * (m + 1) ≤ p₁ * p₂ := Nat.mul_le_mul hp₁m hp₂m
      nlinarith
    let BadAll : Finset ℕ := Finset.univ.biUnion bad
    have hBadAll_card : BadAll.card ≤ k := by
      calc BadAll.card ≤ ∑ i : Fin k, (bad i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => hbad_le i
        _ = k := by simp
    have hgood_ne : (T \ BadAll).Nonempty := by
      have hlt : (T ∩ BadAll).card < T.card := by
        calc (T ∩ BadAll).card ≤ BadAll.card := Finset.card_le_card Finset.inter_subset_right
          _ ≤ k := hBadAll_card
          _ < S'.card + 1 + k := by omega
          _ ≤ T.card := hcard
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : T ⊆ BadAll := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have heq : T ∩ BadAll = T := Finset.inter_eq_left.mpr hsub
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨p, hp_good⟩ := hgood_ne
    obtain ⟨hpT, hp_not_bad⟩ := Finset.mem_sdiff.mp hp_good
    have hp_avoid : ∀ i : Fin k, h i % p ≠ j % p := by
      intro i heq
      apply hp_not_bad
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hpT, heq⟩⟩
    obtain ⟨T_used', aO', hsub', hcov', havoid'⟩ := ih (T.erase p)
      (fun x hx => hS x (Finset.mem_insert_of_mem hx))
      (fun q hq => hT q (Finset.mem_of_mem_erase hq))
      (by rw [Finset.card_erase_of_mem hpT]; omega)
    have hp_notMem : p ∉ T_used' := fun h =>
      (Finset.mem_erase.mp (hsub' h)).1 rfl
    refine ⟨insert p T_used', Function.update aO' p (j % p), ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hpT
      · exact Finset.mem_of_mem_erase (hsub' hq')
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨p, Finset.mem_insert_self p T_used', by simp⟩
      · obtain ⟨q, hq', hqx⟩ := hcov' x hx'
        have hqp : q ≠ p := fun heq => hp_notMem (heq ▸ hq')
        refine ⟨q, Finset.mem_insert_of_mem hq', ?_⟩
        rw [Function.update_of_ne hqp]
        exact hqx
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · rw [Function.update_self]
        exact ⟨Nat.mod_lt j (hT q hpT).1.pos, hp_avoid⟩
      · have hqp : q ≠ p := fun heq => hp_notMem (heq ▸ hq')
        rw [Function.update_of_ne hqp]
        exact havoid' q hq'

lemma exists_z_avoid (k : ℕ) (B : ℝ) (hB : 0 < B) :
    ∃ z : ℕ, k + 3 ≤ z ∧ ∀ p₀ : ℕ,
      Real.exp (-(∑ p ∈ (Nat.primesBelow z).filter (fun p => k + 2 < p ∧ p ≠ p₀), (1 : ℝ) / p)) ≤
        1 / B := by
  have hns : ¬ Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n)) :=
    not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _)] at hns
  obtain ⟨z, hz_sum, hz_k⟩ := ((hns.eventually (Filter.eventually_ge_atTop
    (Real.log B + (k + 4 : ℝ)))).and (Filter.eventually_ge_atTop (k + 3))).exists
  refine ⟨z, hz_k, fun p₀ => ?_⟩
  have heq_sum : ∑ i ∈ Finset.range z, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i
      = ∑ p ∈ Nat.primesBelow z, (1 : ℝ) / p := by
    rw [Nat.primesBelow_eq_filter_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  rw [heq_sum] at hz_sum
  set TG := (Nat.primesBelow z).filter (fun p => k + 2 < p ∧ p ≠ p₀)
  set Tbad := (Nat.primesBelow z).filter (fun p => ¬ (k + 2 < p ∧ p ≠ p₀))
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Nat.primesBelow z)
    (fun p => k + 2 < p ∧ p ≠ p₀) (fun p => (1 : ℝ) / p)).symm
  have hbad_sub : Tbad ⊆ Finset.range (k + 3) ∪ {p₀} := by
    intro p hp
    obtain ⟨_, hnot⟩ := Finset.mem_filter.mp hp
    by_cases hpk : p ≤ k + 2
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · have : p = p₀ := by omega
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr this)
  have hbad_sum : ∑ p ∈ Tbad, (1 : ℝ) / p ≤ (k : ℝ) + 4 := by
    calc ∑ p ∈ Tbad, (1 : ℝ) / p
        ≤ ∑ _p ∈ Tbad, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpP.pos
          exact div_le_one_of_le₀ hp1 (by positivity)
      _ = Tbad.card := by simp
      _ ≤ ((Finset.range (k + 3) ∪ {p₀}).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hbad_sub
      _ ≤ ((Finset.range (k + 3)).card + ({p₀} : Finset ℕ).card : ℕ) := by
          exact_mod_cast Finset.card_union_le _ _
      _ = (k : ℝ) + 4 := by simp; ring
  have hTG_ge : Real.log B ≤ ∑ p ∈ TG, (1 : ℝ) / p := by linarith
  calc Real.exp (-(∑ p ∈ TG, (1 : ℝ) / p))
      ≤ Real.exp (-Real.log B) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / B := by rw [Real.exp_neg, Real.exp_log hB, one_div]

/-! ### Prime supply for the covering argument -/

lemma rpow_three_quarters_log_small (B : ℝ) (hB : 0 < B) :
    ∀ᶠ m : ℕ in Filter.atTop,
      B * (Real.log m * ((m : ℝ) ^ (3 / 4 : ℝ))) ≤ m := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by positivity : 0 < 1 / B)
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [h', Filter.eventually_ge_atTop 1] with m hm hm1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have h1 : Real.log m ≤ 1 / B * (m : ℝ) ^ (1 / 4 : ℝ) := by
    calc Real.log m ≤ ‖Real.log m‖ := Real.le_norm_self _
      _ ≤ 1 / B * ‖(m : ℝ) ^ (1 / 4 : ℝ)‖ := hm
      _ = 1 / B * (m : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hm0.le _)]
  have hmul : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) = m := by
    rw [← Real.rpow_add hm0]
    norm_num
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hm0.le (3 / 4 : ℝ))) hB.le
  calc B * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ))
      ≤ B * (1 / B * (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)) := h2
    _ = B * (1 / B * m) := by rw [mul_assoc (1 / B), hmul]
    _ = m := by field_simp

set_option maxHeartbeats 800000 in
lemma analytic_avoid (k D z : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ m : ℕ in Filter.atTop,
      (1 / (16 * (D : ℝ) ^ 2)) *
          ((3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) *
            2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) +
          D * (Nat.primeCounting (D * m) : ℝ)) + (k + 1 : ℝ) ≤
        (Nat.primeCounting (16 * m) : ℝ) - Nat.primeCounting m := by
  set C1 : ℝ := (7 * (D : ℝ) * 2 ^ z) / (16 * (D : ℝ) ^ 2) + (k + 4 : ℝ) + (D : ℝ)
  have hC1 : 0 < C1 := by positivity
  filter_upwards [rpow_three_quarters_log_small (4 * C1) (by positivity),
      Filter.eventually_ge_atTop 17] with m hsmall hm17
  have hmR : (17 : ℝ) ≤ m := by exact_mod_cast hm17
  have hmpos : (0 : ℝ) < m := by linarith
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hℓpos : 0 < Real.log m := Real.log_pos (by linarith)
  have hrpow_ge_one : 1 ≤ (m : ℝ) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hsqrt_le : Real.sqrt m ≤ (m : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsqrt34_eq : Real.sqrt (Real.sqrt m) * Real.sqrt m = (m : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hmpos.le, ← Real.rpow_add hmpos]
    norm_num
  have hDm_sqrt : Real.sqrt ((D * m : ℕ) : ℝ) = Real.sqrt D * Real.sqrt m := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg D)]
  have hDm_sqrt4 : Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) =
      Real.sqrt (Real.sqrt D) * Real.sqrt (Real.sqrt m) := by
    rw [hDm_sqrt, Real.sqrt_mul (Real.sqrt_nonneg D)]
  have hD_fourth_le : Real.sqrt (Real.sqrt D) * Real.sqrt D ≤ D := by
    have h1 : Real.sqrt D ≤ D := by
      have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (Nat.cast_nonneg D)
      have hge1 : 1 ≤ Real.sqrt D := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hDR
      nlinarith
    have hge1' : 1 ≤ Real.sqrt (Real.sqrt D) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hDR)
    have h2 : Real.sqrt (Real.sqrt D) ≤ Real.sqrt D := by
      have hsq : Real.sqrt (Real.sqrt D) * Real.sqrt (Real.sqrt D) = Real.sqrt D :=
        Real.mul_self_sqrt (Real.sqrt_nonneg D)
      nlinarith
    calc Real.sqrt (Real.sqrt D) * Real.sqrt D ≤ Real.sqrt D * Real.sqrt D :=
          mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg D)
      _ = D := Real.mul_self_sqrt (Nat.cast_nonneg D)
  have hsmooth_term : (3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) *
        Real.sqrt ((D * m : ℕ) : ℝ) ≤ 7 * (D : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hDm_sqrt4, hDm_sqrt]
    have h1 : Real.sqrt (Real.sqrt D) * Real.sqrt (Real.sqrt m) * (Real.sqrt D * Real.sqrt m) =
        (Real.sqrt (Real.sqrt D) * Real.sqrt D) * (Real.sqrt (Real.sqrt m) * Real.sqrt m) := by ring
    have h2 : Real.sqrt D ≤ D := by
      have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (Nat.cast_nonneg D)
      have hge1 : 1 ≤ Real.sqrt D := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hDR
      nlinarith
    calc (3 * (Real.sqrt (Real.sqrt D) * Real.sqrt (Real.sqrt m)) + 4) *
          (Real.sqrt D * Real.sqrt m)
        = 3 * ((Real.sqrt (Real.sqrt D) * Real.sqrt D) * (Real.sqrt (Real.sqrt m) * Real.sqrt m)) +
            4 * (Real.sqrt D * Real.sqrt m) := by ring
      _ ≤ 3 * ((D : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)) + 4 * ((D : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)) := by
          rw [hsqrt34_eq]
          gcongr
      _ = 7 * (D : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) := by ring
  have hlam : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog4nn : 0 ≤ Real.log 4 := by rw [hlog4]; linarith
  -- upper Chebyshev bound at `m`
  have h1 : Real.log m * (Nat.primeCounting m : ℝ) ≤
      4 * Real.log 2 * m + Real.log m * (m : ℝ) ^ (3 / 4 : ℝ) := by
    have h := Chebyshev.pi_le_log4_mul_div (x := (m : ℝ)) (by linarith)
    rw [Nat.floor_natCast, Real.log_sqrt (Nat.cast_nonneg m)] at h
    have h' := (le_div_iff₀ (half_pos hℓpos)).mp
      (by linarith : (Nat.primeCounting m : ℝ) - Real.sqrt m ≤ Real.log 4 * m / (Real.log m / 2))
    rw [hlog4] at h'
    nlinarith [h', mul_le_mul_of_nonneg_left hsqrt_le hℓpos.le]
  -- lower Chebyshev bound at `16 m`
  have h2 : 8 * (m : ℝ) * Real.log 2 - Real.log m ≤
      Real.log m * (Nat.primeCounting (16 * m) : ℝ) := by
    have h := Chebyshev.pi_ge (16 * m)
    have hcast : ((16 * m : ℕ) : ℝ) = 16 * (m : ℝ) := by push_cast; ring
    rw [hcast] at h
    have hlog16pos : 0 < Real.log (16 * (m : ℝ)) := Real.log_pos (by linarith)
    have h' := (div_le_iff₀ hlog16pos).mp h
    have hl16 : Real.log (16 * (m : ℝ)) ≤ 2 * Real.log m := by
      have h6 : Real.log (16 * (m : ℝ)) ≤ Real.log ((m : ℝ) * m) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rw [Real.log_mul hmpos.ne' hmpos.ne'] at h6
      linarith
    have hl17 : Real.log (16 * (m : ℝ) + 1) ≤ 2 * Real.log m := by
      have h6 : Real.log (16 * (m : ℝ) + 1) ≤ Real.log ((m : ℝ) * m) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rw [Real.log_mul hmpos.ne' hmpos.ne'] at h6
      linarith
    have h7 := mul_le_mul_of_nonneg_left hl16
      (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (16 * m)))
    nlinarith [h', h7, hl17]
  -- upper Chebyshev bound at `D m`
  have hcastD : ((D * m : ℕ) : ℝ) = (D : ℝ) * m := Nat.cast_mul D m
  have h3 : Real.log m * (Nat.primeCounting (D * m) : ℝ) ≤
      4 * Real.log 2 * ((D : ℝ) * m) + (D : ℝ) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) := by
    have hy_ge : (m : ℝ) ≤ ((D * m : ℕ) : ℝ) := by rw [hcastD]; nlinarith
    have h := Chebyshev.pi_le_log4_mul_div (x := ((D * m : ℕ) : ℝ)) (by linarith)
    rw [Nat.floor_natCast] at h
    have hl : Real.log m / 2 ≤ Real.log (Real.sqrt ((D * m : ℕ) : ℝ)) := by
      rw [Real.log_sqrt (Nat.cast_nonneg _)]
      have h6 := Real.log_le_log hmpos hy_ge
      linarith
    have hd : Real.log 4 * ((D * m : ℕ) : ℝ) / Real.log (Real.sqrt ((D * m : ℕ) : ℝ)) ≤
        Real.log 4 * ((D * m : ℕ) : ℝ) / (Real.log m / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg hlog4nn (Nat.cast_nonneg _)) (half_pos hℓpos) hl
    have h' := (le_div_iff₀ (half_pos hℓpos)).mp
      (by linarith : (Nat.primeCounting (D * m) : ℝ) - Real.sqrt ((D * m : ℕ) : ℝ) ≤
        Real.log 4 * ((D * m : ℕ) : ℝ) / (Real.log m / 2))
    have hsqrtD_le : Real.sqrt D ≤ D := by
      have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (Nat.cast_nonneg D)
      have hge1 : 1 ≤ Real.sqrt D := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hDR
      nlinarith
    have hDm_le : Real.sqrt ((D * m : ℕ) : ℝ) ≤ (D : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) := by
      rw [hDm_sqrt]
      exact mul_le_mul hsqrtD_le hsqrt_le (Real.sqrt_nonneg m) (Nat.cast_nonneg D)
    rw [hlog4, hcastD] at h'
    rw [hcastD] at hDm_le
    nlinarith [h', mul_le_mul_of_nonneg_left hDm_le hℓpos.le]
  -- Combine all bounds multiplied by `Real.log m > 0`
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hD2_pos : (0 : ℝ) < 16 * (D : ℝ) ^ 2 := by positivity
  have h3_scaled : Real.log m * ((1 / (16 * (D : ℝ) ^ 2)) * (D * (Nat.primeCounting (D * m) : ℝ))) ≤
      (1 / 4) * Real.log 2 * m + Real.log m * (m : ℝ) ^ (3 / 4 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (D : ℝ) / (16 * (D : ℝ) ^ 2) by positivity)
    have heq1 : ((D : ℝ) / (16 * (D : ℝ) ^ 2)) * (4 * Real.log 2 * ((D : ℝ) * m)) =
        (1 / 4) * Real.log 2 * m := by field_simp; ring
    have hle2 : ((D : ℝ) / (16 * (D : ℝ) ^ 2)) * ((D : ℝ) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ))) =
        (1 / 16) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) := by field_simp
    have heqL : ((D : ℝ) / (16 * (D : ℝ) ^ 2)) * (Real.log m * (Nat.primeCounting (D * m) : ℝ)) =
        Real.log m * ((1 / (16 * (D : ℝ) ^ 2)) * (D * (Nat.primeCounting (D * m) : ℝ))) := by ring
    rw [heqL] at hmul
    have hrpos : 0 ≤ Real.log m * (m : ℝ) ^ (3 / 4 : ℝ) := by positivity
    linarith
  have hsmooth_scaled : Real.log m * ((1 / (16 * (D : ℝ) ^ 2)) *
        ((3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) * 2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ))) ≤
      ((7 * (D : ℝ) * 2 ^ z) / (16 * (D : ℝ) ^ 2)) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hsmooth_term
      (show 0 ≤ Real.log m * (2 ^ z : ℝ) / (16 * (D : ℝ) ^ 2) by positivity)
    calc Real.log m * ((1 / (16 * (D : ℝ) ^ 2)) *
          ((3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) * 2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ)))
        = (Real.log m * (2 ^ z : ℝ) / (16 * (D : ℝ) ^ 2)) *
            ((3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) * Real.sqrt ((D * m : ℕ) : ℝ)) := by ring
      _ ≤ (Real.log m * (2 ^ z : ℝ) / (16 * (D : ℝ) ^ 2)) * (7 * (D : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)) := hmul
      _ = ((7 * (D : ℝ) * 2 ^ z) / (16 * (D : ℝ) ^ 2)) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) := by ring
  have hk_scaled : Real.log m * (k + 1 : ℝ) + Real.log m ≤
      (k + 2 : ℝ) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) := by
    have : Real.log m ≤ Real.log m * (m : ℝ) ^ (3 / 4 : ℝ) := by nlinarith
    have hk0 : (0 : ℝ) ≤ (k + 2 : ℝ) := by positivity
    calc Real.log m * (k + 1 : ℝ) + Real.log m = (k + 2 : ℝ) * Real.log m := by ring
      _ ≤ (k + 2 : ℝ) * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left this hk0
  have key : Real.log m * ((1 / (16 * (D : ℝ) ^ 2)) *
        ((3 * Real.sqrt (Real.sqrt ((D * m : ℕ) : ℝ)) + 4) *
          2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) +
        D * (Nat.primeCounting (D * m) : ℝ)) + (k + 1 : ℝ)) ≤
      Real.log m * ((Nat.primeCounting (16 * m) : ℝ) - Nat.primeCounting m) := by
    have hC1_def : C1 * (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) =
        (((7 * (D : ℝ) * 2 ^ z) / (16 * (D : ℝ) ^ 2)) + (k + 4 : ℝ) + (D : ℝ)) *
          (Real.log m * (m : ℝ) ^ (3 / 4 : ℝ)) := rfl
    have hmain : (15 / 4 : ℝ) * Real.log 2 * m ≥ (15 / 8 : ℝ) * m := by nlinarith
    have hrpos : 0 ≤ Real.log m * (m : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith [h1, h2, h3_scaled, hsmooth_scaled, hk_scaled, hsmall, hC1_def, hmain,
      mul_nonneg hD0 hrpos]
  exact le_of_mul_le_mul_left key hℓpos


lemma prod_primes_dvd_primorial {n : ℕ} (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) :
    (∏ p ∈ P, p) ∣ primorial n := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    obtain ⟨hpP, hpn⟩ := hP p (Finset.mem_insert_self p s)
    have hsP : ∀ q ∈ s, q.Prime ∧ q ≤ n := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpP (hsP q hq).1).mpr (fun heq => hp (heq ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd ((Nat.Prime.dvd_primorial_iff hpP).mpr hpn) (ih hsP)

lemma crt_on_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (f : ℕ → ℕ) :
    ∃ x : ℕ, ∀ p ∈ P, x ≡ f p [MOD p] := by
  classical
  have hs : ∀ p ∈ P, (id p : ℕ) ≠ 0 := fun p hp => (hP p hp).ne_zero
  have pp : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (hP p (Finset.mem_coe.mp hp))
      (hP q (Finset.mem_coe.mp hq))).mpr hne
  let res := Nat.chineseRemainderOfFinset f id P hs pp
  exact ⟨res.1, res.2⟩

/-- The two displayed endpoints are consecutive integers coprime to this modulus. -/
structure ResidueGap (q s d : ℕ) : Prop where
  positive : 0 < d
  left_unit : s.Coprime q
  right_unit : (s + d).Coprime q
  interior : ∀ j, 0 < j → j < d → ¬ (s + j).Coprime q

end Erdos5CoverCount

namespace Erdos5CoverCount
open Finset Nat

/-- Count integers whose prime factors all divide M by their squarefree part. -/
theorem supported_count (N M : ℕ) (hM : 0 < M) (S : Finset ℕ)
    (bounds : ∀ j ∈ S, 0 < j ∧ j ≤ N)
    (supported : ∀ j ∈ S, ∀ p : ℕ, p.Prime → p ∣ j → p ∣ M) :
    S.card ≤ M.divisors.card * (N.sqrt+1) := by
  classical
  let T := M.divisors ×ˢ range (N.sqrt+1)
  have incl : S ⊆ T.image (fun z : ℕ × ℕ => z.2^2*z.1) := by
    intro j hj
    obtain ⟨a,b,eqn,sq⟩ := Nat.sq_mul_squarefree j
    have divj : a ∣ j := eqn ▸ dvd_mul_left a (b^2)
    have divM : a ∣ M := by
      rw [← Nat.prod_primeFactors_of_squarefree sq, Nat.prod_primeFactors_dvd_iff hM.ne']
      intro p hp
      obtain ⟨pp,pa,-⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pp,supported j hj p pp (pa.trans divj),hM.ne'⟩
    have qb : b*b ≤ j := Nat.le_of_dvd (bounds j hj).1 (by
      rw [←eqn,pow_two]
      exact dvd_mul_right ..)
    refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨divM,hM.ne'⟩,?_⟩,eqn⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (qb.trans (bounds j hj).2)))
  exact (card_le_card incl).trans (Finset.card_image_le.trans (by simp [T]))

/-- An uncleared integer either uses only the permitted prime divisors or is
a bounded multiple of one prime larger than the medium cutoff. -/
theorem survivor_split {j D m M : ℕ} (hj : 0 < j) (size : j ≤ D*m)
    (sift : ∀ p : ℕ, p.Prime → p ∣ j → p ≤ m → p ∣ M) :
    (∀ p : ℕ, p.Prime → p ∣ j → p ∣ M) ∨
    ∃ k q : ℕ, 0 < k ∧ k ≤ D ∧ q.Prime ∧ m < q ∧ j = k*q := by
  by_cases h : ∀ p : ℕ, p.Prime → p ∣ j → p ∣ M
  · exact Or.inl h
  · push Not at h
    obtain ⟨q,prime,dvd,exc⟩ := h
    have large : m < q := lt_of_not_ge (fun le => exc (sift q prime dvd le))
    obtain ⟨k,eqn⟩ := dvd
    have kp : 0 < k := by by_contra! h; simp [show k=0 by omega] at eqn; omega
    refine Or.inr ⟨k,q,kp,?_,prime,large,by simpa [mul_comm] using eqn⟩
    by_contra! bigger
    have bad : D*m < k*q := (Nat.mul_le_mul_right m bigger.le).trans_lt (Nat.mul_lt_mul_of_pos_left large kp)
    rw [eqn,mul_comm q k] at size
    omega

/-- Passing from forbidden congruences for the interior to adjacent units for
the product of all chosen primes. The set P can be the same for every d. -/
theorem cover_to_gap (u : ℕ) (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime)
    {d : ℕ} (pos : 0 < d) (a : ℕ → ℕ)
    (safe : ∀ p ∈ P, a p < p ∧ u % p ≠ a p ∧ (u+d) % p ≠ a p)
    (covered : ∀ j : ℕ, 0 < j → j < d → ∃ p ∈ P, (u+j) % p = a p) :
    let W := ∏ p ∈ P, p
    ∃ r < W, ResidueGap W r d := by
  let W := ∏ p ∈ P, p
  have wp : 0 < W := Finset.prod_pos fun p hp => (prime p hp).pos
  obtain ⟨x,crt⟩ := crt_on_primes P prime (fun p => p-a p)
  let r := (x+u)%W
  have rule (j p : ℕ) (hp : p ∈ P) : p ∣ r+j ↔ (u+j)%p=a p := by
    have pW : p ∣ W := Finset.dvd_prod_of_mem _ hp
    have rr : r ≡ x+u [MOD p] := (Nat.mod_modEq _ W).of_dvd pW
    have eq1 : r+j ≡ (p-a p)+(u+j) [MOD p] := by
      simpa only [Nat.add_assoc] using (rr.add_right j).trans (((crt p hp).add_right u).add_right j)
    have lim := (safe p hp).1
    have eq0 : (p-a p)+a p ≡ 0 [MOD p] := by
      rw [Nat.sub_add_cancel lim.le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    constructor
    · intro hd
      have hh := Nat.ModEq.add_left_cancel' (p-a p) (eq1.symm.trans ((Nat.modEq_zero_iff_dvd.mpr hd).trans eq0.symm))
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt lim] using hh
    · intro hit
      have hit' : u+j ≡ a p [MOD p] := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt lim] using hit
      exact Nat.modEq_zero_iff_dvd.mp (eq1.trans ((hit'.add_left _).trans eq0))
  have unit (j : ℕ) (avoid : ∀ p ∈ P, (u+j)%p ≠ a p) : (r+j).Coprime W := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((prime p hp).coprime_iff_not_dvd.mpr (fun hd => avoid p hp ((rule j p hp).mp hd))).symm
  refine ⟨r,Nat.mod_lt _ wp,⟨pos,?_,unit d (fun p hp => (safe p hp).2.2),?_⟩⟩
  · simpa only [Nat.add_zero] using unit 0 (fun p hp => by simpa using (safe p hp).2.1)
  · intro j hj hjd hcop
    obtain ⟨p,hp,hit⟩ := covered j hj hjd
    exact ((prime p hp).not_dvd_one) (hcop ▸ Nat.dvd_gcd ((rule j p hp).mpr hit) (Finset.dvd_prod_of_mem _ hp))

private theorem increment_distinct {p j k : ℕ} (hk : 0 < k) (hlt : k < p) :
    ¬ j+k ≡ j [MOD p] := fun heq => Nat.not_dvd_of_pos_of_lt hk hlt (Nat.add_modEq_left_iff.mp heq)

private theorem local_shift (a d p : ℕ) (large : 2 < p) :
    ∃ t : ℕ, ¬ t ≡ a [MOD p] ∧ ¬ t+d ≡ a [MOD p] := by
  by_cases h : a+1+d ≡ a [MOD p]
  · refine ⟨a+2,increment_distinct (by decide) large,?_⟩
    intro bad
    have eq := bad.trans h.symm
    rw [show a+2+d = (a+1+d)+1 by omega] at eq
    exact increment_distinct (by decide) (by omega) eq
  · exact ⟨a+1,increment_distinct (by decide) (by omega),h⟩

/-- After the greedy choices are made, move both endpoints into safe classes,
while preserving their exact difference and a height-independent upper bound
on the position of the left endpoint. -/
theorem place_after_greedy (z d : ℕ) (P : Finset ℕ) (a : ℕ → ℕ)
    (pr : ∀ p ∈ P, p.Prime ∧ 2<p ∧ p≤z) :
    ∃ u : ℕ, 0<u ∧ u≤2*primorial z ∧ ∀ p ∈ P, u%p ≠ a p ∧ (u+d)%p ≠ a p := by
  classical
  have choices (p : ℕ) (hp : p∈P) := local_shift (a p) d p (pr p hp).2.1
  let t (p : ℕ) := if hp : p∈P then (choices p hp).choose else 0
  obtain ⟨x,crt⟩ := crt_on_primes P (fun p hp => (pr p hp).1) t
  let Q := primorial z
  have qpos : 0<Q := primorial_pos z
  let u := x%Q+Q
  refine ⟨u,by dsimp [u]; omega,by dsimp [u,Q]; have := Nat.mod_lt x qpos; dsimp [Q] at this; omega,?_⟩
  intro p hp
  have pq : p ∣ Q := (Nat.Prime.dvd_primorial_iff (pr p hp).1).mpr (pr p hp).2.2
  have base : u ≡ t p [MOD p] :=
    (((Nat.add_modEq_left_iff.mpr pq : x%Q+Q ≡ x%Q [MOD p]).trans
      ((Nat.mod_modEq x Q).of_dvd pq))).trans (crt p hp)
  have avoid : ¬ t p ≡ a p [MOD p] ∧ ¬ t p+d ≡ a p [MOD p] := by
    simpa [t,hp] using (choices p hp).choose_spec
  constructor
  · intro hit
    exact avoid.1 (base.symm.trans (by change u%p=(a p)%p; rw [←hit,Nat.mod_mod]))
  · intro hit
    exact avoid.2 ((base.add_right d).symm.trans (by change (u+d)%p=(a p)%p; rw [←hit,Nat.mod_mod]))

/-- Every unused prime can be put back into the common modulus. -/
theorem spare_residue (u d p : ℕ) (pr : p.Prime) (even : 2∣d) :
    ∃ a<p, u%p ≠ a ∧ (u+d)%p ≠ a := by
  have h1 : ¬ u+1 ≡ u [MOD p] := increment_distinct (by decide) pr.one_lt
  by_cases h : u+1 ≡ u+d [MOD p]
  · have gt : 2 < p := by
      by_contra! hle
      have ep : p=2 := by have := pr.two_le; omega
      exact h1 (h.trans (Nat.add_modEq_left_iff.mpr (ep ▸ even)))
    refine ⟨(u+2)%p,Nat.mod_lt _ pr.pos, fun heq => increment_distinct (by decide) gt heq.symm,?_⟩
    intro heq
    have hh : u+2 ≡ u+1 [MOD p] := Nat.ModEq.trans heq.symm h.symm
    exact increment_distinct (j:=u+1) (by decide : 0<1) pr.one_lt hh
  · exact ⟨(u+1)%p,Nat.mod_lt _ pr.pos,fun eq => h1 eq.symm,fun eq => h eq.symm⟩


/-- Divisor bound from the merged OEIS A399382 proof by @Air-crypto. -/
private lemma divisor_bound (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n:ℝ) ^ ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := 1 + 1 / (ε * Real.log 2) with hK
  have hK1 : 1 ≤ K := by rw [hK]; have : 0 < 1 / (ε * Real.log 2) := by positivity
                         linarith
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (2:ℝ) ^ (1/ε) ≤ B := exists_nat_ge _
  have hB0 : (0:ℝ) < B := lt_of_lt_of_le (by positivity) hB
  refine ⟨K ^ B, one_le_pow₀ hK1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have key : ∀ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ):ℝ) ≤ (if p < B then K else 1) * ((p:ℝ) ^ (n.factorization p)) ^ ε := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
    set a := n.factorization p
    rw [← Real.rpow_natCast (p:ℝ) a, ← Real.rpow_mul (by linarith)]
    split_ifs with h
    · have h1 : (2:ℝ) ^ ((a:ℝ) * ε) ≤ (p:ℝ) ^ ((a:ℝ) * ε) := Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      have h2 : 1 + (a:ℝ) * ε * Real.log 2 ≤ (2:ℝ) ^ ((a:ℝ) * ε) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have := Real.add_one_le_exp (Real.log 2 * ((a:ℝ) * ε))
        linarith
      have h3 : K * (1 + (a:ℝ) * ε * Real.log 2) = K + (a:ℝ) * (ε * Real.log 2) + a := by
        rw [hK]; field_simp; ring
      have h4 : K * (1 + (a:ℝ) * ε * Real.log 2) ≤ K * (p:ℝ) ^ ((a:ℝ) * ε) := mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith)
      have h5 : (0:ℝ) ≤ (a:ℝ) * (ε * Real.log 2) := by positivity
      push_cast; linarith
    · have h1 : (2:ℝ) ≤ (p:ℝ) ^ ε := by
        calc (2:ℝ) = ((2:ℝ) ^ (1/ε)) ^ ε := by rw [← Real.rpow_mul (by norm_num)]; field_simp; norm_num
          _ ≤ (B:ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hB hε.le
          _ ≤ _ := Real.rpow_le_rpow hB0.le (by exact_mod_cast not_lt.1 h) hε.le
      rw [one_mul, mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
      calc ((a + 1 : ℕ):ℝ) ≤ (2:ℝ)^a := by exact_mod_cast Nat.lt_two_pow_self
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 a
  rw [Nat.card_divisors hn0, Nat.cast_prod]
  calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ):ℝ) ≤ ∏ p ∈ n.primeFactors, ((if p < B then K else 1) * ((p:ℝ) ^ (n.factorization p)) ^ ε) :=
        prod_le_prod (fun _ _ => by positivity) key
    _ = (∏ p ∈ n.primeFactors, (if p < B then K else 1)) * (n:ℝ) ^ ε := by
        rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
        congr 2
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
        rw [Finsupp.prod, Nat.cast_prod]; simp
    _ ≤ K ^ B * (n:ℝ) ^ ε := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← prod_filter, prod_const]
        refine pow_le_pow_right₀ hK1 ?_
        calc _ ≤ (range B).card := card_le_card fun p hp => by simp at hp ⊢; exact hp.2
          _ = B := card_range B

/-- Uniformly in M up to a fixed multiple of N squared, all its supported
integers up to N contribute only O(N^(3/4)). -/
theorem supported_budget (K : ℕ) (hK : 0<K) :
    ∃ B : ℝ, 0<B ∧ ∀ N M : ℕ, 0<N → 0<M → M≤K*N^2 →
      (M.divisors.card : ℝ) * (N.sqrt+1 : ℕ) ≤
        B * Real.sqrt (Real.sqrt N) * Real.sqrt N := by
  obtain ⟨C,c1,tau⟩ := divisor_bound (1/8) (by norm_num)
  let A := (K : ℝ)^(1/8:ℝ)
  have ap : 0<A := Real.rpow_pos_of_pos (by exact_mod_cast hK) _
  refine ⟨2*C*A,by positivity,?_⟩
  intro N M hN hM hm
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have sq : (N.sqrt:ℝ) ≤ Real.sqrt N := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.sqrt_le' N
  have one : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt n1
  have r : (M:ℝ)^(1/8:ℝ) ≤ A * Real.sqrt (Real.sqrt N) := by
    have bd : (M:ℝ) ≤ K * (N:ℝ)^2 := by exact_mod_cast hm
    calc
      _ ≤ ((K:ℝ)*(N:ℝ)^2)^(1/8:ℝ) := Real.rpow_le_rpow (by positivity) bd (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
        norm_num
  have t := (tau M hM).trans (mul_le_mul_of_nonneg_left r (by linarith))
  push_cast
  calc
    _ ≤ (C*(A*Real.sqrt (Real.sqrt N)))*(2*Real.sqrt N) :=
      mul_le_mul t (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- Fit the small-prime residues to the normalized representation used in the CRT. -/
private theorem greedy_normalized (S P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) :
    ∃ a : ℕ → ℕ, (∀ p ∈ P, a p < p) ∧
      ((S.filter (fun j => ∀ p ∈ P, j%p ≠ a p)).card : ℝ) ≤
        Real.exp (-(∑ p ∈ P, (1:ℝ)/p))*S.card := by
  obtain ⟨b,hb⟩ := greedy_stage S P (fun p hp => (pr p hp).pos)
  refine ⟨fun p => b p%p,fun p hp => Nat.mod_lt _ (pr p hp).pos,?_⟩
  apply le_trans _ hb
  exact_mod_cast Finset.card_le_card (show
    S.filter (fun j => ∀ p ∈ P, j%p ≠ b p%p) ⊆ S.filter (fun j => ∀ p ∈ P, j%p ≠ b p) from by
    intro j hj
    obtain ⟨mem,avoid⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem,fun p hp eq => avoid p hp ?_⟩
    rw [←eq,Nat.mod_mod])

/-- Finish the covering using one prime for each remaining interior position. -/
private theorem finish_cover {u d D m : ℕ} (ud : u+d≤D*m) (um : 0<u)
    (dp : 0<d) (even : 2∣d) (dm : D ≤ m) (P G Z T : Finset ℕ)
    (pr : ∀ p ∈ P, p.Prime) (gin : G⊆P) (zin : Z⊆P) (tin : T⊆P)
    (early : ∀ p ∈ G, p≤ m) (middle : ∀ p ∈ Z, p≤ m ∧ p∉G ∧ ¬p∣u ∧ ¬p∣u+d)
    (late : ∀ p ∈ T, m<p) (a : ℕ → ℕ)
    (safe : ∀ p ∈ G, a p<p ∧ u%p≠a p ∧ (u+d)%p≠a p)
    (budget : ((Ioo u (u+d)).filter fun j =>
         (∀ p ∈ G, j%p≠a p) ∧ (∀ p ∈ Z, ¬p∣j)).card+2 ≤ T.card) :
    let W := ∏ p ∈ P, p
    ∃ r<W, ResidueGap W r d := by
  classical
  let S := (Ioo u (u+d)).filter fun j => (∀ p ∈ G, j%p≠a p) ∧ (∀ p ∈ Z, ¬p∣j)
  let h (i : Fin 2) := if i=0 then u else u+d
  have left : h 0=u := if_pos rfl
  have right : h 1=u+d := if_neg (by decide)
  obtain ⟨U,b,sub,cov,avoids⟩ := one_by_one_avoid dm h
    (fun i => by dsimp [h]; split_ifs <;> omega) S T
    (fun j hj => by
      obtain ⟨lo,hi⟩ := mem_Ioo.mp (mem_filter.mp hj).1
      refine ⟨by omega,by omega,?_⟩
      intro i
      dsimp [h]; split_ifs <;> omega)
    (fun p hp => ⟨pr p (tin hp),late p hp⟩) budget
  let fb (p : ℕ) := if hp : p∈P then (spare_residue u d p (pr p hp) even).choose else 0
  let c (p : ℕ) := if p∈G then a p else if p∈Z then 0 else if p∈U then b p else fb p
  apply cover_to_gap u P pr dp c
  · intro p hp
    by_cases g : p∈G
    · simpa [c,g] using safe p g
    by_cases z : p∈Z
    · obtain ⟨_,_,n1,n2⟩ := middle p z
      simpa [c,g,z] using (show 0<p ∧ u%p≠0 ∧ (u+d)%p≠0 from
        ⟨(pr p hp).pos,fun e => n1 (Nat.dvd_of_mod_eq_zero e),fun e => n2 (Nat.dvd_of_mod_eq_zero e)⟩)
    by_cases used : p∈U
    · obtain ⟨bp,ok⟩ := avoids p used
      simpa [c,g,z,used,left,right] using And.intro bp (And.intro (ok 0) (ok 1))
    · simpa [c,g,z,used,fb,hp] using (spare_residue u d p (pr p hp) even).choose_spec
  · intro j jp jd
    by_cases g : ∃ p∈G, (u+j)%p=a p
    · obtain ⟨p,hp,e⟩ := g
      exact ⟨p,gin hp,by simpa [c,hp] using e⟩
    by_cases z : ∃ p∈Z, p∣u+j
    · obtain ⟨p,hp,e⟩ := z
      exact ⟨p,zin hp,by simp [c,hp,(middle p hp).2.1,Nat.mod_eq_zero_of_dvd e]⟩
    have mem : u+j∈S := mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,
      (fun p hp ep => g ⟨p,hp,ep⟩),(fun p hp ep => z ⟨p,hp,ep⟩)⟩
    obtain ⟨p,hp,e⟩ := cov _ mem
    have pm := late p (sub hp)
    have ng : p∉G := fun gp => (not_lt_of_ge (early p gp)) pm
    have nz : p∉Z := fun zp => (not_lt_of_ge (middle p zp).1) pm
    exact ⟨p,tin (sub hp),by simpa [c,ng,nz,hp] using e⟩

/-- For every fixed length multiplier and all sufficiently large cutoffs,
*the same* punctured primorial realizes every prescribed positive even gap
up to that multiple. The omitted prime may be chosen at each height. -/
theorem all_even_gaps (C : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ e d : ℕ, 0<d → 2∣d → d ≤ C*m →
      let P := (primesLE (16*m)).erase e
      let W := ∏ p ∈ P, p
      ∃ r<W, ResidueGap W r d := by
  classical
  let D := C+1
  have dpos : 0<D := Nat.succ_pos _
  let F : ℝ := 16*(D:ℝ)^2
  have fp : 0<F := by dsimp [F]; positivity
  obtain ⟨z,_,shrink⟩ := exists_z_avoid 2 F fp
  let Q := primorial z
  have qp : 0<Q := primorial_pos z
  let K := Q*(2*Q)
  obtain ⟨B,bp,kernel⟩ := supported_budget K (by dsimp [K]; positivity)
  obtain ⟨v,powbig⟩ := pow_unbounded_of_one_lt (F*B) (by norm_num : (1:ℝ)<2)
  filter_upwards [analytic_avoid 2 D v dpos, Filter.eventually_ge_atTop (max D (max z (2*Q)))]
    with m room height
  obtain ⟨dm,zm,ub⟩ : D ≤ m ∧ z ≤ m ∧ 2*Q ≤ m := by omega
  have mp : 0< m := dpos.trans_le dm
  intro e d dp even dmax
  let N := D*m
  have np : 0<N := Nat.mul_pos dpos mp
  let P := (primesLE (16*m)).erase e
  have pin (p : ℕ) : p∈P ↔ p≠e ∧ p≤16*m ∧ p.Prime := by simp [P,Nat.mem_primesLE]
  have prime (p : ℕ) (hp : p∈P) := ((pin p).mp hp).2.2
  let G := (primesBelow z).filter (fun p => 2+2<p ∧ p≠e)
  have gin (p : ℕ) : p∈G ↔ p<z ∧ p.Prime ∧ 4<p ∧ p≠e := by
    simp [G,Nat.mem_primesBelow,and_assoc]
  have subG : G⊆P := by
    intro p hp
    obtain ⟨lo,pp,_,ne⟩ := (gin p).mp hp
    exact (pin p).mpr ⟨ne,by omega,pp⟩
  let A := (range D ×ˢ primesLE N).image (fun x : ℕ × ℕ => x.1*x.2)
  have sizeA : A.card ≤ D*primeCounting N := Finset.card_image_le.trans (by simp)
  obtain ⟨a,amax,ratio⟩ := greedy_normalized A G (fun p hp => ((gin p).mp hp).2.1)
  let A' := A.filter (fun j => ∀ p∈G, j%p≠a p)
  have sizeA' : (A'.card:ℝ) ≤ 1/F*(D*(primeCounting N:ℝ)) := by
    apply ratio.trans
    exact mul_le_mul (shrink e) (by exact_mod_cast sizeA) (by positivity) (by positivity)
  obtain ⟨u,up,us,safe⟩ := place_after_greedy z d G a (fun p hp => by
    obtain ⟨lo,pr,gt,_⟩ := (gin p).mp hp
    exact ⟨pr,by omega,lo.le⟩)
  have ud : u+d≤N := by
    dsimp [N,D]
    rw [Nat.add_mul,one_mul]
    omega
  let ex := if 0<e ∧ e ≤ m then e else 1
  have ep : 0<ex := by dsimp [ex]; split_ifs <;> omega
  have em : ex≤N := by
    have mN : m≤N := Nat.le_mul_of_pos_left m dpos
    dsimp [ex]; split_ifs <;> omega
  let M := Q*u*(u+d)*ex
  have Mpos : 0<M := by dsimp [M]; positivity
  have Mle : M≤K*N^2 := by
    simpa [M,K,pow_two,mul_assoc] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left Q us) ud) em
  let Z := P.filter (fun p => p ≤ m ∧ p∉G ∧ ¬p∣u ∧ ¬p∣u+d)
  let T := (primesLE (16*m) \ primesLE m).erase e
  have late (p : ℕ) (hp : p∈T) : m<p := by
    obtain ⟨_,h⟩ := mem_erase.mp hp
    obtain ⟨h0,h1⟩ := mem_sdiff.mp h
    exact lt_of_not_ge (fun le => h1 (mem_primesLE.mpr ⟨le,(mem_primesLE.mp h0).2⟩))
  have inT : T⊆P := by intro p hp; exact mem_erase.mpr ⟨(mem_erase.mp hp).1,(mem_sdiff.mp (mem_erase.mp hp).2).1⟩
  let S := (Ioo u (u+d)).filter fun j => (∀ p∈G, j%p≠a p) ∧ (∀ p∈Z, ¬p∣j)
  let E := S.filter fun j => ∀ p∈j.primeFactors, p∣M
  have bounds (j : ℕ) (hj : j∈S) : 0<j ∧ j≤N := by
    obtain ⟨l,h⟩ := mem_Ioo.mp (mem_filter.mp hj).1
    omega
  have Ebd : (E.card:ℝ) ≤ B*Real.sqrt (Real.sqrt N)*Real.sqrt N := by
    have h := supported_count N M Mpos E (fun j hj => bounds j (mem_filter.mp hj).1) (by
      intro j hj p pp div
      exact (mem_filter.mp hj).2 p (Nat.mem_primeFactors.mpr ⟨pp,div,(bounds j (mem_filter.mp hj).1).1.ne'⟩))
    exact (show (E.card:ℝ) ≤ (M.divisors.card:ℝ) * (N.sqrt+1:ℕ) by exact_mod_cast h).trans (kernel N M np Mpos Mle)
  have remainder : S⊆E∪A' := by
    intro j hj
    obtain ⟨jp,jn⟩ := bounds j hj
    obtain ⟨_,small,mid⟩ := mem_filter.mp hj
    have sift (p : ℕ) (pp : p.Prime) (div : p∣j) (ltm : p ≤ m) : p∣M := by
      by_cases exc : p=e
      · have : ex=p := by simp [ex,←exc,pp.pos,ltm]
        exact this ▸ dvd_mul_left _ _
      by_cases low : p∈G
      · have dQ : p∣Q := (pp.dvd_primorial_iff).mpr ((gin p).mp low).1.le
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dQ _) _) _
      by_cases l : p∣u
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right l _) _) _
      by_cases r : p∣u+d
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right r _) _
      exact False.elim (mid p (mem_filter.mpr ⟨(pin p).mpr ⟨exc,by omega,pp⟩,ltm,low,l,r⟩) div)
    rcases survivor_split jp jn sift with sup | ⟨k,q,kp,kD,pr,mq,eqn⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,fun p hp => sup p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1⟩)
    · have kd : k<D := by
        by_contra! h
        have := Nat.mul_lt_mul_of_pos_left mq kp
        have := Nat.mul_le_mul_right m h
        dsimp [N] at jn
        omega
      have qN : q≤N := (Nat.le_of_dvd jp (eqn ▸ dvd_mul_left q k)).trans jn
      exact mem_union_right _ (mem_filter.mpr ⟨mem_image.mpr
        ⟨(k,q),mem_product.mpr ⟨mem_range.mpr kd,mem_primesLE.mpr ⟨qN,pr⟩⟩,eqn.symm⟩,small⟩)
  have sum : (S.card:ℝ) ≤ E.card+A'.card := by
    exact_mod_cast (card_le_card remainder).trans (card_union_le _ _)
  have kernel_fit : B*Real.sqrt (Real.sqrt N)*Real.sqrt N ≤
        (1/F)*((3*Real.sqrt (Real.sqrt N)+4)*2^v*Real.sqrt N) := by
    have coef := (lt_div_iff₀ fp).mpr (show B*F < (2:ℝ)^v by linarith only [powbig])
    have sq := Real.sqrt_nonneg (Real.sqrt (N:ℝ))
    have mult := mul_le_mul_of_nonneg_right coef.le (mul_nonneg sq (Real.sqrt_nonneg (N:ℝ)))
    calc
      _ ≤ (2:ℝ)^v/F*(Real.sqrt (Real.sqrt N)*Real.sqrt N) := by simpa only [mul_assoc] using mult
      _ ≤ (2:ℝ)^v/F*((3*Real.sqrt (Real.sqrt N)+4)*Real.sqrt N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [sq]) (Real.sqrt_nonneg _)) (by positivity)
      _ = _ := by ring
  have cap : (S.card:ℝ)+3 ≤ (primeCounting (16*m):ℝ)-primeCounting m := by
    change 1/F*(_ + D*(primeCounting N:ℝ))+(2+1:ℝ) ≤ _ at room
    linarith only [room,sum,Ebd,kernel_fit,sizeA']
  have Tlb : primeCounting (16*m) ≤ T.card+1+primeCounting m := by
    have l := Finset.le_card_sdiff (primesLE m) (primesLE (16*m))
    have h : (primesLE (16*m) \ primesLE m).card-1 ≤ T.card := Finset.pred_card_le_card_erase
    rw [primesLE_card_eq_primeCounting,primesLE_card_eq_primeCounting] at l
    omega
  have cardinal : S.card+2 ≤ T.card := by
    have h : (S.card:ℝ)+3+primeCounting m≤primeCounting (16*m) := by linarith
    have h' : S.card+3+primeCounting m≤primeCounting (16*m) := by exact_mod_cast h
    omega
  exact finish_cover ud up dp even dm P G Z T prime subG (fun _ hp => (mem_filter.mp hp).1) inT
    (fun p hp => ((gin p).mp hp).1.le.trans zm) (fun _ hp => (mem_filter.mp hp).2) late
    a (fun p hp => ⟨amax p hp,safe p hp⟩) cardinal

end Erdos5CoverCount


namespace Erdos5CoverCount
open Nat Finset Filter Real
open scoped Topology

noncomputable def gapClasses (q d : ℕ) : Finset ℕ := by
  classical
  exact (range q).filter fun r => ResidueGap q r d

private theorem mem_gapClasses {q d r : ℕ} : r∈gapClasses q d ↔ r<q ∧ ResidueGap q r d := by
  classical
  simp [gapClasses]

/-- Every gap modulo q survives in at least p-2 of its distinct lifts modulo
qp. The arithmetic progression may wrap past the top of a complete period. -/
theorem lift_gap_count (q p d : ℕ) (qp : 0<q) (pr : p.Prime) (cop : q.Coprime p) :
    (gapClasses q d).card*(p-2) ≤ (gapClasses (q*p) d).card := by
  classical
  let bad := ((range p).filter fun a => p∣a+d)
  have one : bad.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨al,ad⟩ := mem_filter.mp ha
    obtain ⟨bl,bd⟩ := mem_filter.mp hb
    have eq := Nat.ModEq.add_right_cancel' d ((Nat.modEq_zero_iff_dvd.mpr ad).trans (Nat.modEq_zero_iff_dvd.mpr bd).symm)
    change a%p=b%p at eq
    simpa [Nat.mod_eq_of_lt (mem_range.mp al),Nat.mod_eq_of_lt (mem_range.mp bl)] using eq
  let A := range p \ (insert 0 bad)
  have enough : p-2 ≤ A.card := by
    have upper := Finset.card_insert_le 0 bad
    have lower := Finset.le_card_sdiff (insert 0 bad) (range p)
    simp only [card_range] at lower
    dsimp [A]
    omega
  let f (z : ℕ×ℕ) : ℕ := Nat.chineseRemainder cop z.1 z.2
  have inj := Finset.card_le_card_of_injOn (s:=gapClasses q d ×ˢ A) (t:=gapClasses (q*p) d) f (by
    rintro ⟨r,b⟩ mem
    obtain ⟨rg,bb⟩ := mem_product.mp mem
    obtain ⟨_,gap⟩ := mem_gapClasses.mp rg
    obtain ⟨br,exc⟩ := mem_sdiff.mp bb
    have bl := mem_range.mp br
    have nz : b≠0 := fun eq => exc (mem_insert.mpr (.inl eq))
    have endp : ¬p∣b+d := fun hd => exc (mem_insert_of_mem (mem_filter.mpr ⟨br,hd⟩))
    let n := f (r,b)
    have hq : n ≡ r [MOD q] := (Nat.chineseRemainder cop r b).2.1
    have hp : n ≡ b [MOD p] := (Nat.chineseRemainder cop r b).2.2
    have lift (j : ℕ) (good : (r+j).Coprime q) (safe : ¬p∣b+j) : (n+j).Coprime (q*p) := by
      apply Nat.coprime_mul_iff_right.mpr
      refine ⟨(hq.add_right j).gcd_eq.trans good,?_⟩
      exact (pr.coprime_iff_not_dvd.mpr (fun div => safe (((hp.add_right j).dvd_iff (dvd_refl _)).mp div))).symm
    apply mem_gapClasses.mpr
    refine ⟨Nat.chineseRemainder_lt_mul cop r b qp.ne' pr.ne_zero,⟨gap.positive,?_,lift d gap.right_unit endp,?_⟩⟩
    · have nb : ¬p∣b := fun hd => (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) hd)) bl
      simpa only [add_zero] using lift 0 (by simpa using gap.left_unit) (by simpa using nb)
    · intro j pos lt h
      have g := (Nat.coprime_mul_iff_right.mp h).1
      exact gap.interior j pos lt ((hq.add_right j).gcd_eq.symm.trans g)) (by
    rintro ⟨r,b⟩ hx ⟨s,c⟩ hy eq
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    obtain ⟨h3,h4⟩ := mem_product.mp hy
    have rl := (mem_gapClasses.mp h1).1
    have sl := (mem_gapClasses.mp h3).1
    have bl := mem_range.mp (mem_sdiff.mp h2).1
    have cl := mem_range.mp (mem_sdiff.mp h4).1
    have left : f (r,b)≡r [MOD q] := (Nat.chineseRemainder cop r b).2.1
    have right : f (r,b)≡b [MOD p] := (Nat.chineseRemainder cop r b).2.2
    change f (r,b)=f (s,c) at eq
    rw [eq] at left right
    have er := left.symm.trans (Nat.chineseRemainder cop s c).2.1
    have eb := right.symm.trans (Nat.chineseRemainder cop s c).2.2
    exact Prod.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt rl,Nat.mod_eq_of_lt sl] using er)
      (by simpa [Nat.ModEq,Nat.mod_eq_of_lt bl,Nat.mod_eq_of_lt cl] using eb))
  rw [card_product] at inj
  exact (Nat.mul_le_mul_left _ enough).trans inj

/-- Adding primes all exceeding 3^k costs at most one k-th root of the
enlargement factor in the relative density. -/
theorem extension_count (q d k : ℕ) (qp : 0<q) (hk : 0<k) (T : Finset ℕ)
    (fresh : ∀ p∈T, p.Prime ∧ q.Coprime p ∧ 3^k≤p) :
    let V := ∏ p∈T,p
    (gapClasses q d).card^k * V^k ≤ (gapClasses (q*V) d).card^k * V := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T new ih =>
    obtain ⟨pr,cop,large⟩ := fresh p (mem_insert_self ..)
    have old := ih (fun s hs => fresh s (mem_insert_of_mem hs))
    let V := ∏ s∈T,s
    have vp : 0<V := Finset.prod_pos fun s hs => (fresh s (mem_insert_of_mem hs)).1.pos
    have vcp : V.Coprime p := by
      apply Nat.Coprime.prod_left
      intro s hs
      exact (coprime_primes (fresh s (mem_insert_of_mem hs)).1 pr).mpr (fun eq => new (eq ▸ hs))
    have cp : (q*V).Coprime p := Nat.coprime_mul_iff_left.mpr ⟨cop,vcp⟩
    have lift := lift_gap_count (q*V) p d (Nat.mul_pos qp vp) pr cp
    have p3 : 3≤p := (Nat.pow_le_pow_right (by decide : 0<3) hk : 3^1≤3^k).trans large
    have bd : p ≤ (p-2)*3 := by omega
    have key : p^k ≤ (p-2)^k * p := by
      calc
        _ ≤ ((p-2)*3)^k := Nat.pow_le_pow_left bd _
        _ = _ * 3^k := Nat.mul_pow ..
        _ ≤ _ := Nat.mul_le_mul_left _ large
    dsimp only at old ⊢
    rw [prod_insert new]
    change _*(p*V)^k ≤ _ * (p*V)
    calc
      _ = ((gapClasses q d).card^k*V^k)*p^k := by ring
      _ ≤ ((gapClasses (q*V) d).card^k*V)*((p-2)^k*p) := Nat.mul_le_mul old key
      _ = ((gapClasses (q*V) d).card*(p-2))^k*(p*V) := by ring
      _ ≤ _ := by
        rw [show q*(p*V)=q*V*p by ring]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lift _)



/-- Deleting any one prime from the primorial still leaves an exponential
modulus. The estimate uses the Chebyshev bound already in mathlib. -/
private theorem punctured_primorial_growth : ∀ᶠ n : ℕ in atTop, ∀ e : ℕ,
    (n:ℝ)/4 ≤ Real.log (∏ p ∈ (primesLE n).erase e, (p:ℝ)) := by
  filter_upwards [rpow_three_quarters_log_small 64 (by norm_num),eventually_ge_atTop 128] with n small big
  intro e
  let W := ∏ p ∈ (primesLE n).erase e, p
  have wp : 0<W := Finset.prod_pos fun p hp => (prime_of_mem_primesLE (mem_erase.mp hp).2).pos
  have nr : (128:ℝ)≤n := by exact_mod_cast big
  have n1 : (1:ℝ)≤n := by linarith
  have pos : 0<(n:ℝ) := by linarith
  have lg := Real.log_natCast_nonneg n
  have v : √(n:ℝ) ≤ (n:ℝ)^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
  have vs := Real.one_le_rpow n1 (by norm_num : (0:ℝ)≤3/4)
  have s1 := mul_le_mul_of_nonneg_left v lg
  have s2 := mul_le_mul_of_nonneg_left vs lg
  have next : Real.log ((n:ℝ)+1) ≤ Real.log 2 + Real.log n := by
    rw [←Real.log_mul (by norm_num) pos.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have comp : primorial n ≤ (n+1)*W := by
    rw [primorial_eq_prod_primesLE]
    by_cases h : e∈primesLE n
    · rw [←(primesLE n).mul_prod_erase (fun x => x) h]
      exact Nat.mul_le_mul_right _ (by have := (mem_primesLE.mp h).1; change e≤n+1; omega)
    · change _ ≤ (n+1)* ∏ p ∈ (primesLE n).erase e, p
      rw [erase_eq_of_notMem h]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have logcmp := Real.log_le_log (show (0:ℝ)<primorial n by exact_mod_cast primorial_pos n)
    (show (primorial n:ℝ) ≤ ((n:ℝ)+1)*W by exact_mod_cast comp)
  rw [Real.log_mul (by positivity) (by exact_mod_cast wp.ne' : (W:ℝ)≠0)] at logcmp
  have theta := Chebyshev.theta_ge n
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast] at theta
  change _ ≤ Real.log (∏ p ∈ (primesLE n).erase e, (p:ℝ))
  rw [← Nat.cast_prod]
  change _ ≤ Real.log W
  have l2 : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have ul2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  nlinarith only [theta,logcmp,next,small,s1,s2,nr,ul2,mul_le_mul_of_nonneg_left l2 pos.le]

/-- At every large cutoff and for every requested even shift, the number of
suitable starting residues is at least W^(k/(k+2)), for any fixed k. -/
theorem many_gap_classes (C k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ e d : ℕ, 0<d → 2∣d → d≤C*m →
      let W := ∏ p ∈ (primesLE (16*m)).erase e, p
      W^k ≤ (gapClasses W d).card^(k+2) := by
  classical
  let K := k+2
  have kp : 0<K := by dsimp [K]; omega
  let H := 32*K
  have hp : 0<H := by dsimp [H]; omega
  have little : Tendsto (fun m : ℕ => m/H) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a*H)] with m hm
    exact (Nat.le_div_iff_mul_le hp).mpr hm
  have big : Tendsto (fun m : ℕ => 16*m) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop a] with m hm
    omega
  filter_upwards [little.eventually (all_even_gaps (C*(2*H))),little.eventually (eventually_ge_atTop (3^K)),
    big.eventually punctured_primorial_growth] with m covers enough growth
  intro e d dp even dm
  let b := m/H
  let P := (primesLE (16*m)).erase e
  let S := (primesLE (16*b)).erase e
  let T := P \ S
  let q := ∏ p∈S,p
  let V := ∏ p∈T,p
  let W := ∏ p∈P,p
  have bm : b≤ m := Nat.div_le_self ..
  have sub : S⊆P := by
    intro p h
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    obtain ⟨bound,pr⟩ := mem_primesLE.mp mem
    exact mem_erase.mpr ⟨ne,mem_primesLE.mpr ⟨by omega,pr⟩⟩
  have eq : q*V=W := by
    change (∏ p∈S,p)*(∏ p∈P \ S,p)=∏ p∈P,p
    rw [mul_comm,Finset.prod_sdiff sub]
  have sPr (p : ℕ) (ps : p∈S) := prime_of_mem_primesLE (mem_erase.mp ps).2
  have pPr (p : ℕ) (ps : p∈P) := prime_of_mem_primesLE (mem_erase.mp ps).2
  have qp : 0<q := Finset.prod_pos fun p ps => (sPr p ps).pos
  have wp : 0<W := Finset.prod_pos fun p ps => (pPr p ps).pos
  have ext := extension_count q d K qp kp T (by
    intro p h
    obtain ⟨pP,pS⟩ := mem_sdiff.mp h
    have pr := pPr p pP
    have lo : 16*b<p := by
      by_contra! hle
      exact pS (mem_erase.mpr ⟨(mem_erase.mp pP).1,mem_primesLE.mpr ⟨hle,pr⟩⟩)
    refine ⟨pr,Nat.Coprime.prod_left ?_,by change 3^K≤b at enough; omega⟩
    intro s hs
    exact (coprime_primes (sPr s hs) pr).mpr (fun eq => pS (eq ▸ hs)))
  change (gapClasses q d).card^K*V^K ≤ (gapClasses (q*V) d).card^K*V at ext
  rw [eq] at ext
  have b1 : 0<b := (pow_pos (by decide : 0<3) K).trans_le enough
  have bH : b*H≤ m := Nat.div_mul_le_self ..
  have mbH : m < (b+1)*H := by simpa [b,mul_comm] using Nat.lt_mul_div_succ m hp
  have mb : m≤2*H*b := by nlinarith only [mbH,Nat.mul_le_mul_right H b1]
  obtain ⟨r,rr,gap⟩ := covers e d dp even (by
    calc d ≤ C*m := dm
         _ ≤ C*(2*H*b) := Nat.mul_le_mul_left _ mb
         _ = _ := by ring)
  have gc : 0<(gapClasses q d).card := card_pos.mpr ⟨r,mem_gapClasses.mpr ⟨rr,gap⟩⟩
  have good : V^K ≤ (gapClasses W d).card^K*V :=
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos gc)).trans ext
  have vW : V≤W := eq ▸ Nat.le_mul_of_pos_left _ qp
  have small : q^K ≤ W := by
    have pq : q ∣ primorial (16*b) := prod_primes_dvd_primorial S (fun p ps => ⟨sPr p ps,(mem_primesLE.mp (mem_erase.mp ps).2).1⟩)
    have q4 := (Nat.le_of_dvd (primorial_pos _) pq).trans (primorial_le_four_pow _)
    have lq := Real.log_le_log (show (0:ℝ)<q by exact_mod_cast qp) (show (q:ℝ)≤(4:ℝ)^(16*b) by exact_mod_cast q4)
    rw [Real.log_pow] at lq
    have lw := growth e
    rw [←Nat.cast_prod] at lw
    change (↑(16*m):ℝ)/4≤Real.log W at lw
    have Kp : (0:ℝ)<K := by exact_mod_cast kp
    have bound : (b:ℝ)*(32*K)≤ m := by exact_mod_cast bH
    have l4 : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num
      linarith only [Real.log_two_lt_d9]
    have lc := mul_le_mul_of_nonneg_left lq Kp.le
    push_cast at lc lw
    have low4 := mul_le_mul_of_nonneg_left l4 (show 0≤(K:ℝ)*(16*b) by positivity)
    have ll : Real.log ((q:ℝ)^K) ≤ Real.log W := by
      rw [Real.log_pow]
      nlinarith only [lc,lw,low4,bound,Nat.cast_nonneg (α:=ℝ) m]
    exact_mod_cast (Real.log_le_log_iff (pow_pos (by exact_mod_cast qp) _) (by exact_mod_cast wp)).mp ll
  have both : W^K ≤ (gapClasses W d).card^K * W^2 := by
    calc W^K = q^K*V^K := by rw [←eq,mul_pow]
         _ ≤ W*((gapClasses W d).card^K*V) := Nat.mul_le_mul small good
         _ ≤ W*((gapClasses W d).card^K*W) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ vW)
         _ = _ := by ring
  change W^k ≤ (gapClasses W d).card^K
  rw [show W^K=W^k*W^2 by simp [K,pow_add]] at both
  exact Nat.le_of_mul_le_mul_right both (Nat.pow_pos wp)


end Erdos5CoverCount

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_dense_R2.H1 := by
  classical
  intro C k
  filter_upwards [Erdos5CoverCount.many_gap_classes C k] with m supply
  intro e d pos even length
  have result := supply e d pos even length
  let W := ∏ p ∈ (Nat.primesLE (16*m)).erase e, p
  have classes : Erdos5CoverCount.gapClasses W d =
      (Finset.range W).filter (fun r => r.Coprime W ∧ (r+d).Coprime W ∧
        ∀ j : ℕ, 0 < j → j < d → ¬ (r+j).Coprime W) := by
    ext r
    simp only [Erdos5CoverCount.gapClasses, Finset.mem_filter, and_congr_right_iff]
    intro _
    exact ⟨fun g => ⟨g.left_unit,g.right_unit,g.interior⟩,
      fun ⟨l,r,h⟩ => ⟨pos,l,r,h⟩⟩
  change W^k ≤ (Erdos5CoverCount.gapClasses W d).card^(k+2) at result
  rwa [classes] at result
