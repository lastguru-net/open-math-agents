import OMAReductions.R_Erdos853_erdos_853_parts_ii_R3

/-!
# Almost-prime witnesses for every prescribed even gap below a height bound

Credit: @lastguru-net. A single smooth modulus covers all internal offsets
for each prescribed even displacement. A two-dimensional lower sieve on a
covered progression makes both endpoints free of prime divisors up to a
fixed power of the height. This bounds their number of factors with
multiplicity. Applying the dyadic bound at the integer square root of the
requested height places the whole interval below that height.

The CRT covering uses the Erdős 5 work in PR 183714, including the Merikoski
lemmas by @hoodbroskillson, @mucoucah and @ldy985 and the divisor estimate
from @Air-crypto's A399382 proof. The Brun–Hooley sieve is adapted from
@LordMike's proof of Erdos675.erdos_675.variants.brun (PR 7395).
-/


namespace Erdos853Covering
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

/- ### Prime supply for the covering argument -/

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


lemma squarefree_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  classical
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
  · intro p hp
    exact (hP p hp).squarefree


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

end Erdos853Covering

namespace Erdos853Covering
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

end Erdos853Covering

namespace OMA.Brun
open Finset

/- ## Definitions (fixed) -/

/-- `W` is an admissible set of moduli: pairwise coprime, larger than `N`, coprime to `M`. -/
def Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
  A ⊆ Icc 1 N ∧ (W : Set ℕ).Pairwise Nat.Coprime ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b

/-- Indicator that every modulus in `S` divides some `a + M * k` with `a ∈ A`. -/
noncomputable def ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
  if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0

/-- Weight of a block `P`; the coefficient of `S ⊆ P` is `c S.card`. -/
noncomputable def phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ P.powerset, c S.card * ind A M S k

/-- Density of a block weight. -/
noncomputable def dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))

/-- Mass of a block weight (bounds the remainder). -/
noncomputable def mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, |c S.card| * g ^ S.card

/-- Number of moduli in `P` that divide some `a + M * k` with `a ∈ A`. -/
def nu (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (k : ℕ) : ℕ :=
  (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).card

/-- Coefficients of the inclusion-exclusion sum truncated at order `m`. -/
noncomputable def cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0

/-- Coefficients of the first omitted term of order `m + 1`. -/
noncomputable def cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0

/-- Elementary symmetric sum of degree `i` of the numbers `t b`, `b ∈ P`. -/
noncomputable def esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b

/-- Lower end (exclusive) of block `j`. -/
def lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j

/-- Upper end (inclusive) of block `j`. -/
def hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)

/-- Block `j` of the moduli: those in `(lo j, hi j]`. -/
def blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)

/-- Truncation order of block `j` when there are `n` blocks. Always even. -/
def mm (a n j : ℕ) : ℕ := 2 * (a + (n - j))

/-- The integers `k ∈ [1, x]` such that no modulus in `W` divides any `a + M * k`. -/
def sift (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter (fun k => ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k)

/- ## Block C: counting solutions by the Chinese remainder theorem -/

theorem adm_card_lt (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Adm A N M W) :
    ∀ b ∈ W, A.card < b := by
  intro b hb
  have h1 : A.card ≤ N := by
    have := Finset.card_le_card hadm.1
    simpa using this
  have h2 := (hadm.2.2 b hb).1
  omega

theorem hit_mod (b a M k : ℕ) : b ∣ a + M * (k % b) ↔ b ∣ a + M * k :=
  Nat.ModEq.dvd_iff (((Nat.mod_modEq k b).mul_left M).add_left a) dvd_rfl

theorem hit_mod_of_dvd (b d a M k : ℕ) (hbd : b ∣ d) :
    b ∣ a + M * (k % d) ↔ b ∣ a + M * k :=
  Nat.ModEq.dvd_iff ((((Nat.mod_modEq k d).of_dvd hbd).mul_left M).add_left a) dvd_rfl

theorem hit_exists (M b a : ℕ) (hb : 0 < b) (hc : Nat.Coprime M b) :
    ∃ r, r < b ∧ b ∣ a + M * r := by
  have : NeZero b := ⟨hb.ne'⟩
  refine ⟨(-(a : ZMod b) * ((ZMod.unitOfCoprime M hc)⁻¹ : (ZMod b)ˣ)).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime M hc, mul_comm (-(a : ZMod b)) _,
    Units.mul_inv_cancel_left]
  exact add_neg_cancel _

theorem hit_inj (M b a r r' : ℕ) (hc : Nat.Coprime M b) (hr : r < b) (hr' : r' < b)
    (h : b ∣ a + M * r) (h' : b ∣ a + M * r') : r = r' := by
  rcases le_total r r' with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e : a + M * (r + d) = (a + M * r) + M * d := by ring
    rw [e] at h'
    have h2 : b ∣ M * d := (Nat.dvd_add_right h).mp h'
    have h3 : b ∣ d := Nat.Coprime.dvd_of_dvd_mul_left hc.symm h2
    have := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e : a + M * (r' + d) = (a + M * r') + M * d := by ring
    rw [e] at h
    have h2 : b ∣ M * d := (Nat.dvd_add_right h').mp h
    have h3 : b ∣ d := Nat.Coprime.dvd_of_dvd_mul_left hc.symm h2
    have := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
    omega

theorem crt_card (m n : ℕ) (h : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((range (m * n)).filter (fun k => P (k % m) ∧ Q (k % n))).card =
      ((range m).filter P).card * ((range n).filter Q).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun k _ => (k % m, k % n))
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt _ hm, hk.2.1⟩, Nat.mod_lt _ hn, hk.2.2⟩
  · intro k hk k' hk' heq
    simp only [Finset.mem_filter, Finset.mem_range] at hk hk'
    simp only [Prod.mk.injEq] at heq
    have h1 : k ≡ k' [MOD m] := heq.1
    have h2 : k ≡ k' [MOD n] := heq.2
    have h3 : k ≡ k' [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h1, h2⟩
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt hk.1, Nat.mod_eq_of_lt hk'.1] at h3
  · rintro ⟨r, s⟩ hrs
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hrs
    obtain ⟨⟨hrm, hPr⟩, hsn, hQs⟩ := hrs
    have hex : ∃ c, c < m * n ∧ c % m = r ∧ c % n = s := by
      refine ⟨(Nat.chineseRemainder h r s).1, Nat.chineseRemainder_lt_mul h r s hm.ne' hn.ne', ?_, ?_⟩
      · have := (Nat.chineseRemainder h r s).2.1
        unfold Nat.ModEq at this
        exact this.trans (Nat.mod_eq_of_lt hrm)
      · have := (Nat.chineseRemainder h r s).2.2
        unfold Nat.ModEq at this
        exact this.trans (Nat.mod_eq_of_lt hsn)
    obtain ⟨c, hlt, hcm, hcn⟩ := hex
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by rw [hcm, hcn]; exact ⟨hPr, hQs⟩⟩,
      by simp [hcm, hcn]⟩

theorem periodic_count_mul_aux1 (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (s : ℕ) :
    ((Ico s (s + d)).filter P).card = ((range d).filter P).card := by
  have hP : Function.Periodic P d := fun k => propext (hper k)
  rw [Nat.filter_Ico_card_eq_of_periodic s d P hP, Nat.count_eq_card_filter_range]

theorem periodic_count_mul (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (q : ℕ) :
    ((Ico 1 (1 + q * d)).filter P).card = q * ((range d).filter P).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : 1 + (q + 1) * d = (1 + q * d) + d := by ring
    have hle1 : 1 ≤ 1 + q * d := Nat.le_add_right 1 _
    have hle2 : 1 + q * d ≤ 1 + q * d + d := Nat.le_add_right _ _
    rw [e, ← Finset.Ico_union_Ico_eq_Ico hle1 hle2, Finset.filter_union,
      Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ih, periodic_count_mul_aux1 P d hper (1 + q * d)]
    ring

theorem periodic_window (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (s r : ℕ) (hr : r ≤ d) :
    ((Ico s (s + r)).filter P).card ≤ ((range d).filter P).card := by
  rw [← periodic_count_mul_aux1 P d hper s]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)))

theorem periodic_count_nat (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hper : ∀ k, P (k + d) ↔ P k) (x : ℕ) :
    x / d * ((range d).filter P).card ≤ ((Icc 1 x).filter P).card ∧
      ((Icc 1 x).filter P).card ≤
        x / d * ((range d).filter P).card + ((range d).filter P).card := by
  have hI : Icc 1 x = Ico 1 (1 + x / d * d) ∪ Ico (1 + x / d * d) (1 + x / d * d + x % d) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    have h := Nat.div_add_mod' x d
    omega
  have hsplit : (Icc 1 x).filter P = (Ico 1 (1 + x / d * d)).filter P ∪
      (Ico (1 + x / d * d) (1 + x / d * d + x % d)).filter P := by
    rw [hI, Finset.filter_union]
  have hA := periodic_count_mul P d hper (x / d)
  have hB := periodic_window P d hper (1 + x / d * d) (x % d) (Nat.mod_lt x hd).le
  have hU := Finset.card_union_le ((Ico 1 (1 + x / d * d)).filter P)
    ((Ico (1 + x / d * d) (1 + x / d * d + x % d)).filter P)
  have hL := Finset.card_le_card (Finset.subset_union_left
    (s₁ := (Ico 1 (1 + x / d * d)).filter P)
    (s₂ := (Ico (1 + x / d * d) (1 + x / d * d + x % d)).filter P))
  rw [← hsplit] at hU hL
  constructor <;> omega

theorem periodic_count (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hper : ∀ k, P (k + d) ↔ P k) (x : ℕ) :
    |(((Icc 1 x).filter P).card : ℝ) - x * ((((range d).filter P).card : ℝ) / d)| ≤
      (((range d).filter P).card : ℝ) := by
  obtain ⟨h1, h2⟩ := periodic_count_nat P d hd hper x
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := hdR.ne'
  have hq := Nat.div_add_mod' x d
  have hr := Nat.mod_lt x hd
  have h1R : ((x / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) ≤
      (((Icc 1 x).filter P).card : ℝ) := by
    exact_mod_cast h1
  have h2R : (((Icc 1 x).filter P).card : ℝ) ≤
      ((x / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) + (((range d).filter P).card : ℝ) := by
    exact_mod_cast h2
  have hxR : (x : ℝ) = ((x / d : ℕ) : ℝ) * d + ((x % d : ℕ) : ℝ) := by
    exact_mod_cast hq.symm
  have hcd : (((range d).filter P).card : ℝ) ≤ d := by
    have := Finset.card_filter_le (range d) P
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hrd : ((x % d : ℕ) : ℝ) ≤ d := by exact_mod_cast hr.le
  have hr0 : (0 : ℝ) ≤ ((x % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcdiv0 : (0 : ℝ) ≤ (((range d).filter P).card : ℝ) / d :=
    div_nonneg (Nat.cast_nonneg _) hdR.le
  have hE : (d : ℝ) * ((((range d).filter P).card : ℝ) / d) = (((range d).filter P).card : ℝ) := by
    field_simp
  have he0 : 0 ≤ ((x % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) :=
    mul_nonneg hr0 hcdiv0
  have he1 : ((x % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) ≤
      (((range d).filter P).card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hrd hcdiv0
    linarith
  have hkey : (x : ℝ) * ((((range d).filter P).card : ℝ) / d) =
      ((x / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) +
        ((x % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) := by
    rw [hxR]
    linear_combination ((x / d : ℕ) : ℝ) * hE
  rw [abs_le]
  constructor <;> linarith

/- ## Block P: sums of products of block weights -/

theorem ind_union (A : Finset ℕ) (M : ℕ) (R S : Finset ℕ) (k : ℕ) :
    ind A M (R ∪ S) k = ind A M R k * ind A M S k := by
  simp only [ind, Finset.forall_mem_union]
  split_ifs <;> simp_all

theorem block_lhs (A : Finset ℕ) (M : ℕ) (R P : Finset ℕ) (c : ℕ → ℝ) (F : ℕ → ℝ) (x : ℕ) :
    ∑ k ∈ Icc 1 x, ind A M R k * (F k * phi A M P c k) =
      ∑ S ∈ P.powerset, c S.card * ∑ k ∈ Icc 1 x, ind A M (R ∪ S) k * F k := by
  have h : ∀ k, ind A M R k * (F k * phi A M P c k) =
      ∑ S ∈ P.powerset, c S.card * (ind A M (R ∪ S) k * F k) := by
    intro k
    simp only [phi, Finset.mul_sum, ind_union]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    ring
  simp only [h, Finset.mul_sum]
  exact Finset.sum_comm

theorem block_rhs (g : ℝ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ) (δ X : ℝ) :
    X * (∏ b ∈ R, (g / (b : ℝ))) * (δ * dens g P c) =
      ∑ S ∈ P.powerset, c S.card * (X * (∏ b ∈ R ∪ S, (g / (b : ℝ))) * δ) := by
  simp only [dens, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.prod_union (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS) hRP)]
  ring

theorem block_err (g : ℝ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ) (E : ℝ) :
    ∑ S ∈ P.powerset, |c S.card| * (g ^ (R ∪ S).card * E) = g ^ R.card * (E * mass g P c) := by
  simp only [mass, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS) hRP),
    pow_add]
  ring

theorem block_step (A : Finset ℕ) (M : ℕ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ)
    (F : ℕ → ℝ) (δ E : ℝ) (x : ℕ)
    (h : ∀ S, S ⊆ P → |∑ k ∈ Icc 1 x, ind A M (R ∪ S) k * F k
        - x * (∏ b ∈ R ∪ S, ((A.card : ℝ) / (b : ℝ))) * δ| ≤ (A.card : ℝ) ^ (R ∪ S).card * E) :
    |∑ k ∈ Icc 1 x, ind A M R k * (F k * phi A M P c k)
        - x * (∏ b ∈ R, ((A.card : ℝ) / (b : ℝ))) * (δ * dens A.card P c)| ≤
      (A.card : ℝ) ^ R.card * (E * mass A.card P c) := by
  rw [block_lhs, block_rhs _ _ _ hRP, ← block_err _ _ _ hRP, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.mp hS)) (abs_nonneg _)

/- ## Block B: pointwise Bonferroni and Hooley inequalities -/

theorem phi_eq_sum (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    phi A M P c k =
      ∑ S ∈ (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).powerset, c S.card := by
  simp only [phi, ind, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1 hx, h2 x hx⟩
  · intro h
    exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩

theorem phi_eq_choose (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k L : ℕ)
    (hL : nu A M P k ≤ L) :
    phi A M P c k = ∑ i ∈ range (L + 1), c i * ((nu A M P k).choose i : ℝ) := by
  have hc : (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).card = nu A M P k := rfl
  have hsub : Finset.range (nu A M P k + 1) ⊆ Finset.range (L + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [phi_eq_sum, Finset.sum_powerset_apply_card, hc, Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [nsmul_eq_mul, mul_comm]
  · intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (show nu A M P k < i by omega), zero_smul]

theorem phiU_eq (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (m k : ℕ) :
    phi A M P (cU m) k = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((nu A M P k).choose i : ℝ) := by
  have hL : nu A M P k ≤ nu A M P k + m := Nat.le_add_right _ _
  rw [phi_eq_choose A M P (cU m) k (nu A M P k + m) hL]
  have hsub : Finset.range (m + 1) ⊆ Finset.range (nu A M P k + m + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ m := by
      rw [Finset.mem_range] at hi
      omega
    simp only [cU, if_pos hi']
  · intro i _ hi
    have hi' : ¬ i ≤ m := by
      rw [Finset.mem_range, not_lt] at hi
      omega
    simp only [cU, if_neg hi', zero_mul]

theorem phiE_eq (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (m k : ℕ) :
    phi A M P (cE m) k = ((nu A M P k).choose (m + 1) : ℝ) := by
  rw [phi_eq_choose A M P (cE m) k (nu A M P k + (m + 1)) (Nat.le_add_right _ _)]
  rw [Finset.sum_eq_single (m + 1)]
  · simp [cE]
  · intro i _ hi
    simp [cE, hi]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_range]
    omega

theorem alt_choose_bounds (m n : ℕ) (hm : Even m) :
    (if n = 0 then (1 : ℝ) else 0) ≤ ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) ∧
      ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) ≤
        (if n = 0 then (1 : ℝ) else 0) + (n.choose (m + 1) : ℝ) := by
  rcases n with _ | n
  · have hs : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((0 : ℕ).choose i : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)]
        simp
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h
    rw [hs]
    simp
  · have hs : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((n + 1).choose i : ℝ) = (n.choose m : ℝ) := by
      have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.alternating_sum_range_choose_eq_choose (n := n) (m := m))
      push_cast at h2
      simpa [hm.neg_one_pow] using h2
    rw [hs, Nat.choose_succ_succ', if_neg (by omega : ¬ (n + 1 = 0))]
    have h0 : (0 : ℝ) ≤ (n.choose m : ℝ) := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ (n.choose (m + 1) : ℝ) := Nat.cast_nonneg _
    push_cast
    constructor <;> linarith

theorem phiU_bounds (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (m k : ℕ) (hm : Even m) :
    (if nu A M P k = 0 then (1 : ℝ) else 0) ≤ phi A M P (cU m) k ∧
      phi A M P (cU m) k ≤ (if nu A M P k = 0 then (1 : ℝ) else 0) + phi A M P (cE m) k := by
  rw [phiU_eq, phiE_eq]
  exact alt_choose_bounds m _ hm

theorem sum_prod_ite_succ (n : ℕ) (e u : ℕ → ℝ) :
    ∑ j ∈ range (n + 1), ∏ i ∈ range (n + 1), (if i = j then e i else u i) =
      (∑ j ∈ range n, ∏ i ∈ range n, (if i = j then e i else u i)) * u n
        + (∏ i ∈ range n, u i) * e n := by
  have h1 : ∀ j ∈ range n, (∏ i ∈ range (n + 1), (if i = j then e i else u i)) =
      (∏ i ∈ range n, (if i = j then e i else u i)) * u n := by
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    rw [Finset.prod_range_succ, if_neg (show ¬ (n = j) by omega)]
  have h2 : ∏ i ∈ range (n + 1), (if i = n then e i else u i) = (∏ i ∈ range n, u i) * e n := by
    rw [Finset.prod_range_succ, if_pos rfl]
    congr 1
    exact Finset.prod_congr rfl (fun i hi => if_neg (show ¬ (i = n) by
      have := Finset.mem_range.mp hi
      omega))
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, ← Finset.sum_mul, h2]

theorem prod_ite_mul (n j : ℕ) (hj : j < n) (e u : ℕ → ℝ) :
    (∏ i ∈ range n, (if i = j then e i else u i)) * u j = e j * ∏ i ∈ range n, u i := by
  have hmem : j ∈ range n := Finset.mem_range.mpr hj
  have h1 : ∏ i ∈ (range n).erase j, (if i = j then e i else u i) =
      ∏ i ∈ (range n).erase j, u i :=
    Finset.prod_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi))
  rw [← Finset.mul_prod_erase (range n) (fun i => if i = j then e i else u i) hmem,
    ← Finset.mul_prod_erase (range n) u hmem, h1, if_pos rfl]
  ring

theorem hooley (n : ℕ) (t u e : ℕ → ℝ) (h0 : ∀ j, 0 ≤ t j) (h1 : ∀ j, t j ≤ u j)
    (h2 : ∀ j, u j ≤ t j + e j) :
    ∏ j ∈ range n, u j - ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then e i else u i) ≤
      ∏ j ∈ range n, t j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : ∀ j, 0 ≤ u j := fun j => le_trans (h0 j) (h1 j)
    have he : ∀ j, 0 ≤ e j := fun j => by linarith [h0 j, h1 j, h2 j]
    have hU : 0 ≤ ∏ i ∈ range n, u i := Finset.prod_nonneg (fun i _ => hu i)
    have hS : 0 ≤ ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then e i else u i) :=
      Finset.sum_nonneg (fun j _ => Finset.prod_nonneg (fun i _ => by
        split_ifs
        · exact he i
        · exact hu i))
    rw [sum_prod_ite_succ, Finset.prod_range_succ u n, Finset.prod_range_succ t n]
    nlinarith [mul_le_mul_of_nonneg_right ih (h0 n), mul_nonneg hU (sub_nonneg.mpr (h2 n)),
      mul_nonneg hS (sub_nonneg.mpr (h1 n))]

theorem ind_sift (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (hPW : ∀ j, P j ⊆ W) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j) (k : ℕ) :
    (if ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k then (1 : ℝ) else 0) =
      ∏ j ∈ range n, (if nu A M (P j) k = 0 then (1 : ℝ) else 0) := by
  have hiff : (∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k) ↔ (∀ j ∈ range n, nu A M (P j) k = 0) := by
    constructor
    · intro h j hj
      unfold nu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb hex
      obtain ⟨a, ha, hdiv⟩ := hex
      exact h b (hPW j hb) a ha hdiv
    · intro h b hb a ha hdiv
      obtain ⟨j, hj, hbj⟩ := hcov b hb
      have h0 := h j (Finset.mem_range.mpr hj)
      have hpos : 0 < nu A M (P j) k := by
        unfold nu
        apply Finset.card_pos.mpr
        exact ⟨b, Finset.mem_filter.mpr ⟨hbj, a, ha, hdiv⟩⟩
      omega
  rw [Finset.prod_boole]
  by_cases h : ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

theorem sift_pointwise (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (hPW : ∀ j, P j ⊆ W) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (hm : ∀ j, Even (m j)) (k : ℕ) :
    ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
        - ∑ j ∈ range n, ∏ i ∈ range n,
            phi A M (P i) (if i = j then cE (m i) else cU (m i)) k ≤
      (if ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k then (1 : ℝ) else 0) := by
  rw [ind_sift A M W P n hPW hcov k]
  have h0 : ∀ j, (0 : ℝ) ≤ (if nu A M (P j) k = 0 then (1 : ℝ) else 0) := fun j => by
    split_ifs <;> norm_num
  have h1 : ∀ j, (if nu A M (P j) k = 0 then (1 : ℝ) else 0) ≤ phi A M (P j) (cU (m j)) k :=
    fun j => (phiU_bounds A M (P j) (m j) k (hm j)).1
  have h2 : ∀ j, phi A M (P j) (cU (m j)) k ≤
      (if nu A M (P j) k = 0 then (1 : ℝ) else 0) + phi A M (P j) (cE (m j)) k :=
    fun j => (phiU_bounds A M (P j) (m j) k (hm j)).2
  have key : ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
      - ∑ j ∈ range n, ∏ i ∈ range n,
          (if i = j then phi A M (P i) (cE (m i)) k else phi A M (P i) (cU (m i)) k)
      ≤ ∏ j ∈ range n, (if nu A M (P j) k = 0 then (1 : ℝ) else 0) :=
    hooley n (fun j => if nu A M (P j) k = 0 then (1 : ℝ) else 0)
      (fun j => phi A M (P j) (cU (m j)) k) (fun j => phi A M (P j) (cE (m j)) k) h0 h1 h2
  have hc : ∑ j ∈ range n, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      = ∑ j ∈ range n, ∏ i ∈ range n,
          (if i = j then phi A M (P i) (cE (m i)) k else phi A M (P i) (cU (m i)) k) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [hc]
  exact key

theorem sieve_sum (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (hPW : ∀ j, P j ⊆ W) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (hm : ∀ j, Even (m j)) (x : ℕ) :
    ∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
        - ∑ j ∈ range n, ∑ k ∈ Icc 1 x, ∏ i ∈ range n,
            phi A M (P i) (if i = j then cE (m i) else cU (m i)) k ≤
      ((sift A M W x).card : ℝ) := by
  unfold sift
  rw [Finset.natCast_card_filter]
  have h : ∑ j ∈ range n, ∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      = ∑ k ∈ Icc 1 x, ∑ j ∈ range n, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k :=
    Finset.sum_comm
  rw [h, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  exact sift_pointwise A M W P n hPW hcov m hm k

/- ## Block R: the remainder -/

theorem mass_nonneg (g : ℝ) (hg : 0 ≤ g) (P : Finset ℕ) (c : ℕ → ℝ) : 0 ≤ mass g P c := by
  unfold mass
  exact Finset.sum_nonneg (fun S _ => mul_nonneg (abs_nonneg _) (pow_nonneg hg _))

theorem mass_eq (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) :
    mass g P c = ∑ i ∈ range (P.card + 1), (P.card.choose i : ℝ) * (|c i| * g ^ i) := by
  unfold mass
  rw [Finset.sum_powerset_apply_card (fun i => |c i| * g ^ i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [nsmul_eq_mul]

theorem choose_sum_le (p m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i ∈ range (m + 2), (p.choose i : ℝ) * t ^ i ≤ (1 + t * p) ^ (m + 1) := by
  rw [add_comm 1, add_pow (t * (p : ℝ)) 1 (m + 1)]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ m + 1 := by
    rw [Finset.mem_range] at hi
    omega
  have h1 : (p.choose i : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow p i
  have h2 : (1 : ℝ) ≤ ((m + 1).choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi'
  have h3 : 0 ≤ t ^ i := pow_nonneg ht i
  have h4 : (p.choose i : ℝ) * t ^ i ≤ (p : ℝ) ^ i * t ^ i := mul_le_mul_of_nonneg_right h1 h3
  have h5 : t ^ i * (p : ℝ) ^ i * 1 ≤ t ^ i * (p : ℝ) ^ i * ((m + 1).choose i : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h3 (pow_nonneg (Nat.cast_nonneg p) i))
  rw [one_pow, mul_one, mul_pow]
  nlinarith [h4, h5]

theorem mass_le (g : ℝ) (hg : 0 ≤ g) (P : Finset ℕ) (m : ℕ) :
    mass g P (cU m) + mass g P (cE m) ≤ (1 + g * P.card) ^ (m + 1) := by
  have hterm : ∀ i, (P.card.choose i : ℝ) * (|cU m i| * g ^ i) + (P.card.choose i : ℝ) * (|cE m i| * g ^ i)
      = if i ≤ m + 1 then (P.card.choose i : ℝ) * g ^ i else 0 := by
    intro i
    unfold cU cE
    by_cases h1 : i ≤ m
    · have h2 : i ≠ m + 1 := by omega
      have h3 : i ≤ m + 1 := by omega
      simp [h1, h2, h3, abs_pow]
    · by_cases h2 : i = m + 1
      · subst h2
        simp
      · have h3 : ¬ i ≤ m + 1 := by omega
        simp [h1, h2, h3]
  rw [mass_eq, mass_eq, ← Finset.sum_add_distrib]
  calc ∑ i ∈ range (P.card + 1), ((P.card.choose i : ℝ) * (|cU m i| * g ^ i) + (P.card.choose i : ℝ) * (|cE m i| * g ^ i))
      = ∑ i ∈ range (P.card + 1), (if i ≤ m + 1 then (P.card.choose i : ℝ) * g ^ i else 0) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ i ∈ (range (P.card + 1)).filter (fun i => i ≤ m + 1), (P.card.choose i : ℝ) * g ^ i :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ i ∈ range (m + 2), (P.card.choose i : ℝ) * g ^ i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          omega
        · intro i _ _
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hg _)
    _ ≤ (1 + g * (P.card : ℝ)) ^ (m + 1) := choose_sum_le P.card m g hg

theorem prod_add_ge (n : ℕ) (a b : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    ∏ j ∈ range n, a j + ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then b i else a i) ≤
      ∏ j ∈ range n, (a j + b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : 0 ≤ ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then b i else a i) := by
      apply Finset.sum_nonneg
      intro j _
      apply Finset.prod_nonneg
      intro i _
      split_ifs
      · exact hb i
      · exact ha i
    rw [sum_prod_ite_succ n b a]
    simp only [Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (add_nonneg (ha n) (hb n)), mul_nonneg hS (hb n)]

theorem one_add_le (g Z : ℕ) (hZ : 2 ≤ Z) : 1 + g * Z ≤ Z ^ (g + 1) := by
  induction g with
  | zero => simp ; omega
  | succ g ih =>
    have h1 : Z ≤ Z ^ (g + 1) := le_self_pow (by omega) (by omega)
    have h3 : 2 * Z ^ (g + 1) ≤ Z * Z ^ (g + 1) := Nat.mul_le_mul_right _ hZ
    have h4 : Z ^ (g + 1 + 1) = Z * Z ^ (g + 1) := by ring
    rw [h4]
    nlinarith [ih, h1, h3]

theorem wsum_le (c n : ℕ) :
    ∑ j ∈ range n, 2 ^ (j + 1) * (c + 2 * (n - j)) ≤ 2 ^ (n + 1) * (c + 4) := by
  have key : ∀ n : ℕ, (∑ j ∈ range n, 2 ^ (j + 1) * (c + 2 * (n - j))) + 2 * c + 4 * n + 8
      = 2 ^ (n + 1) * (c + 4) := by
    intro n
    induction n with
    | zero => simp ; ring
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have h : ∀ j ∈ range n, 2 ^ (j + 1 + 1) * (c + 2 * (n + 1 - (j + 1)))
          = 2 * (2 ^ (j + 1) * (c + 2 * (n - j))) := by
        intro j _
        have hj : n + 1 - (j + 1) = n - j := by omega
        rw [hj]
        ring
      rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
      simp only [Nat.sub_zero, zero_add, pow_one]
      rw [pow_succ 2 (n + 1)]
      nlinarith [ih]
  linarith [key n]

theorem mm_even (a n j : ℕ) : Even (mm a n j) := by
  unfold mm
  exact even_two_mul _

theorem rem_factor (g a n j : ℕ) (P : Finset ℕ) (hP : P.card ≤ hi j) :
    (1 + (g : ℝ) * P.card) ^ (mm a n j + 1) ≤
      (2 : ℝ) ^ ((g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
  have h2 : 2 ≤ hi j := by
    unfold hi
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hn : 1 + g * P.card ≤ (hi j) ^ (g + 1) :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left g hP) 1) (one_add_le g (hi j) h2)
  have hR : (1 + (g : ℝ) * P.card) ≤ ((hi j : ℕ) : ℝ) ^ (g + 1) := by exact_mod_cast hn
  have hmm : mm a n j + 1 = (2 * a + 1) + 2 * (n - j) := by
    unfold mm
    omega
  have hhi : ((hi j : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ (j + 1)) := by
    unfold hi
    norm_num
  calc (1 + (g : ℝ) * P.card) ^ (mm a n j + 1)
      ≤ (((hi j : ℕ) : ℝ) ^ (g + 1)) ^ (mm a n j + 1) :=
        pow_le_pow_left₀ (by positivity) hR _
    _ = (2 : ℝ) ^ (2 ^ (j + 1) * ((g + 1) * (mm a n j + 1))) := by
        rw [hhi, ← pow_mul, ← pow_mul]
    _ ≤ (2 : ℝ) ^ ((g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
        apply pow_le_pow_right₀ (by norm_num)
        rw [← hmm]
        apply le_of_eq
        ring

theorem rem_bound (g a n : ℕ) (P : ℕ → Finset ℕ) (hP : ∀ j, (P j).card ≤ hi j) :
    ∏ j ∈ range n, (1 + (g : ℝ) * (P j).card) ^ (mm a n j + 1) ≤
      ((2 : ℝ) ^ 2 ^ n) ^ (2 * (g + 1) * (2 * a + 5)) := by
  have hE : ∑ j ∈ range n, (g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))
      ≤ 2 ^ n * (2 * (g + 1) * (2 * a + 5)) := by
    rw [← Finset.mul_sum]
    calc (g + 1) * ∑ j ∈ range n, 2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j))
        ≤ (g + 1) * (2 ^ (n + 1) * (2 * a + 1 + 4)) :=
          Nat.mul_le_mul_left _ (wsum_le (2 * a + 1) n)
      _ = 2 ^ n * (2 * (g + 1) * (2 * a + 5)) := by ring
  calc ∏ j ∈ range n, (1 + (g : ℝ) * (P j).card) ^ (mm a n j + 1)
      ≤ ∏ j ∈ range n, (2 : ℝ) ^ ((g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) :=
        Finset.prod_le_prod (fun j _ => by positivity)
          (fun j _ => rem_factor g a n j (P j) (hP j))
    _ = (2 : ℝ) ^ (∑ j ∈ range n, (g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ (2 : ℝ) ^ (2 ^ n * (2 * (g + 1) * (2 * a + 5))) :=
        pow_le_pow_right₀ (by norm_num) hE
    _ = ((2 : ℝ) ^ 2 ^ n) ^ (2 * (g + 1) * (2 * a + 5)) := by rw [← pow_mul]

/- ## Block M: the main term -/

theorem esym_zero (t : ℕ → ℝ) (P : Finset ℕ) : esym t P 0 = 1 := by
  unfold esym
  simp

theorem esym_insert (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (hb : b ∉ P) (i : ℕ) :
    esym t (insert b P) (i + 1) = esym t P (i + 1) + t b * esym t P i := by
  have hdisj : Disjoint (P.powersetCard (i + 1)) ((P.powersetCard i).image (insert b)) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS'
    exact hb ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self b T))
  have hinj : Set.InjOn (insert b) ((P.powersetCard i : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro T hT T' hT' h
    have hTb : b ∉ T := fun h' => hb ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).1 h')
    have hT'b : b ∉ T' := fun h' => hb ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT')).1 h')
    have h1 : (insert b T).erase b = (insert b T').erase b := by rw [h]
    rwa [Finset.erase_insert hTb, Finset.erase_insert hT'b] at h1
  unfold esym
  rw [Finset.powersetCard_succ_insert hb, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  have hTb : b ∉ T := fun h' => hb ((Finset.mem_powersetCard.mp hT).1 h')
  rw [Finset.prod_insert hTb]

theorem esym_nonneg (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b) (i : ℕ) :
    0 ≤ esym t P i := by
  unfold esym
  apply Finset.sum_nonneg
  intro S hS
  apply Finset.prod_nonneg
  intro b hb
  exact ht b ((Finset.mem_powersetCard.mp hS).1 hb)

theorem dens_eq (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) :
    dens g P c = ∑ i ∈ range (P.card + 1), c i * esym (fun b => g / (b : ℝ)) P i := by
  unfold dens esym
  have hmaps : ∀ S ∈ P.powerset, S.card ∈ range (P.card + 1) := fun S hS => by
    rw [Finset.mem_range]
    have := Finset.card_le_card (Finset.mem_powerset.mp hS)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.powersetCard_eq_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [(Finset.mem_powersetCard.mp hS).2]

theorem dens_cU (g : ℝ) (P : Finset ℕ) (m : ℕ) :
    dens g P (cU m) = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym (fun b => g / (b : ℝ)) P i := by
  have hz : ∀ x, P.card < x → esym (fun b => g / (b : ℝ)) P x = 0 := by
    intro x hx
    unfold esym
    rw [Finset.powersetCard_eq_empty.mpr hx, Finset.sum_empty]
  rw [dens_eq]
  calc ∑ i ∈ range (P.card + 1), cU m i * esym (fun b => g / (b : ℝ)) P i
      = ∑ i ∈ range (P.card + m + 2), cU m i * esym (fun b => g / (b : ℝ)) P i := by
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        · intro x _ hx
          simp only [Finset.mem_range, not_lt] at hx
          rw [hz x (by omega), mul_zero]
    _ = ∑ i ∈ range (m + 1), cU m i * esym (fun b => g / (b : ℝ)) P i := by
        symm
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        · intro x _ hx
          simp only [Finset.mem_range, not_lt] at hx
          simp [cU, show ¬ x ≤ m by omega]
    _ = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym (fun b => g / (b : ℝ)) P i := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' : x ≤ m := by
          simp only [Finset.mem_range] at hx
          omega
        simp [cU, hx']

theorem dens_cE (g : ℝ) (P : Finset ℕ) (m : ℕ) :
    dens g P (cE m) = esym (fun b => g / (b : ℝ)) P (m + 1) := by
  rw [dens_eq, Finset.sum_eq_single (m + 1)]
  · simp [cE]
  · intro i _ hi
    simp [cE, hi]
  · intro hn
    have hn' : P.card < m + 1 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    unfold esym
    rw [Finset.powersetCard_eq_empty.mpr hn', Finset.sum_empty]
    simp

theorem altsum_insert (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (hb : b ∉ P) (m : ℕ) :
    ∑ i ∈ range (m + 2), (-1 : ℝ) ^ i * esym t (insert b P) i =
      ∑ i ∈ range (m + 2), (-1 : ℝ) ^ i * esym t P i
        - t b * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i := by
  have e1 : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * esym t (insert b P) (i + 1)
      = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * esym t P (i + 1)
        - t b * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [esym_insert t P b hb i]
    ring
  rw [show m + 2 = m + 1 + 1 from rfl]
  rw [Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * esym t (insert b P) i) (m + 1),
    Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * esym t P i) (m + 1)]
  rw [e1]
  simp only [esym_zero]
  ring

theorem bonf_aux1 (t : ℕ → ℝ) (i : ℕ) : esym t ∅ (i + 1) = 0 := by
  unfold esym
  rw [Finset.powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < i + 1 by simp)]
  simp

theorem bonf_aux2 (t : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t ∅ i = 1 := by
  rw [Finset.sum_range_succ']
  simp [bonf_aux1, esym_zero]

theorem bonf (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b ∧ t b ≤ 1) (m : ℕ) :
    (Even m → ∏ b ∈ P, (1 - t b) ≤ ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i) ∧
      (Odd m → ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i ≤ ∏ b ∈ P, (1 - t b)) := by
  revert ht m
  refine Finset.induction_on P ?_ ?_
  · intro ht m
    rw [Finset.prod_empty, bonf_aux2]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · intro b P hb ih ht m
    have htb : 0 ≤ t b ∧ t b ≤ 1 := ht b (Finset.mem_insert_self b P)
    have hPt : ∀ c ∈ P, 0 ≤ t c ∧ t c ≤ 1 := fun c hc => ht c (Finset.mem_insert_of_mem hc)
    rw [Finset.prod_insert hb]
    have hP1 : ∏ c ∈ P, (1 - t c) ≤ 1 :=
      Finset.prod_le_one (fun c hc => by linarith [(hPt c hc).2])
        (fun c hc => by linarith [(hPt c hc).1])
    have hP0 : 0 ≤ ∏ c ∈ P, (1 - t c) :=
      Finset.prod_nonneg (fun c hc => by linarith [(hPt c hc).2])
    cases m with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, esym_zero, pow_zero, one_mul]
      refine ⟨fun _ => ?_, fun h => absurd (Nat.odd_iff.mp h) (by norm_num)⟩
      nlinarith [mul_nonneg htb.1 hP0]
    | succ m' =>
      have hA : ∑ i ∈ range (m' + 1 + 1), (-1 : ℝ) ^ i * esym t (insert b P) i =
          ∑ i ∈ range (m' + 1 + 1), (-1 : ℝ) ^ i * esym t P i
            - t b * ∑ i ∈ range (m' + 1), (-1 : ℝ) ^ i * esym t P i :=
        altsum_insert t P b hb m'
      have ihA := ih hPt (m' + 1)
      have ihB := ih hPt m'
      rw [hA]
      rcases Nat.even_or_odd m' with he | ho
      · have hodd : Odd (m' + 1) := he.add_one
        refine ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hodd), fun _ => ?_⟩
        nlinarith [ihA.2 hodd, ihB.1 he, mul_nonneg htb.1 (sub_nonneg.2 (ihB.1 he))]
      · have hev : Even (m' + 1) := ho.add_one
        refine ⟨fun _ => ?_, fun h => absurd h (Nat.not_odd_iff_even.mpr hev)⟩
        nlinarith [ihA.1 hev, ihB.2 ho, mul_nonneg htb.1 (sub_nonneg.2 (ihB.2 ho))]

theorem pow_succ_add_le (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) (i : ℕ) :
    s ^ (i + 1) + (i + 1) * u * s ^ i ≤ (s + u) ^ (i + 1) := by
  induction i with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (add_nonneg hs hu)
    have h2 : 0 ≤ ((k : ℝ) + 1) * u * u * s ^ k := by positivity
    have e1 : (s + u) ^ (k + 1 + 1) = (s + u) ^ (k + 1) * (s + u) := pow_succ _ _
    have e2 : s ^ (k + 1 + 1) = s ^ k * s * s := by ring
    have e3 : s ^ (k + 1) = s ^ k * s := by ring
    rw [e3] at h1
    rw [e1, e2, e3]
    nlinarith [h1, h2]

theorem esym_le (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b) (i : ℕ) :
    esym t P i ≤ (∑ b ∈ P, t b) ^ i / (i.factorial : ℝ) := by
  revert ht i
  refine Finset.induction_on P ?_ ?_
  · intro ht i
    cases i with
    | zero => simp [esym_zero]
    | succ k =>
      rw [bonf_aux1]
      simp
  · intro b P hb ih ht i
    have htb : 0 ≤ t b := ht b (Finset.mem_insert_self b P)
    have hPt : ∀ c ∈ P, 0 ≤ t c := fun c hc => ht c (Finset.mem_insert_of_mem hc)
    have hS : 0 ≤ ∑ c ∈ P, t c := Finset.sum_nonneg hPt
    rw [Finset.sum_insert hb]
    cases i with
    | zero => simp [esym_zero]
    | succ k =>
      rw [esym_insert t P b hb k]
      have ih1 := ih hPt (k + 1)
      have ih0 := ih hPt k
      have key := pow_succ_add_le (∑ c ∈ P, t c) (t b) hS htb k
      have hF : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
      have hk : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have eq1 : (∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ)
          + t b * ((∑ c ∈ P, t c) ^ k / (k.factorial : ℝ))
          = ((∑ c ∈ P, t c) ^ (k + 1) + ((k : ℝ) + 1) * t b * (∑ c ∈ P, t c) ^ k)
              / ((k + 1).factorial : ℝ) := by
        rw [hfac]
        field_simp
      have hle : ((∑ c ∈ P, t c) ^ (k + 1) + ((k : ℝ) + 1) * t b * (∑ c ∈ P, t c) ^ k)
            / ((k + 1).factorial : ℝ)
          ≤ (t b + ∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hF.le
        rw [add_comm (t b) (∑ c ∈ P, t c)]
        exact key
      calc esym t P (k + 1) + t b * esym t P k
          ≤ (∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ)
              + t b * ((∑ c ∈ P, t c) ^ k / (k.factorial : ℝ)) :=
            add_le_add ih1 (mul_le_mul_of_nonneg_left ih0 htb)
        _ = _ := eq1
        _ ≤ _ := hle

theorem one_sub_ge_exp (G t : ℝ) (hG : 0 ≤ G) (ht : 0 ≤ t) (h : t * (G + 1) ≤ G) :
    Real.exp (-((G + 1) * t)) ≤ 1 - t := by
  have h1 : 0 ≤ 1 - t := by nlinarith
  have h2 := Real.add_one_le_exp ((G + 1) * t)
  have key : 1 ≤ (1 - t) * Real.exp ((G + 1) * t) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 h1, mul_nonneg ht (sub_nonneg.mpr h)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem V_ge_exp (G : ℝ) (hG : 0 ≤ G) (t : ℕ → ℝ) (P : Finset ℕ)
    (ht : ∀ b ∈ P, 0 ≤ t b ∧ t b * (G + 1) ≤ G) :
    Real.exp (-((G + 1) * ∑ b ∈ P, t b)) ≤ ∏ b ∈ P, (1 - t b) := by
  have hsum : -((G + 1) * ∑ b ∈ P, t b) = ∑ b ∈ P, -((G + 1) * t b) := by
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  rw [hsum, Real.exp_sum]
  exact Finset.prod_le_prod (fun b _ => Real.exp_nonneg _)
    (fun b hb => one_sub_ge_exp G (t b) hG (ht b hb).1 (ht b hb).2)

theorem block_V (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Adm A N M W) (P : Finset ℕ)
    (hP : P ⊆ W) (m : ℕ) (hm : Even m) :
    0 < ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ∧
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ≤ dens A.card P (cU m) := by
  have hbd : ∀ b ∈ P, (A.card : ℝ) < (b : ℝ) ∧ 0 < (b : ℝ) := by
    intro b hb
    have h1 : A.card < b := adm_card_lt A N M W hadm b (hP hb)
    have h2 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
    exact ⟨h2, lt_of_le_of_lt (Nat.cast_nonneg _) h2⟩
  constructor
  · apply Finset.prod_pos
    intro b hb
    have h3 : (A.card : ℝ) / (b : ℝ) < 1 := (div_lt_one (hbd b hb).2).mpr (hbd b hb).1
    linarith
  · rw [dens_cU]
    exact (bonf (fun b => (A.card : ℝ) / (b : ℝ)) P
      (fun b hb => ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (hbd b hb).2).mpr (hbd b hb).1.le⟩) m).1 hm

theorem block_eps_num (g : ℝ) (hg : 0 ≤ g) (P : Finset ℕ)
    (hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 18) (m : ℕ) :
    0 ≤ dens g P (cE m) ∧
      dens g P (cE m) ≤ (18 * g) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hnn : ∀ b ∈ P, 0 ≤ g / (b : ℝ) := fun b _ => div_nonneg hg (Nat.cast_nonneg _)
  rw [dens_cE]
  refine ⟨esym_nonneg _ P hnn (m + 1), ?_⟩
  have e : ∑ b ∈ P, g / (b : ℝ) = g * ∑ b ∈ P, 1 / (b : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hs : ∑ b ∈ P, g / (b : ℝ) ≤ 18 * g := by
    rw [e]
    have := mul_le_mul_of_nonneg_left hsum hg
    linarith
  have hs0 : 0 ≤ ∑ b ∈ P, g / (b : ℝ) := Finset.sum_nonneg hnn
  calc esym (fun b => g / (b : ℝ)) P (m + 1)
      ≤ (∑ b ∈ P, g / (b : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := esym_le _ P hnn (m + 1)
    _ ≤ (18 * g) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      gcongr

theorem block_V_exp (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Adm A N M W)
    (P : Finset ℕ) (hP : P ⊆ W) (hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 18) :
    Real.exp (-(((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))) ≤
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by
  have hcond : ∀ b ∈ P, 0 ≤ (A.card : ℝ) / (b : ℝ) ∧
      (A.card : ℝ) / (b : ℝ) * ((A.card : ℝ) + 1) ≤ (A.card : ℝ) := by
    intro b hb
    have h1 : A.card < b := adm_card_lt A N M W hadm b (hP hb)
    have h3 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
    have h2 : (A.card : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h1
    have hb0 : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) h3
    refine ⟨div_nonneg (Nat.cast_nonneg _) hb0.le, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hb0]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hV := V_ge_exp (A.card : ℝ) (Nat.cast_nonneg _) (fun b => (A.card : ℝ) / (b : ℝ)) P hcond
  have hsum' : ∑ b ∈ P, (A.card : ℝ) / (b : ℝ) ≤ 18 * (A.card : ℝ) := by
    have e : ∑ b ∈ P, (A.card : ℝ) / (b : ℝ) = (A.card : ℝ) * ∑ b ∈ P, 1 / (b : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) A.card)
    linarith
  have hle : Real.exp (-(((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))) ≤
      Real.exp (-(((A.card : ℝ) + 1) * ∑ b ∈ P, (A.card : ℝ) / (b : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hsum' (by positivity : (0 : ℝ) ≤ (A.card : ℝ) + 1)
    linarith
  exact le_trans hle hV

theorem block_eps (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Adm A N M W) (P : Finset ℕ)
    (hP : P ⊆ W) (hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 18) (m : ℕ) :
    0 ≤ dens A.card P (cE m) ∧
      dens A.card P (cE m) / ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ≤
        (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) := by
  obtain ⟨h0, hle⟩ := block_eps_num (A.card : ℝ) (Nat.cast_nonneg _) P hsum m
  have hV := block_V A N M W hadm P hP 0 ⟨0, rfl⟩
  have hVe := block_V_exp A N M W hadm P hP hsum
  refine ⟨h0, ?_⟩
  have h1 : Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
      Real.exp (-(((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : 1 ≤ Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hVe (Real.exp_pos (((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))).le
    linarith
  have hQ : 0 ≤ (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by positivity
  rw [div_le_iff₀ hV.1]
  calc dens (A.card : ℝ) P (cE m)
      ≤ (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := hle
    _ ≤ (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          (Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
            ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ))) := le_mul_of_one_le_right hQ h2
    _ = (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
            ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by ring

theorem main_term (n : ℕ) (sg V ε : ℕ → ℝ) (hV : ∀ j, 0 < V j) (hsg : ∀ j, V j ≤ sg j)
    (hε : ∀ j, 0 ≤ ε j) (hsum : ∑ j ∈ range n, ε j / V j ≤ 1 / 2) :
    1 / 2 * ∏ j ∈ range n, V j ≤
      ∏ j ∈ range n, sg j - ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then ε i else sg i) := by
  have hP0 : 0 ≤ ∏ i ∈ range n, sg i :=
    Finset.prod_nonneg (fun i _ => le_trans (hV i).le (hsg i))
  have hX : ∀ j ∈ range n, (∏ i ∈ range n, (if i = j then ε i else sg i)) ≤
      ε j / V j * ∏ i ∈ range n, sg i := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hXnn : 0 ≤ ∏ i ∈ range n, (if i = j then ε i else sg i) :=
      Finset.prod_nonneg (fun i _ => by
        split_ifs
        · exact hε i
        · exact le_trans (hV i).le (hsg i))
    have hkey := prod_ite_mul n j hjn ε sg
    have hm : (∏ i ∈ range n, (if i = j then ε i else sg i)) * V j ≤
        (∏ i ∈ range n, (if i = j then ε i else sg i)) * sg j :=
      mul_le_mul_of_nonneg_left (hsg j) hXnn
    rw [div_mul_eq_mul_div, le_div_iff₀ (hV j)]
    linarith
  have hXsum : ∑ j ∈ range n, (∏ i ∈ range n, (if i = j then ε i else sg i)) ≤
      ∑ j ∈ range n, ε j / V j * ∏ i ∈ range n, sg i := Finset.sum_le_sum hX
  rw [← Finset.sum_mul] at hXsum
  have h2 : (∑ j ∈ range n, ε j / V j) * ∏ i ∈ range n, sg i ≤ 1 / 2 * ∏ i ∈ range n, sg i :=
    mul_le_mul_of_nonneg_right hsum hP0
  have hV' : ∏ i ∈ range n, V i ≤ ∏ i ∈ range n, sg i :=
    Finset.prod_le_prod (fun i _ => (hV i).le) (fun i _ => hsg i)
  linarith

/- ## Block D: pairwise coprime moduli are sparse -/

theorem lcmUpto_le (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ Real.exp (6 * (n : ℝ)) := by
  have hpos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) n)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4 : Real.log 4 + 4 ≤ 6 := by
    have : (0.6931471808 : ℝ) < 1 := by norm_num
    linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith [mul_le_mul_of_nonneg_right h4 hn]

theorem prod_dvd_lcmUpto (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (n : ℕ)
    (hW : ∀ b ∈ W, 1 ≤ b ∧ b ≤ n) : (∏ b ∈ W, b) ∣ Nat.lcmUpto n := by
  have hrel : (W : Set ℕ).Pairwise (fun a b : ℕ => IsRelPrime a b) := fun a ha b hb hab =>
    Nat.coprime_iff_isRelPrime.mp (hco ha hb hab)
  have hdvd : ∀ b ∈ W, (fun b : ℕ => b) b ∣ Nat.lcmUpto n := by
    intro b hb
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr (hW b hb))
  exact Finset.prod_dvd_of_isRelPrime hrel hdvd

theorem dyadic_card (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (i : ℕ)
    (hW : ∀ b ∈ W, 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)) : (W.card : ℝ) * i ≤ 18 * 2 ^ i := by
  have hW' : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ (i + 1) := fun b hb =>
    ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hW b hb).1), (hW b hb).2⟩
  have hnat : (2 ^ i) ^ W.card ≤ Nat.lcmUpto (2 ^ (i + 1)) := by
    calc (2 ^ i) ^ W.card ≤ ∏ b ∈ W, b :=
          Finset.pow_card_le_prod W (fun b => b) (2 ^ i) (fun b hb => (hW b hb).1.le)
      _ ≤ Nat.lcmUpto (2 ^ (i + 1)) :=
          Nat.le_of_dvd (Nat.lcmUpto_pos _) (prod_dvd_lcmUpto W hco _ hW')
  have hreal : ((2 : ℝ) ^ i) ^ W.card ≤ Real.exp (6 * (2 : ℝ) ^ (i + 1)) := by
    have h2 : (((2 ^ i) ^ W.card : ℕ) : ℝ) ≤ (Nat.lcmUpto (2 ^ (i + 1)) : ℝ) := by
      exact_mod_cast hnat
    have h3 := lcmUpto_le (2 ^ (i + 1))
    push_cast at h2 h3
    exact le_trans h2 h3
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_exp, Real.log_pow] at hlog
  have e : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by ring
  rw [e] at hlog
  have hl2 : (2 : ℝ) / 3 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hc : 0 ≤ (W.card : ℝ) * i := by positivity
  have h3 : (W.card : ℝ) * i * (2 / 3) ≤ (W.card : ℝ) * i * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le hc
  nlinarith

theorem dyadic_sum (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (i : ℕ) (hi : 1 ≤ i)
    (hW : ∀ b ∈ W, 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)) : ∑ b ∈ W, (1 / (b : ℝ)) ≤ 18 / i := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hc := dyadic_card W hco i hW
  have hpos : (0 : ℝ) < 2 ^ i := by positivity
  have hle : ∀ b ∈ W, 1 / (b : ℝ) ≤ 1 / (2 : ℝ) ^ i := by
    intro b hb
    have h1 : (2 : ℝ) ^ i < b := by exact_mod_cast (hW b hb).1
    exact one_div_le_one_div_of_le hpos h1.le
  have hsum := Finset.sum_le_card_nsmul W (fun b => 1 / (b : ℝ)) (1 / (2 : ℝ) ^ i) hle
  rw [nsmul_eq_mul] at hsum
  have hfin : (W.card : ℝ) * (1 / (2 : ℝ) ^ i) ≤ 18 / i := by
    rw [mul_one_div, div_le_div_iff₀ hpos (by linarith)]
    linarith
  exact le_trans hsum hfin

theorem dyadic_cover (j b : ℕ) (h1 : 2 ^ 2 ^ j < b) (h2 : b ≤ 2 ^ 2 ^ (j + 1)) :
    ∃ i, i ∈ Ico (2 ^ j) (2 ^ (j + 1)) ∧ 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) := by
  have hp1 : 1 ≤ 2 ^ 2 ^ j := Nat.one_le_two_pow
  have hx1 : 2 ^ 2 ^ j ≤ b - 1 := by omega
  have hx0 : b - 1 ≠ 0 := by omega
  have hA : 2 ^ Nat.log 2 (b - 1) ≤ b - 1 := Nat.pow_log_le_self 2 hx0
  have hB : b - 1 < 2 ^ (Nat.log 2 (b - 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hi1 : 2 ^ j < Nat.log 2 (b - 1) + 1 :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp (lt_of_le_of_lt hx1 hB)
  have hi2 : Nat.log 2 (b - 1) < 2 ^ (j + 1) :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp
      (lt_of_le_of_lt hA (lt_of_lt_of_le (by omega) h2))
  exact ⟨Nat.log 2 (b - 1), Finset.mem_Ico.mpr ⟨by omega, hi2⟩, by omega, by omega⟩

theorem dyadic_split (j b : ℕ) (h1 : 2 ^ 2 ^ j < b) (h2 : b ≤ 2 ^ 2 ^ (j + 1)) (f : ℝ)
    (hf : 0 ≤ f) :
    f ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) := by
  obtain ⟨i, hI, hlt, hle⟩ := dyadic_cover j b h1 h2
  calc f = (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) := by rw [if_pos ⟨hlt, hle⟩]
    _ ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) :=
      Finset.single_le_sum (f := fun i => if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0)
        (fun k _ => by split_ifs <;> linarith) hI

theorem superdyadic_sum (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (j : ℕ)
    (hW : ∀ b ∈ W, 2 ^ 2 ^ j < b ∧ b ≤ 2 ^ 2 ^ (j + 1)) : ∑ b ∈ W, (1 / (b : ℝ)) ≤ 18 := by
  have hstep : ∀ b ∈ W, (1 / (b : ℝ)) ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) := by
    intro b hb
    have hb1 : 0 ≤ 1 / (b : ℝ) := by positivity
    exact dyadic_split j b (hW b hb).1 (hW b hb).2 _ hb1
  have hsum : ∑ b ∈ W, (1 / (b : ℝ)) ≤ ∑ b ∈ W, ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) :=
    Finset.sum_le_sum hstep
  rw [Finset.sum_comm] at hsum
  have hblock : ∀ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      ∑ b ∈ W, (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) ≤ 18 / 2 ^ j := by
    intro i hI
    have hI' : 2 ^ j ≤ i := (Finset.mem_Ico.mp hI).1
    have hpos : 1 ≤ i := le_trans Nat.one_le_two_pow hI'
    have hd := dyadic_sum (W.filter (fun b => 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)))
      (Set.Pairwise.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hco) i hpos
      (fun b hb => (Finset.mem_filter.mp hb).2)
    rw [← Finset.sum_filter]
    have hcast : (2 : ℝ) ^ j ≤ (i : ℝ) := by exact_mod_cast hI'
    calc ∑ b ∈ W.filter (fun b => 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)), (1 / (b : ℝ))
        ≤ 18 / (i : ℝ) := hd
      _ ≤ 18 / 2 ^ j := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcast
  have hc : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
  calc ∑ b ∈ W, (1 / (b : ℝ))
      ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), ∑ b ∈ W,
          (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) := hsum
    _ ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (18 / 2 ^ j : ℝ) := Finset.sum_le_sum hblock
    _ = 18 := by
      rw [Finset.sum_const, Nat.card_Ico, hc, nsmul_eq_mul]
      push_cast
      field_simp

theorem blk_sum (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Adm A N M W) (j : ℕ) :
    ∑ b ∈ blk W j, (1 / (b : ℝ)) ≤ 18 := by
  have hsub : blk W j ⊆ W := Finset.filter_subset _ _
  have hco : (blk W j : Set ℕ).Pairwise Nat.Coprime :=
    Set.Pairwise.mono (Finset.coe_subset.mpr hsub) hadm.2.1
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hlo0 : lo 0 = 0 := by unfold lo; rw [if_pos rfl]
    have hhi0 : hi 0 = 4 := by unfold hi; norm_num
    have hI : blk W 0 ⊆ Icc 1 4 := by
      intro b hb
      unfold blk at hb
      obtain ⟨hbW, hb1, hb2⟩ := Finset.mem_filter.mp hb
      rw [hlo0] at hb1
      rw [hhi0] at hb2
      have hN := (hadm.2.2 b hbW).1
      exact Finset.mem_Icc.mpr ⟨by omega, hb2⟩
    have hcard : (blk W 0).card ≤ 4 := by
      have h := Finset.card_le_card hI
      rw [Nat.card_Icc] at h
      omega
    have hle1 : ∀ b ∈ blk W 0, 1 / (b : ℝ) ≤ 1 := by
      intro b hb
      have hbW := hsub hb
      have hN := (hadm.2.2 b hbW).1
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h := Finset.sum_le_card_nsmul (blk W 0) (fun b => 1 / (b : ℝ)) 1 hle1
    rw [nsmul_eq_mul, mul_one] at h
    have hc : ((blk W 0).card : ℝ) ≤ 4 := by exact_mod_cast hcard
    linarith
  · have hlo : lo j = 2 ^ 2 ^ j := by unfold lo; rw [if_neg (by omega)]
    refine superdyadic_sum (blk W j) hco j (fun b hb => ?_)
    unfold blk at hb
    obtain ⟨_, hb1, hb2⟩ := Finset.mem_filter.mp hb
    rw [hlo] at hb1
    exact ⟨hb1, hb2⟩

theorem blk_sub (W : Finset ℕ) (j : ℕ) : blk W j ⊆ W := by
  unfold blk
  exact Finset.filter_subset _ _

theorem blk_disj (W : Finset ℕ) (i j : ℕ) (hij : i ≠ j) : Disjoint (blk W i) (blk W j) := by
  have key : ∀ p q : ℕ, p < q → Disjoint (blk W p) (blk W q) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro b hbp hbq
    unfold blk at hbp hbq
    have h1 := (Finset.mem_filter.mp hbp).2.2
    have h2 := (Finset.mem_filter.mp hbq).2.1
    have hq : q ≠ 0 := by omega
    have hlo : lo q = 2 ^ 2 ^ q := by unfold lo; rw [if_neg hq]
    have hle : hi p ≤ lo q := by
      rw [hlo]
      unfold hi
      have h3 : 2 ^ (p + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.pow_le_pow_right (by norm_num) h3
    omega
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem blk_cover_aux1 (b : ℕ) (hb : 1 ≤ b) (m : ℕ) :
    b ≤ 2 ^ 2 ^ (m + 1) → ∃ j, j < m + 1 ∧ lo j < b ∧ b ≤ hi j := by
  induction m with
  | zero =>
    intro hm
    refine ⟨0, by norm_num, ?_, hm⟩
    show (if (0 : ℕ) = 0 then 0 else 2 ^ 2 ^ 0) < b
    rw [if_pos rfl]
    omega
  | succ m ih =>
    intro hm
    by_cases h : b ≤ 2 ^ 2 ^ (m + 1)
    · obtain ⟨j, hj, h1, h2⟩ := ih h
      exact ⟨j, by omega, h1, h2⟩
    · refine ⟨m + 1, by omega, ?_, hm⟩
      unfold lo
      rw [if_neg (by omega)]
      omega

theorem blk_cover (W : Finset ℕ) (n : ℕ) (hn : 1 ≤ n) (hW : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ n) :
    ∀ b ∈ W, ∃ j, j < n ∧ b ∈ blk W j := by
  intro b hb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, hj, h1, h2⟩ := blk_cover_aux1 b (hW b hb).1 m (hW b hb).2
  exact ⟨j, hj, by unfold blk; exact Finset.mem_filter.mpr ⟨hb, h1, h2⟩⟩

theorem blk_card (W : Finset ℕ) (j : ℕ) : (blk W j).card ≤ hi j := by
  have hsub : blk W j ⊆ Ioc (lo j) (hi j) := by
    intro b hb
    unfold blk at hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_Ioc]
    exact hb.2
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at h1
  omega

theorem prod_blk (W : Finset ℕ) (n : ℕ) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ blk W j)
    (f : ℕ → ℝ) : ∏ j ∈ range n, ∏ b ∈ blk W j, f b = ∏ b ∈ W, f b := by
  have hU : (range n).biUnion (blk W) = W := by
    ext b
    constructor
    · intro hb
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
      exact blk_sub W j hj
    · intro hb
      obtain ⟨j, hj, hbj⟩ := hcov b hb
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hbj⟩
  have hdisj : ((range n : Finset ℕ) : Set ℕ).PairwiseDisjoint (blk W) :=
    fun i _ j _ hij => blk_disj W i j hij
  conv_rhs => rw [← hU]
  rw [Finset.prod_biUnion hdisj]

/- ## Block N: numerics -/

theorem pow_fact_le (s : ℝ) (hs : 0 ≤ s) (q0 q : ℕ) (h0 : 2 * s ≤ q0) (hq : q0 ≤ q) :
    s ^ q / (q.factorial : ℝ) ≤ Real.exp s * 2 ^ q0 / 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h := Real.pow_div_factorial_le_exp s hs q0
    have e : Real.exp s * 2 ^ q0 / 2 ^ q0 = Real.exp s := by field_simp
    rw [e]
    exact h
  | succ q hq ih =>
    have hfac : s ^ (q + 1) / ((q + 1).factorial : ℝ) = s ^ q / (q.factorial : ℝ) * (s / ((q : ℝ) + 1)) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have hqR : (q0 : ℝ) ≤ q := by exact_mod_cast hq
    have hratio : s / ((q : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hnn : 0 ≤ s / ((q : ℝ) + 1) := by positivity
    have hE : 0 ≤ Real.exp s * 2 ^ q0 / 2 ^ q := by positivity
    rw [hfac]
    calc s ^ q / (q.factorial : ℝ) * (s / ((q : ℝ) + 1))
        ≤ (Real.exp s * 2 ^ q0 / 2 ^ q) * (1 / 2) := mul_le_mul ih hratio hnn hE
      _ = Real.exp s * 2 ^ q0 / 2 ^ (q + 1) := by
        rw [pow_succ]
        field_simp

theorem geom_tail (n : ℕ) : ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) ≤ 1 / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : ∑ j ∈ range (n + 1), (1 / 4 : ℝ) ^ (n + 1 - j)
        = 1 / 4 * ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) + 1 / 4 := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · simp
    rw [key]
    linarith

theorem ratio_term (s G : ℝ) (hs : 0 ≤ s) (q0 a n j : ℕ) (h0 : 2 * s ≤ q0)
    (ha1 : q0 ≤ 2 * a + 1) (ha2 : Real.exp ((G + 2) * s) * 2 ^ q0 ≤ 2 ^ (2 * a)) :
    s ^ (mm a n j + 1) / ((mm a n j + 1).factorial : ℝ) * Real.exp ((G + 1) * s) ≤
      1 / 2 * (1 / 4 : ℝ) ^ (n - j) := by
  have hmm : mm a n j + 1 = 2 * a + 2 * (n - j) + 1 := by unfold mm; omega
  have hq : q0 ≤ mm a n j + 1 := by unfold mm; omega
  have h1 := pow_fact_le s hs q0 (mm a n j + 1) h0 hq
  have hE : Real.exp s * Real.exp ((G + 1) * s) = Real.exp ((G + 2) * s) := by
    rw [← Real.exp_add]
    ring_nf
  have hpos : 0 ≤ Real.exp ((G + 1) * s) := (Real.exp_pos _).le
  have h4 : (4 : ℝ) ^ (n - j) = 2 ^ (2 * (n - j)) := by
    rw [pow_mul]
    norm_num
  have hpow : (2 : ℝ) ^ (mm a n j + 1) = 2 ^ (2 * a) * 2 * 4 ^ (n - j) := by
    rw [hmm, h4]
    ring
  calc s ^ (mm a n j + 1) / ((mm a n j + 1).factorial : ℝ) * Real.exp ((G + 1) * s)
      ≤ (Real.exp s * 2 ^ q0 / 2 ^ (mm a n j + 1)) * Real.exp ((G + 1) * s) :=
        mul_le_mul_of_nonneg_right h1 hpos
    _ = (Real.exp s * Real.exp ((G + 1) * s)) * 2 ^ q0 / 2 ^ (mm a n j + 1) := by ring
    _ = Real.exp ((G + 2) * s) * 2 ^ q0 / 2 ^ (mm a n j + 1) := by rw [hE]
    _ ≤ 2 ^ (2 * a) / 2 ^ (mm a n j + 1) := by gcongr
    _ = 1 / 2 * (1 / 4 : ℝ) ^ (n - j) := by
      rw [hpow, one_div_pow]
      field_simp

theorem ratio_sum (s G : ℝ) (hs : 0 ≤ s) (q0 a n : ℕ) (h0 : 2 * s ≤ q0) (ha1 : q0 ≤ 2 * a + 1)
    (ha2 : Real.exp ((G + 2) * s) * 2 ^ q0 ≤ 2 ^ (2 * a)) :
    ∑ j ∈ range n, s ^ (mm a n j + 1) / ((mm a n j + 1).factorial : ℝ) * Real.exp ((G + 1) * s) ≤
      1 / 2 := by
  calc ∑ j ∈ range n, s ^ (mm a n j + 1) / ((mm a n j + 1).factorial : ℝ) * Real.exp ((G + 1) * s)
      ≤ ∑ j ∈ range n, 1 / 2 * (1 / 4 : ℝ) ^ (n - j) :=
        Finset.sum_le_sum (fun j _ => ratio_term s G hs q0 a n j h0 ha1 ha2)
    _ = 1 / 2 * ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) := by rw [Finset.mul_sum]
    _ ≤ 1 / 2 * (1 / 3) := mul_le_mul_of_nonneg_left (geom_tail n) (by norm_num)
    _ ≤ 1 / 2 := by norm_num

theorem exists_n (y : ℕ) (hy : 2 ≤ y) : ∃ n : ℕ, 1 ≤ n ∧ y ≤ 2 ^ 2 ^ n ∧ 2 ^ 2 ^ n ≤ y ^ 2 := by
  classical
  have h1 : y ≤ 2 ^ y := (@Nat.lt_two_pow_self y).le
  have hex : ∃ n, y ≤ 2 ^ 2 ^ n := ⟨y, le_trans h1 (Nat.pow_le_pow_right (by norm_num) h1)⟩
  have hspec : y ≤ 2 ^ 2 ^ (Nat.find hex) := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0] at hspec
    norm_num at hspec
    have hy2 : y = 2 := by omega
    subst hy2
    exact ⟨1, le_refl _, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ y ≤ 2 ^ 2 ^ k := Nat.find_min hex (by omega)
    have hlt : 2 ^ 2 ^ k < y := not_le.mp hmin
    rw [hk] at hspec
    refine ⟨k + 1, by omega, hspec, ?_⟩
    have heq : 2 ^ 2 ^ (k + 1) = (2 ^ 2 ^ k) ^ 2 := by rw [← pow_mul, ← pow_succ]
    rw [heq]
    exact Nat.pow_le_pow_left hlt.le 2

theorem prod_Ioc_choose (g y : ℕ) (hgy : g ≤ y) :
    (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) = 1 := by
  induction y, hgy using Nat.le_induction with
  | base => simp
  | succ y hgy ih =>
    have hyne : (y : ℝ) + 1 ≠ 0 := by positivity
    have hc : (y.choose g : ℝ) * ((y : ℝ) + 1) = ((y + 1).choose g : ℝ) * ((y : ℝ) + 1 - g) := by
      have h := Nat.choose_mul_succ_eq y g
      have h' : ((y.choose g * (y + 1) : ℕ) : ℝ) = (((y + 1).choose g * (y + 1 - g) : ℕ) : ℝ) := by
        rw [h]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : g ≤ y + 1)] at h'
      push_cast at h'
      linear_combination h'
    rw [Finset.prod_Ioc_succ_top hgy]
    have key : (1 - (g : ℝ) / ((y + 1 : ℕ) : ℝ)) * ((y + 1).choose g : ℝ) = (y.choose g : ℝ) := by
      push_cast
      rw [one_sub_div hyne, div_mul_eq_mul_div, div_eq_iff hyne]
      linear_combination (-1 : ℝ) * hc
    calc (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) * (1 - (g : ℝ) / ((y + 1 : ℕ) : ℝ))
          * ((y + 1).choose g : ℝ)
        = (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) *
            ((1 - (g : ℝ) / ((y + 1 : ℕ) : ℝ)) * ((y + 1).choose g : ℝ)) := by ring
      _ = 1 := by rw [key]; exact ih

theorem V_ge (g y : ℕ) (hy : 1 ≤ y) (W : Finset ℕ) (hW : ∀ b ∈ W, g < b ∧ b ≤ y) :
    1 ≤ (y : ℝ) ^ g * ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) := by
  by_cases hgy : g ≤ y
  · have hsub : W ⊆ Ioc g y := fun b hb => Finset.mem_Ioc.mpr (hW b hb)
    have hfac : ∀ b : ℕ, g < b → 0 ≤ 1 - (g : ℝ) / (b : ℝ) := by
      intro b hb
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hgb : (g : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.le
      have : (g : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hbpos).mpr hgb
      linarith
    have hprod : ∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ)) ≤ ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) := by
      apply Finset.prod_le_prod_of_subset_of_le_one hsub
      · intro b hb
        exact hfac b (Finset.mem_Ioc.mp hb).1
      · intro b _ _
        have : (0 : ℝ) ≤ (g : ℝ) / (b : ℝ) := by positivity
        linarith
    have hPW0 : 0 ≤ ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) :=
      Finset.prod_nonneg fun b hb => hfac b (hW b hb).1
    have hC := prod_Ioc_choose g y hgy
    have hCle : ((y.choose g : ℕ) : ℝ) ≤ (y : ℝ) ^ g := by
      exact_mod_cast Nat.choose_le_pow y g
    have hC0 : (0 : ℝ) ≤ (y.choose g : ℝ) := Nat.cast_nonneg _
    have h1 : (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) ≤
        (∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) :=
      mul_le_mul_of_nonneg_right hprod hC0
    have h2 : (∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) ≤
        (∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ))) * (y : ℝ) ^ g :=
      mul_le_mul_of_nonneg_left hCle hPW0
    rw [hC] at h1
    linarith
  · have hempty : ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) = 1 := by
      apply Finset.prod_eq_one
      intro b hb
      exfalso
      have := hW b hb
      omega
    rw [hempty, mul_one]
    exact one_le_pow₀ (by exact_mod_cast hy)

theorem final_num (x y g E : ℕ) (V T : ℝ) (hx : 16 ≤ x) (hyD : y ^ (2 * (E + g)) ≤ x)
    (hV : 1 ≤ (y : ℝ) ^ g * V) (hT : 1 / 2 * x * V - (y : ℝ) ^ E ≤ T) :
    1 / 4 * x * V ≤ T := by
  have hyg : (0 : ℝ) ≤ (y : ℝ) ^ g := by positivity
  have hyE : (0 : ℝ) ≤ (y : ℝ) ^ E := by positivity
  have hV0 : 0 < V := by
    by_contra h
    have h' : V ≤ 0 := not_lt.mp h
    nlinarith
  have hyE' : (y : ℝ) ^ E ≤ (y : ℝ) ^ (E + g) * V := by
    have h1 : (y : ℝ) ^ E ≤ (y : ℝ) ^ E * ((y : ℝ) ^ g * V) := le_mul_of_one_le_right hyE hV
    calc (y : ℝ) ^ E ≤ (y : ℝ) ^ E * ((y : ℝ) ^ g * V) := h1
      _ = (y : ℝ) ^ (E + g) * V := by ring
  have hyD' : (y : ℝ) ^ (2 * (E + g)) ≤ (x : ℝ) := by exact_mod_cast hyD
  have hYY : (y : ℝ) ^ (E + g) * (y : ℝ) ^ (E + g) ≤ (x : ℝ) := by
    calc (y : ℝ) ^ (E + g) * (y : ℝ) ^ (E + g) = (y : ℝ) ^ (2 * (E + g)) := by ring
      _ ≤ (x : ℝ) := hyD'
  have hY0 : (0 : ℝ) ≤ (y : ℝ) ^ (E + g) := by positivity
  have hx16 : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have h4 : 4 * (y : ℝ) ^ (E + g) ≤ (x : ℝ) := by
    rcases le_total ((y : ℝ) ^ (E + g)) 4 with h | h
    · linarith
    · nlinarith
  have h4V : 4 * ((y : ℝ) ^ (E + g) * V) ≤ (x : ℝ) * V := by
    have := mul_le_mul_of_nonneg_right h4 hV0.le
    linarith
  linarith

/- ## Block F: assembly -/

theorem eps_sum (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Adm A N M W) (n q0 a : ℕ)
    (h0 : 2 * (18 * (A.card : ℝ)) ≤ q0) (ha1 : q0 ≤ 2 * a + 1)
    (ha2 : Real.exp (((A.card : ℝ) + 2) * (18 * (A.card : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a)) :
    ∑ j ∈ range n, dens A.card (blk W j) (cE (mm a n j)) /
        ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) ≤ 1 / 2 := by
  refine le_trans (Finset.sum_le_sum fun j _ =>
    (block_eps A N M W hadm (blk W j) (blk_sub W j) (blk_sum A N M W hadm j) (mm a n j)).2) ?_
  exact ratio_sum (18 * (A.card : ℝ)) (A.card : ℝ) (by positivity) q0 a n h0 ha1 ha2

theorem main_part (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Adm A N M W) (n q0 a : ℕ)
    (hn : 1 ≤ n) (hWn : ∀ b ∈ W, b ≤ 2 ^ 2 ^ n)
    (h0 : 2 * (18 * (A.card : ℝ)) ≤ q0) (ha1 : q0 ≤ 2 * a + 1)
    (ha2 : Real.exp (((A.card : ℝ) + 2) * (18 * (A.card : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a)) :
    1 / 2 * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) ≤
      ∏ j ∈ range n, dens A.card (blk W j) (cU (mm a n j))
        - ∑ j ∈ range n, ∏ i ∈ range n,
            dens A.card (blk W i) (if i = j then cE (mm a n i) else cU (mm a n i)) := by
  have hn' : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ n := fun b hb =>
    ⟨by have := (hadm.2.2 b hb).1; omega, hWn b hb⟩
  have hcov := blk_cover W n hn hn'
  have hWeq : ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) =
      ∏ j ∈ range n, ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) :=
    (prod_blk W n hcov _).symm
  have hV : ∀ j, 0 < ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) := fun j =>
    (block_V A N M W hadm (blk W j) (blk_sub W j) (mm a n j) (mm_even a n j)).1
  have hsg : ∀ j, ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) ≤
      dens A.card (blk W j) (cU (mm a n j)) := fun j =>
    (block_V A N M W hadm (blk W j) (blk_sub W j) (mm a n j) (mm_even a n j)).2
  have hε : ∀ j, 0 ≤ dens A.card (blk W j) (cE (mm a n j)) := fun j =>
    (block_eps A N M W hadm (blk W j) (blk_sub W j) (blk_sum A N M W hadm j) (mm a n j)).1
  have hmt := main_term n (fun j => dens A.card (blk W j) (cU (mm a n j)))
    (fun j => ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)))
    (fun j => dens A.card (blk W j) (cE (mm a n j))) hV hsg hε
    (eps_sum A N M W hadm n q0 a h0 ha1 ha2)
  have hkey : ∀ j, ∏ i ∈ range n, dens A.card (blk W i) (if i = j then cE (mm a n i) else cU (mm a n i))
      = ∏ i ∈ range n, (if i = j then dens A.card (blk W i) (cE (mm a n i))
          else dens A.card (blk W i) (cU (mm a n i))) := by
    intro j
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [hWeq, Finset.sum_congr rfl fun j _ => hkey j]
  exact hmt

theorem rem_part (A : Finset ℕ) (W : Finset ℕ) (y n a : ℕ) (hny : 2 ^ 2 ^ n ≤ y ^ 2) :
    ∏ j ∈ range n, mass A.card (blk W j) (cU (mm a n j))
        + ∑ j ∈ range n, ∏ i ∈ range n,
            mass A.card (blk W i) (if i = j then cE (mm a n i) else cU (mm a n i)) ≤
      (y : ℝ) ^ (4 * (A.card + 1) * (2 * a + 5)) := by
  have hg : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hkey : ∀ j, ∏ i ∈ range n, mass A.card (blk W i)
      (if i = j then cE (mm a n i) else cU (mm a n i)) =
      ∏ i ∈ range n, (if i = j then mass A.card (blk W i) (cE (mm a n i))
          else mass A.card (blk W i) (cU (mm a n i))) := by
    intro j
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> rfl
  simp only [hkey]
  have hP := prod_add_ge n (fun j => mass A.card (blk W j) (cU (mm a n j)))
    (fun j => mass A.card (blk W j) (cE (mm a n j)))
    (fun j => mass_nonneg _ hg _ _) (fun j => mass_nonneg _ hg _ _)
  refine le_trans hP ?_
  have h1 : ∏ j ∈ range n, (mass A.card (blk W j) (cU (mm a n j)) + mass A.card (blk W j) (cE (mm a n j)))
      ≤ ∏ j ∈ range n, (1 + (A.card : ℝ) * ((blk W j).card : ℝ)) ^ (mm a n j + 1) := by
    apply Finset.prod_le_prod
    · intro j _
      exact add_nonneg (mass_nonneg _ hg _ _) (mass_nonneg _ hg _ _)
    · intro j _
      exact mass_le _ hg _ _
  have h2 := rem_bound A.card a n (blk W) (fun j => blk_card W j)
  have h3 : ((2 : ℝ) ^ 2 ^ n) ^ (2 * (A.card + 1) * (2 * a + 5)) ≤
      (y : ℝ) ^ (4 * (A.card + 1) * (2 * a + 5)) := by
    have hny' : (2 : ℝ) ^ 2 ^ n ≤ (y : ℝ) ^ 2 := by exact_mod_cast hny
    calc ((2 : ℝ) ^ 2 ^ n) ^ (2 * (A.card + 1) * (2 * a + 5))
        ≤ ((y : ℝ) ^ 2) ^ (2 * (A.card + 1) * (2 * a + 5)) :=
          pow_le_pow_left₀ (by positivity) hny' _
      _ = (y : ℝ) ^ (4 * (A.card + 1) * (2 * a + 5)) := by
          rw [← pow_mul]
          congr 1
          ring
  exact le_trans h1 (le_trans h2 h3)

end OMA.Brun

namespace Erdos853Sieve
open Finset OMA.Brun

/-- Admissibility for offsets of any size. -/
private def Local (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
  (∀ b ∈ W, Set.InjOn (fun a : ℕ => (a : ZMod b)) (A : Set ℕ)) ∧
  (W : Set ℕ).Pairwise Nat.Coprime ∧ ∀ b ∈ W, N < b ∧ M.Coprime b

private theorem residueCount (A : Finset ℕ) (M b : ℕ)
    (inj : Set.InjOn (fun a : ℕ => (a : ZMod b)) (A : Set ℕ)) (hb : 0 < b)
    (hc : Nat.Coprime M b) :
    ((range b).filter (fun r => ∃ a ∈ A, b ∣ a + M * r)).card = A.card := by
  choose f hf using fun a => hit_exists M b a (by omega) hc
  have himg : (range b).filter (fun r => ∃ a ∈ A, b ∣ a + M * r) = A.image f := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hr, a, ha, hdvd⟩
      exact ⟨a, ha, (hit_inj M b a r (f a) hc hr (hf a).1 hdvd (hf a).2).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(hf a).1, a, ha, (hf a).2⟩
  rw [himg, Finset.card_image_of_injOn]
  intro a ha a' ha' heq
  have h1 := (hf a).2
  rw [heq] at h1

  have h2 := (hf a').2
  have z1 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
  have z2 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
  push_cast at z1 z2
  exact inj ha ha' (add_right_cancel (z1.trans z2.symm))

private theorem periodCount (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Local A N M W)
    (S : Finset ℕ) (hS : S ⊆ W) :
    ((range (∏ b ∈ S, b)).filter (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k)).card =
      A.card ^ S.card := by
  revert hS
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert b S hbS ih =>
    intro hS
    have hbW : b ∈ W := hS (Finset.mem_insert_self b S)
    have hSW : S ⊆ W := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have ih' := ih hSW
    have hbN := (hadm.2.2 b hbW).1
    have hc : Nat.Coprime M b := (hadm.2.2 b hbW).2
    have hbpos : 0 < b := by omega
    have hSpos : 0 < ∏ x ∈ S, x := Finset.prod_pos (fun x hx => by
      have := (hadm.2.2 x (hSW hx)).1
      omega)
    have hcop : Nat.Coprime b (∏ x ∈ S, x) := by
      apply Nat.Coprime.prod_right
      intro x hx
      apply hadm.2.1 (Finset.mem_coe.mpr hbW) (Finset.mem_coe.mpr (hSW hx))
      rintro rfl
      exact hbS hx
    have hfilt : (range (b * ∏ x ∈ S, x)).filter (fun k => ∀ y ∈ insert b S, ∃ a ∈ A, y ∣ a + M * k) =
        (range (b * ∏ x ∈ S, x)).filter (fun k => (∃ a ∈ A, b ∣ a + M * (k % b)) ∧
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * (k % ∏ x ∈ S, x))) := by
      apply Finset.filter_congr
      intro k _
      have hb' : (∃ a ∈ A, b ∣ a + M * k) ↔ (∃ a ∈ A, b ∣ a + M * (k % b)) := by
        simp only [hit_mod]
      have hS' : (∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * k) ↔
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * (k % ∏ x ∈ S, x)) := by
        constructor
        · intro h y hy
          obtain ⟨a, ha, hd⟩ := h y hy
          have hdv : y ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem (fun c => c) hy
          exact ⟨a, ha, (hit_mod_of_dvd y _ a M k hdv).mpr hd⟩
        · intro h y hy
          obtain ⟨a, ha, hd⟩ := h y hy
          have hdv : y ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem (fun c => c) hy
          exact ⟨a, ha, (hit_mod_of_dvd y _ a M k hdv).mp hd⟩
      simp only [Finset.forall_mem_insert]
      exact and_congr hb' hS'
    have hcrt : ((range (b * ∏ x ∈ S, x)).filter (fun k => (∃ a ∈ A, b ∣ a + M * (k % b)) ∧
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * (k % ∏ x ∈ S, x)))).card =
        ((range b).filter (fun r => ∃ a ∈ A, b ∣ a + M * r)).card *
          ((range (∏ x ∈ S, x)).filter (fun r => ∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * r)).card :=
      crt_card b (∏ x ∈ S, x) hcop hbpos hSpos (fun r => ∃ a ∈ A, b ∣ a + M * r)
        (fun r => ∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * r)
    rw [Finset.prod_insert hbS, Finset.card_insert_of_notMem hbS, pow_succ', hfilt, hcrt,
      residueCount A M b (hadm.1 b hbW) hbpos hc, ih']

private theorem countBound (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Local A N M W)
    (S : Finset ℕ) (hS : S ⊆ W) (x : ℕ) :
    |∑ k ∈ Icc 1 x, ind A M S k - x * ∏ b ∈ S, ((A.card : ℝ) / (b : ℝ))| ≤
      (A.card : ℝ) ^ S.card := by
  have hdpos : 0 < ∏ b ∈ S, b := Finset.prod_pos (fun b hb => by
    have := (hadm.2.2 b (hS hb)).1
    omega)
  have key : ∀ k, ∀ b ∈ S, ∀ a, b ∣ a + M * (k + ∏ c ∈ S, c) ↔ b ∣ a + M * k := by
    intro k b hb a
    have hbd : b ∣ ∏ c ∈ S, c := Finset.dvd_prod_of_mem (fun c => c) hb
    have h := hit_mod_of_dvd b (∏ c ∈ S, c) a M (k + ∏ c ∈ S, c) hbd
    rw [Nat.add_mod_right, hit_mod_of_dvd b (∏ c ∈ S, c) a M k hbd] at h
    exact h.symm
  have hper : ∀ k, (∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * (k + ∏ c ∈ S, c)) ↔
      (∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k) := by
    intro k
    constructor
    · intro h b hb
      obtain ⟨a, ha, hd⟩ := h b hb
      exact ⟨a, ha, (key k b hb a).mp hd⟩
    · intro h b hb
      obtain ⟨a, ha, hd⟩ := h b hb
      exact ⟨a, ha, (key k b hb a).mpr hd⟩
  have hpc := periodic_count (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k) (∏ c ∈ S, c) hdpos hper x
  have hcard : ((((range (∏ b ∈ S, b)).filter (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k)).card : ℕ) : ℝ) =
      (A.card : ℝ) ^ S.card := by
    rw [periodCount A N M W hadm S hS]
    push_cast
    ring
  have hprod : ∏ b ∈ S, ((A.card : ℝ) / (b : ℝ)) =
      (A.card : ℝ) ^ S.card / ((∏ b ∈ S, b : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  simp only [ind, Finset.sum_boole]
  rw [hprod]
  rw [hcard] at hpc
  exact hpc

private theorem productMain (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Local A N M W)
    (P : ℕ → Finset ℕ) (hPW : ∀ j, P j ⊆ W) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c : ℕ → ℕ → ℝ) (x n : ℕ) (R : Finset ℕ) (hR : R ⊆ W) (hRP : ∀ j, j < n → Disjoint R (P j)) :
    |∑ k ∈ Icc 1 x, ind A M R k * ∏ j ∈ range n, phi A M (P j) (c j) k
        - x * (∏ b ∈ R, ((A.card : ℝ) / (b : ℝ))) * ∏ j ∈ range n, dens A.card (P j) (c j)| ≤
      (A.card : ℝ) ^ R.card * ∏ j ∈ range n, mass A.card (P j) (c j) := by
  induction n generalizing R with
  | zero =>
    simp only [Finset.prod_range_zero, mul_one]
    exact countBound A N M W hadm R hR x
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    exact block_step A M R (P n) (hRP n (Nat.lt_succ_self n)) (c n)
      (fun k => ∏ j ∈ range n, phi A M (P j) (c j) k)
      (∏ j ∈ range n, dens A.card (P j) (c j)) (∏ j ∈ range n, mass A.card (P j) (c j)) x
      (fun S hS => ih (R ∪ S) (Finset.union_subset hR (hS.trans (hPW n)))
        (fun j hj => Finset.disjoint_union_left.mpr
          ⟨hRP j (by omega), Finset.disjoint_of_subset_left hS (hdisj n j (by omega))⟩))


private theorem productCount (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Local A N M W)
    (P : ℕ → Finset ℕ) (hPW : ∀ j, P j ⊆ W) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c : ℕ → ℕ → ℝ) (x n : ℕ) :
    |∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (c j) k
        - x * ∏ j ∈ range n, dens A.card (P j) (c j)| ≤
      ∏ j ∈ range n, mass A.card (P j) (c j) := by
  have h := productMain A N M W hadm P hPW hdisj c x n ∅ (Finset.empty_subset _)
    (fun j _ => Finset.disjoint_empty_left _)
  simpa [ind] using h


private theorem localSieve (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Local A N M W)
    (P : ℕ → Finset ℕ) (n : ℕ) (hPW : ∀ j, P j ⊆ W)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (hm : ∀ j, Even (m j)) (x : ℕ) :
    x * (∏ j ∈ range n, dens A.card (P j) (cU (m j))
          - ∑ j ∈ range n, ∏ i ∈ range n,
              dens A.card (P i) (if i = j then cE (m i) else cU (m i)))
        - (∏ j ∈ range n, mass A.card (P j) (cU (m j))
          + ∑ j ∈ range n, ∏ i ∈ range n,
              mass A.card (P i) (if i = j then cE (m i) else cU (m i))) ≤
      ((sift A M W x).card : ℝ) := by
  have h0 : |∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
      - x * ∏ j ∈ range n, dens A.card (P j) (cU (m j))| ≤
        ∏ j ∈ range n, mass A.card (P j) (cU (m j)) :=
    productCount A N M W hadm P hPW hdisj (fun j => cU (m j)) x n
  have h1 : ∀ j, |∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      - x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))| ≤
        ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)) :=
    fun j => productCount A N M W hadm P hPW hdisj (fun i => if i = j then cE (m i) else cU (m i)) x n
  have hs := sieve_sum A M W P n hPW hcov m hm x
  have hl : x * ∏ j ∈ range n, dens A.card (P j) (cU (m j))
      - ∏ j ∈ range n, mass A.card (P j) (cU (m j))
      ≤ ∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (cU (m j)) k := by
    have := (abs_le.mp h0).1
    linarith
  have hu : ∀ j, ∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      ≤ x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)) := by
    intro j
    have := (abs_le.mp (h1 j)).2
    linarith
  have hsumu : ∑ j ∈ range n, ∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      ≤ ∑ j ∈ range n, (x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i))) :=
    Finset.sum_le_sum (fun j _ => hu j)
  have hsplit : ∑ j ∈ range n, (x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)))
      = x * ∑ j ∈ range n, ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∑ j ∈ range n, ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hD : x * (∏ j ∈ range n, dens A.card (P j) (cU (m j))
      - ∑ j ∈ range n, ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i)))
      = x * ∏ j ∈ range n, dens A.card (P j) (cU (m j))
        - x * ∑ j ∈ range n, ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i)) :=
    mul_sub _ _ _
  linarith

/-- For two sites, Brun's lower bound is uniform in their locations and the
step. The sieve range is any fixed power allowed by the universal exponent D. -/
private theorem twoSiteLower : ∃ D : ℕ, 2 ≤ D ∧ D ≤ 6844 ∧ ∀ {A W : Finset ℕ} {M x y : ℕ},
    A.card = 2 → Local A 2 M W → 2 ≤ y → 16 ≤ x → y^D ≤ x →
    (∀ p ∈ W, p ≤ y) →
    (1/4:ℝ)*x*(∏ p ∈ W, (1-2/(p:ℝ))) ≤ (sift A M W x).card := by
  let q0 : ℕ := 72
  let a : ℕ := 140
  have h0 : 2*(18*((2:ℕ):ℝ)) ≤ q0 := by norm_num [q0]
  have h1 : q0 ≤ 2*a+1 := by decide
  have term : Real.exp 144 ≤ (2:ℝ)^208 := by
    rw [←Real.exp_log (pow_pos (by norm_num : (0:ℝ)<2) 208), Real.exp_le_exp, Real.log_pow]
    norm_num1
    linarith only [Real.log_two_gt_d9]
  have h2 : Real.exp ((((2:ℕ):ℝ)+2)*(18*((2:ℕ):ℝ)))*2^q0 ≤ 2^(2*a) := by
    have mul := mul_le_mul_of_nonneg_right term (by positivity : 0 ≤ (2:ℝ)^72)
    rw [← pow_add] at mul
    rw [show (((2:ℕ):ℝ)+2)*(18*((2:ℕ):ℝ))=144 by norm_num]
    exact mul
  let E := 4*(2+1)*(2*a+5)
  refine ⟨2*(E+2), by omega, by decide, ?_⟩
  intro A W M x y two localAdm hy hx wide cut
  let A₀ := Icc 1 2
  have two₀ : A₀.card=2 := by decide
  have adm₀ : Adm A₀ 2 M W := ⟨fun _ h => h,localAdm.2⟩
  obtain ⟨n,hn,hyn,hny⟩ := exists_n y hy
  have cover := blk_cover W n hn (fun b hb => ⟨by have := (localAdm.2.2 b hb).1; omega, (cut b hb).trans hyn⟩)
  have lower := localSieve A 2 M W localAdm (blk W) n (blk_sub W) (blk_disj W) cover
    (fun j => mm a n j) (fun j => mm_even a n j) x
  have model := main_part A₀ 2 M W adm₀ n q0 a hn (fun p hp => (cut p hp).trans hyn)
    (by simpa only [two₀] using h0) h1 (by simpa only [two₀] using h2)
  have errors := rem_part A W y n a hny
  rw [two₀] at model
  rw [two] at errors lower
  have estimate := mul_le_mul_of_nonneg_left model (Nat.cast_nonneg (α := ℝ) x)
  apply final_num x y 2 E _ _ hx wide
  · exact V_ge 2 y (by omega) W (fun b hb => ⟨(localAdm.2.2 b hb).1,cut b hb⟩)
  · have combined := (sub_le_sub estimate errors).trans lower
    simpa only [E, Nat.cast_ofNat, mul_left_comm, mul_comm, mul_assoc] using combined

open Nat
private def sieved (M y : ℕ) := ((y+1).primesBelow).filter fun p => ¬p ∣ M

private theorem padded_offsets (B d y : ℕ) :
    ∃ e : ℕ, B<e ∧ ∀ p : ℕ, p.Prime → p ≤ y →
      ¬ B ≡ e [MOD p] ∧ (p ∣ d ∨ B+d ≡ e [MOD p]) := by
  let f (p : ℕ) := if p ∣ d then B+1 else B+d
  obtain ⟨z,hz⟩ := Erdos853Covering.crt_on_primes (Nat.primesLE y) (fun _ hp => (Nat.mem_primesLE.mp hp).2) f
  let e := z+(B+1)*primorial y
  have room := Nat.le_mul_of_pos_right (B+1) (primorial_pos y)
  refine ⟨e,by dsimp [e]; omega,?_⟩
  intro p hp small
  have pd := (hp.dvd_primorial_iff).mpr small
  have he : e ≡ f p [MOD p] := by
    have e0 : e ≡ z [MOD p] := by
      change (z+(B+1)*primorial y) % p = z%p
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right pd _), Nat.add_zero, Nat.mod_mod]
    exact e0.trans (hz p (Nat.mem_primesLE.mpr ⟨small,hp⟩))
  by_cases divides : p ∣ d
  · rw [show f p = B+1 from if_pos divides] at he
    refine ⟨?_, Or.inl divides⟩
    intro eq
    have bad : p ∣ 1 := by
      have zc' : B+0 ≡ B+1 [MOD p] := by simpa using eq.trans he
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' B zc').symm
    exact hp.not_dvd_one bad
  · rw [show f p = B+d from if_neg divides] at he
    refine ⟨?_,Or.inr he.symm⟩
    intro eq
    have zc' : B+0 ≡ B+d [MOD p] := by simpa using eq.trans he
    exact divides (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' B zc').symm)

/-- Uniform simultaneous avoidance of prime factors up to y for both forms.
The range y^D ≤ x holds with a single absolute exponent. -/
theorem powerRoughPairs : ∃ D : ℕ, 2 ≤ D ∧ D ≤ 6844 ∧ ∀ M B d x y : ℕ,
    2 ∣ M → B.Coprime M → (B+d).Coprime M → 2 ≤ y → 16 ≤ x → y^D ≤ x →
    ∃ k ∈ Icc 1 x, ∀ p : ℕ, p.Prime → p ≤ y → ¬p ∣ B+M*k ∧ ¬p ∣ (B+d)+M*k := by
  classical
  obtain ⟨D,hD,cap,lower⟩ := twoSiteLower
  refine ⟨D,hD,cap,?_⟩
  intro M B d x y even left right hy hx wide
  obtain ⟨e,eb,padded⟩ := padded_offsets B d y
  let A : Finset ℕ := {B,e}
  let W := sieved M y
  have two : A.card=2 := by simp [A,eb.ne]
  have info {p : ℕ} (h : p ∈ W) : p.Prime ∧ p ≤ y ∧ ¬p ∣ M := by
    obtain ⟨p0,p1⟩ := Finset.mem_filter.mp h
    obtain ⟨l,pr⟩ := mem_primesBelow.mp p0
    exact ⟨pr,by omega,p1⟩
  have adm : Local A 2 M W := by
    refine ⟨?_,?_,?_⟩
    · intro p pw
      obtain ⟨pr,small,-⟩ := info pw
      have ne := (padded p pr small).1
      intro u hu v hv eq
      have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
      simp only [A,Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · rfl
      · exact (ne h).elim
      · exact (ne h.symm).elim
      · rfl
    · intro p hp q hq neq
      exact ((info hp).1.coprime_iff_not_dvd).mpr fun h => neq ((Nat.prime_dvd_prime_iff_eq (info hp).1 (info hq).1).mp h)
    · intro p pw
      obtain ⟨pr,-,nd⟩ := info pw
      refine ⟨?_,(pr.coprime_iff_not_dvd.mpr nd).symm⟩
      have h2 := pr.two_le
      by_contra! h
      exact nd (show p∣M from (by omega : p=2) ▸ even)
  have positive : 0 < ∏ p ∈ W, (1-2/(p:ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have lt : (2:ℝ)<p := by exact_mod_cast (adm.2.2 p hp).1
    rw [sub_pos, div_lt_one (by linarith : 0 < (p:ℝ))]
    exact lt
  have bound := lower two adm hy hx wide (fun p hp => (info hp).2.1)
  have xc : 0 < (x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have nonempty : (sift A M W x).Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (show 0 < ((sift A M W x).card : ℝ) from (by positivity : 0 < (1/4:ℝ)*x*∏ p ∈ W, (1-2/(p:ℝ))).trans_le bound)
  obtain ⟨k,hk⟩ := nonempty
  obtain ⟨ki,avoid⟩ := Finset.mem_filter.mp hk
  refine ⟨k,ki,?_⟩
  intro p pr small
  by_cases div : p ∣ M
  · have term : p ∣ M*k := dvd_mul_of_dvd_left div _
    constructor
    · exact fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,(Nat.dvd_add_iff_left term).mpr h,div⟩) left
    · exact fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,(Nat.dvd_add_iff_left term).mpr h,div⟩) right
  · have pw : p ∈ W := Finset.mem_filter.mpr ⟨mem_primesBelow.mpr ⟨by omega,pr⟩,div⟩
    have l := avoid p pw B (by simp [A])
    have r := avoid p pw e (by simp [A])
    refine ⟨l,?_⟩
    rcases (padded p pr small).2 with dup|sep
    · intro h
      apply l
      rw [show (B+d)+M*k = (B+M*k)+d by omega] at h
      exact (Nat.dvd_add_iff_left dup).mpr h
    · exact fun h => r (((sep.add_right (M*k)).dvd_iff dvd_rfl).mp h)

end Erdos853Sieve

namespace Erdos853Sieve
open Nat Real

/-- Bounding every prime divisor from below bounds the count including multiplicity. -/
theorem factor_count {n R : ℕ} {H : ℝ} (pos : 0<n) (one : 1<H)
    (size : (n:ℝ) ≤ H^R) (rough : ∀ l : ℕ, l.Prime → (l:ℝ)≤H → ¬l∣n) :
    n.primeFactorsList.length ≤ R := by
  have prod_bound (s : List ℕ) (large : ∀ l ∈ s, H ≤ (l:ℝ)) : H^s.length ≤ (s.prod:ℕ) := by
    induction s with
    | nil => simp
    | cons l s ih =>
      rw [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ, mul_comm (H^s.length)]
      exact mul_le_mul (large l (List.mem_cons_self ..))
        (ih fun p h => large p (List.mem_cons_of_mem _ h)) (by positivity) (Nat.cast_nonneg _)
  have compare := prod_bound n.primeFactorsList (fun l h => by
    by_contra! less
    exact rough l (prime_of_mem_primeFactorsList h) less.le (dvd_of_mem_primeFactorsList h))
  rw [prod_primeFactorsList pos.ne'] at compare
  exact (pow_le_pow_iff_right₀ one).mp (compare.trans size)

end Erdos853Sieve

namespace Erdos853Height
open Erdos853Covering Finset Nat Real Filter Set
open scoped Topology

/-- All intermediate positions have a fixed divisor on the progression.
The shift is even and is in the requested logarithmic band. -/
structure Cover (X p₀ : ℕ) (a b : ℝ) where
  W : ℕ
  r : ℕ
  d : ℕ
  wpos : 1 ≤ W
  squarefree : Squarefree W
  modulus : (W:ℝ) ≤ (X:ℝ)^(1/100:ℝ)
  except : p₀.Prime → ¬p₀∣W
  smooth : ∀ l : ℕ, l.Prime → l∣W → (l:ℝ) ≤ Real.log X/250
  base : r<W
  even : 2∣d
  lower : a*Real.log X < d
  upper : (d:ℝ) < b*Real.log X
  adjacent : ResidueGap W r d


end Erdos853Height

namespace Erdos853Height
open Erdos853Covering Finset Nat Real Filter Set
open scoped Topology

/-- Fixing the covered residue before sieving leaves enough translates in
the dyadic block to remove prime factors up to a fixed power of the height. -/
theorem powerRoughOnEveryCover : ∃ J : ℕ, 0<J ∧ J≤20532 ∧
    ∀ᶠ X : ℕ in atTop, ∀ (p₀ : ℕ) {a b : ℝ} (c : Cover X p₀ a b), ∃ p : ℕ,
      X ≤ p ∧ p ≤ 2*X ∧ p ≡ c.r [MOD c.W] ∧
      (∀ l : ℕ, l.Prime → (l:ℝ) ≤ (X:ℝ)^(1/(J:ℝ)) → ¬l∣p ∧ ¬l∣p+c.d) ∧
      ∀ j : ℕ, 0<j → j<c.d → ∃ l : ℕ, l.Prime ∧ (l:ℝ) ≤ Real.log X/250 ∧ l∣p+j := by
  obtain ⟨D,Dmin,Dcap,sieve⟩ := Erdos853Sieve.powerRoughPairs
  let J := 3*D
  have jp : 0<J := by dsimp [J]; omega
  have jr : 0<(J:ℝ) := by exact_mod_cast jp
  refine ⟨J,jp,by dsimp [J]; omega,?_⟩
  have far := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop ((J:ℝ)*Real.log 8))
  filter_upwards [far,eventually_ge_atTop 2] with X loglarge two
  intro p₀ a b c
  change (J:ℝ)*Real.log 8 ≤ Real.log X at loglarge
  let H := Real.exp (Real.log X/(J:ℝ))
  have X1 : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have xp := zero_lt_one.trans X1
  have h8 : 8 ≤ H := by
    calc
      _ = Real.exp (Real.log 8) := (Real.exp_log (by norm_num : (0:ℝ)<8)).symm
      _ ≤ H := Real.exp_le_exp.mpr ((le_div_iff₀ jr).mpr (by linarith only [loglarge]))
  have hx : H=(X:ℝ)^(1/(J:ℝ)) := by
    rw [Real.rpow_def_of_pos xp]; dsimp [H]; congr 1; ring
  let Z := H^D
  have hz : 8 ≤ Z := calc
    _ ≤ H := h8
    _ = H^1 := (pow_one H).symm
    _ ≤ Z := pow_le_pow_right₀ (by linarith) (by omega)
  have cube : Z^3=(X:ℝ) := by
    dsimp [Z,H]; rw [←pow_mul,←Real.exp_nat_mul]
    convert Real.exp_log xp using 1
    congr 1
    dsimp [J]
    push_cast
    field_simp
  have wsmall : (c.W:ℝ) ≤ Z := by
    have est := Real.rpow_le_rpow_of_exponent_le X1.le (by norm_num : (1/100:ℝ) ≤ 1/3)
    apply c.modulus.trans (est.trans ?_)
    rw [←cube, ←Real.rpow_natCast Z 3, ←Real.rpow_mul (by linarith)]
    norm_num
  let y := ⌊H⌋₊
  let x := y^D
  have y4 : 4≤y := Nat.le_floor (by change (4:ℝ)≤H; linarith)
  have x16 : 16≤x := (Nat.pow_le_pow_left y4 2).trans (Nat.pow_le_pow_right (by omega) Dmin)
  have xZ : (x:ℝ)≤Z := by exact_mod_cast pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le (by linarith : 0≤H)) D
  let r := if 2∣c.r then c.r+c.W else c.r
  have rm : r ≡ c.r [MOD c.W] := by dsimp [r]; split_ifs <;> simp [Nat.ModEq]
  have rsmall : r ≤ 2*c.W := by have := c.base; dsimp [r]; split_ifs <;> omega
  have rodd : ¬2∣r := by
    dsimp [r]; split_ifs with h
    · have hW : ¬2∣c.W := fun hW => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,h,hW⟩) c.adjacent.left_unit
      omega
    · assumption
  let step := 2*c.W
  let B := r+step*(X/step+1)
  have Bmod : B ≡ c.r [MOD c.W] := by
    have h : B ≡ r [MOD step] := by simp [B,Nat.ModEq]
    exact (h.of_dvd (show c.W∣step from dvd_mul_left _ _)).trans rm
  have Bodd : ¬2∣B := by
    dsimp [B,step]; intro h; apply rodd
    exact (Nat.dvd_add_iff_left (by exact dvd_mul_of_dvd_left (dvd_mul_right 2 c.W) _)).mpr h
  have cop (u v : ℕ) (h : u ≡ v [MOD c.W]) (odd : ¬2∣u) (unit : v.Coprime c.W) :
      u.Coprime step := ((Nat.coprime_mul_iff_right).mpr
        ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm,
          (show u.gcd c.W=1 by rw [h.gcd_eq]; exact unit)⟩)
  have Bunit := cop _ _ Bmod Bodd c.adjacent.left_unit
  have Bplus := cop _ _ (Bmod.add_right c.d) (by have := c.even; omega) c.adjacent.right_unit
  obtain ⟨k,ki,clean⟩ := sieve step B c.d x y (dvd_mul_right _ _) Bunit Bplus (by omega) x16 le_rfl
  let p := B+step*k
  have wpos := c.wpos
  have stepPos : 0<step := by dsimp [step]; omega
  have decomp := Nat.mod_add_div X step
  have rem := Nat.mod_lt X stepPos
  have Blo : X≤B := by dsimp [B]; rw [Nat.mul_add,Nat.mul_one]; omega
  have Bupp : B≤X+4*c.W := by dsimp [B]; rw [Nat.mul_add,Nat.mul_one]; dsimp [step] at *; omega
  have kx := (mem_Icc.mp ki).2
  have prange : (p:ℝ) ≤ 2*(X:ℝ) := by
    have Bs : (B:ℝ) ≤ X+4*(c.W:ℝ) := by exact_mod_cast Bupp
    have prod := mul_le_mul wsmall ((Nat.cast_le.mpr kx).trans xZ) (Nat.cast_nonneg k) (by linarith : 0≤Z)
    dsimp [p,step]; push_cast
    nlinarith only [Bs,wsmall,prod,cube,mul_nonneg (by linarith : 0≤Z-7) (sq_nonneg Z),
      mul_nonneg (by linarith : 0≤Z-1) (by linarith : 0≤Z)]
  have pmod : p ≡ c.r [MOD c.W] := by
    have h : p ≡ B [MOD step] := by simp [p,Nat.ModEq]
    exact (h.of_dvd (show c.W∣step from dvd_mul_left _ _)).trans Bmod
  refine ⟨p,by dsimp [p]; omega,by exact_mod_cast prange,pmod,?_,?_⟩
  · intro l prime small
    rw [←hx] at small
    simpa only [p,add_assoc,add_comm,add_left_comm] using clean l prime (Nat.le_floor small)
  · intro j jl ju
    obtain ⟨l,pl,ltg,lW⟩ := Nat.Prime.not_coprime_iff_dvd.mp (c.adjacent.interior j jl ju)
    exact ⟨l,pl,c.smooth l pl lW,((pmod.add_right j).dvd_iff lW).mpr ltg⟩

end Erdos853Height

namespace Erdos853Shifts
open Nat Finset Filter Real Erdos853Covering
open scoped Topology

noncomputable def cutoff (X k : ℕ) : ℕ := ⌊Real.log X/(8000*k)⌋₊

noncomputable def wheel (X k e : ℕ) : ℕ :=
  ∏ p ∈ (primesLE (16*cutoff X k)).erase e, p

/-- One modulus (with one arbitrary exception) serves every even d in the
whole logarithmic range, at each sufficiently large X. Its power as well
as the sizes of all its prime factors are controlled. -/
theorem logarithmic_exact_shifts (C k : ℕ) (hk : 0<k) :
    ∀ᶠ X : ℕ in atTop, ∀ e : ℕ,
      let W := wheel X k e
      0<W ∧ Squarefree W ∧ (e.Prime → ¬e∣W) ∧ (W:ℝ)^k ≤ (X:ℝ)^(1/100:ℝ) ∧
      (∀ p : ℕ, p.Prime → p∣W → (k:ℝ)*p ≤ Real.log X/250) ∧
      ∀ d : ℕ, 0<d → 2∣d → (d:ℝ) ≤ C*Real.log X → ∃ r<W, ResidueGap W r d := by
  let B : ℕ := 8000*k
  have Bp : 0 < B := by dsimp [B]; omega
  have Br : 0 < (B:ℝ) := by exact_mod_cast Bp
  have kR : 0 < (k:ℝ) := by exact_mod_cast hk
  let D := 2*C*B
  have cut : Tendsto (fun X => cutoff X k) atTop atTop := by
    have := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_mul_const
      (show 0<(8000*(k:ℝ))⁻¹ by positivity)
    simpa [cutoff,div_eq_mul_inv,Function.comp_def] using tendsto_nat_floor_atTop.comp this
  filter_upwards [cut.eventually (all_even_gaps D),cut.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 2] with X choices c1 x2
  intro e
  let m := cutoff X k
  let P := (primesLE (16*m)).erase e
  let W := wheel X k e
  have xp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have xl : 0≤Real.log X := Real.log_natCast_nonneg _
  have cm : (m:ℝ) ≤ Real.log X/(B:ℝ) := by
    change (⌊Real.log X/(8000*k)⌋₊:ℝ) ≤ _
    simpa [B] using Nat.floor_le (div_nonneg xl Br.le : 0≤Real.log X/(B:ℝ))
  have floor_hi : Real.log X/(B:ℝ) < (m:ℝ)+1 := by
    simpa [m,cutoff,B] using Nat.lt_floor_add_one (Real.log X/(B:ℝ))
  have low := (le_div_iff₀ Br).mp cm
  have high := (div_lt_iff₀ Br).mp floor_hi
  have ilow : (m:ℝ)*(8000*k) ≤ Real.log X := by simpa [B] using low
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast c1
  have pp (p : ℕ) (hp : p∈P) := (mem_primesLE.mp (mem_erase.mp hp).2).2
  have size (p : ℕ) (hp : p∈P) := (mem_primesLE.mp (mem_erase.mp hp).2).1
  have wp : 0<W := Finset.prod_pos fun p hp => (pp p hp).pos
  have dvd : W∣primorial (16*m) := prod_primes_dvd_primorial P (fun p hp => ⟨pp p hp,size p hp⟩)
  have w4 : W ≤ 4^(16*m) := (Nat.le_of_dvd (primorial_pos _) dvd).trans (primorial_le_four_pow _)
  have mem (p : ℕ) (pr : p.Prime) (hd : p∣W) : p∈P := by
    change p∣∏ q∈P,q at hd
    obtain ⟨q,hq,pq⟩ := (pr.prime.dvd_finsetProd_iff id).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq pr (pp q hq)).mp pq]
  refine ⟨wp,squarefree_prod_primes P pp,fun pr h => (mem_erase.mp (mem e pr h)).1 rfl,?_,?_,?_⟩
  · have l4 : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      norm_num
      linarith only [Real.log_two_lt_d9]
    have lim : (16*(m:ℝ)*k)*Real.log 4 ≤ Real.log X*(1/100) := by
      nlinarith only [mul_le_mul_of_nonneg_left l4 (show 0≤16*(m:ℝ)*k by positivity),ilow,xl]
    calc
      (W:ℝ)^k ≤ ((4:ℝ)^(16*m))^k :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast w4) _
      _ = Real.exp ((16*(m:ℝ)*k)*Real.log 4) := by
        rw [←pow_mul,← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        push_cast
        congr 1
        ring
      _ ≤ _ := by rw [Real.rpow_def_of_pos xp]; exact Real.exp_le_exp.mpr lim
  · intro p pr div
    have bound : (p:ℝ) ≤ 16*(m:ℝ) := by exact_mod_cast size p (mem p pr div)
    nlinarith only [mul_le_mul_of_nonneg_left bound kR.le,ilow,xl]
  · intro d dp even ds
    have bound := mul_le_mul_of_nonneg_left high.le (Nat.cast_nonneg C (α:=ℝ))
    have cap := mul_le_mul_of_nonneg_right (show (m:ℝ)+1 ≤ 2*m by linarith)
      (mul_nonneg (Nat.cast_nonneg C (α:=ℝ)) Br.le)
    have range : d≤D*m := by
      apply (Nat.cast_le (α:=ℝ)).mp
      dsimp [D]
      push_cast
      linarith only [ds,bound,cap]
    exact choices e d dp even range

/-- A single exponent works for every fixed C and every even displacement
up to C log X. In the dyadic block all interior positions are divisible
by small primes while both endpoints are free of primes through X^(1/J). -/
theorem exact_rough_endpoints :
    ∃ J : ℕ, 0<J ∧ J≤20532 ∧ ∀ C : ℕ, ∀ᶠ X : ℕ in atTop,
      ∀ e d : ℕ, 0<d → 2∣d → (d:ℝ)≤C*Real.log X → ∃ p : ℕ,
        X≤p ∧ p≤2*X ∧
        (∀ l : ℕ, l.Prime → (l:ℝ) ≤ (X:ℝ)^(1/(J:ℝ)) → ¬l∣p ∧ ¬l∣p+d) ∧
        (∀ j : ℕ, 0<j → j<d → ∃ l : ℕ, l.Prime ∧ (l:ℝ)≤Real.log X/250 ∧ l∣p+j) ∧
        Erdos853Covering.ResidueGap (wheel X 1 e) p d := by
  obtain ⟨J,jp,cap,all⟩ := Erdos853Height.powerRoughOnEveryCover
  refine ⟨J,jp,cap,?_⟩
  intro C
  filter_upwards [all,logarithmic_exact_shifts C 1 (by decide), eventually_ge_atTop 2] with X rough good x2
  intro e d dp even ds
  obtain ⟨wp,sq,except,modulus,smooth,shifts⟩ := good e
  obtain ⟨r,rr,gap⟩ := shifts d dp even ds
  have lp : 0<Real.log X := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  let c : Erdos853Height.Cover X e 0 ((C:ℝ)+1) := ⟨wheel X 1 e,r,d,wp,sq,by simpa using modulus,
    except,fun l pr dvd => by simpa using smooth l pr dvd,rr,even,
    by simpa using (show (0:ℝ)<d by exact_mod_cast dp),by linarith only [ds,lp],gap⟩
  obtain ⟨p,lo,hi,congr,clean,inside⟩ := rough e c
  have mod : p ≡ r [MOD wheel X 1 e] := congr
  have unit (j : ℕ) : (p+j).Coprime (wheel X 1 e) ↔ (r+j).Coprime (wheel X 1 e) := by
    change Nat.gcd _ _ = 1 ↔ Nat.gcd _ _ = 1
    rw [(mod.add_right j).gcd_eq]
  exact ⟨p,lo,hi,clean,inside,⟨dp,by simpa using (unit 0).mpr (by simpa using gap.left_unit),
    (unit d).mpr gap.right_unit,fun j hj lt h => gap.interior j hj lt ((unit j).mp h)⟩⟩

/-- Both endpoints have a uniformly bounded number of prime factors with
multiplicity. The choices realize *every* even shift in the log range. -/
theorem exact_almost_prime_endpoints (C : ℕ) : ∀ᶠ X : ℕ in atTop,
    ∀ d : ℕ, 0<d → 2∣d → (d:ℝ)≤C*Real.log X → ∃ p : ℕ, X≤p ∧ p≤2*X ∧
      p.primeFactorsList.length≤20533 ∧ (p+d).primeFactorsList.length≤20533 ∧
      ∀ j : ℕ, 0<j → j<d → ∃ l : ℕ, l.Prime ∧ (l:ℝ)≤Real.log X/250 ∧ l∣p+j := by
  obtain ⟨J,jp,cap,all⟩ := exact_rough_endpoints
  filter_upwards [all C,logarithmic_exact_shifts C 1 (by decide),
    eventually_ge_atTop (4^J)] with X good wheels big
  intro d dp even ds
  obtain ⟨p,lo,hi,rough,inside,gap⟩ := good 0 d dp even ds
  have x1 : 1≤X := (Nat.one_le_pow _ _ (by decide)).trans big
  have xp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  let H := (X:ℝ)^(1/(J:ℝ))
  have Jpos : (0:ℝ)<J := by exact_mod_cast jp
  have pow : H^J=(X:ℝ) := by
    dsimp [H]
    rw [←Real.rpow_natCast,←Real.rpow_mul xp.le,one_div_mul_cancel (by linarith : (J:ℝ)≠0),Real.rpow_one]
  have four : (4:ℝ)≤H := by
    by_contra! h
    have := pow_lt_pow_left₀ h (by dsimp [H]; positivity) jp.ne'
    rw [pow] at this
    exact (not_lt_of_ge (by exact_mod_cast big : (4:ℝ)^J≤X)) this
  have wd : wheel X 1 0 ≤ X := by
    obtain ⟨_,_,_,sm,_⟩ := wheels 0
    simp only [pow_one] at sm
    have up := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤X by exact_mod_cast x1) (by norm_num : (1/100:ℝ) ≤ 1)
    rw [Real.rpow_one] at up
    exact_mod_cast sm.trans up
  have dl : d ≤ wheel X 1 0 := by
    by_contra! bad
    exact gap.interior _ (wheels 0).1 bad (by simpa only [Nat.coprime_add_self_left] using gap.left_unit)
  have pd : p+d≤3*X := by omega
  have top : ((p+d:ℕ):ℝ) ≤ H^(J+1) := by
    rw [pow_succ,pow]
    exact (show ((p+d:ℕ):ℝ)≤3*X by exact_mod_cast pd).trans (by nlinarith [mul_le_mul_of_nonneg_left four xp.le])
  have pp : (p:ℝ)≤(p+d:ℕ) := by exact_mod_cast Nat.le_add_right p d
  have maxf : J+1≤20533 := by omega
  exact ⟨p,lo,hi,(Erdos853Sieve.factor_count (by omega) (by linarith : 1<H) (pp.trans top)
    (fun l pr lt => (rough l pr lt).1)).trans maxf,
    (Erdos853Sieve.factor_count (by omega) (by linarith : 1<H) top (fun l pr lt => (rough l pr lt).2)).trans maxf,inside⟩

end Erdos853Shifts

open Filter

namespace Erdos853Cover

/-- Every even gap through C log N has a witness below N as soon as the
two endpoints are allowed a bounded number of prime factors. -/
theorem almostPrimeGapsBelow (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → 2 ∣ d → (d : ℝ) ≤ C * Real.log N →
      ∃ a : ℕ, 2 ≤ a ∧ a + d ≤ N ∧
        a.primeFactorsList.length ≤ 20533 ∧ (a + d).primeFactorsList.length ≤ 20533 ∧
        ∀ j : ℕ, 0 < j → j < d → ¬ (a + j).Prime := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (Erdos853Shifts.exact_almost_prime_endpoints (3*C))
  filter_upwards [eventually_ge_atTop ((max B (3*C+4))^2)] with N hN
  let X := N.sqrt
  have large : max B (3*C+4) ≤ X := Nat.le_sqrt'.2 hN
  have Xmin : 3*C+4 ≤ X := (le_max_right ..).trans large
  have Xpos : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have lower : X^2 ≤ N := Nat.sqrt_le' _
  have upper : N ≤ X^3 := by
    have hu := Nat.sqrt_le_add N
    change N ≤ X*X+X+X at hu
    have h := Nat.mul_le_mul_right (X*X) (show 3 ≤ X by omega)
    nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ X by omega)]
  have Npos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by nlinarith)
  have logs : Real.log N ≤ 3 * Real.log X := by
    have h := Real.log_le_log Npos (show (N:ℝ) ≤ (X:ℝ)^3 by exact_mod_cast upper)
    simpa [Real.log_pow] using h
  intro d hd hev hsize
  have ds : (d:ℝ) ≤ ((3*C:ℕ):ℝ)*Real.log X := by
    push_cast
    nlinarith only [hsize,mul_le_mul_of_nonneg_left logs (Nat.cast_nonneg C (α:=ℝ))]
  obtain ⟨a,lo,hi,fa,fb,inside⟩ := hB X ((le_max_left ..).trans large) d hd hev ds
  have logX := Real.log_le_self Xpos.le
  have dtime : d ≤ (3*C)*X := by
    exact_mod_cast ds.trans (mul_le_mul_of_nonneg_left logX (Nat.cast_nonneg (3*C) (α:=ℝ)))
  have cap := Nat.mul_le_mul_right X (show 2+3*C ≤ X by omega)
  refine ⟨a,by omega,by nlinarith only [hi,dtime,cap,lower],fa,fb,?_⟩
  intro j hj hjd hp
  obtain ⟨l,hl,ls,hld⟩ := inside j hj hjd
  have eq := (Nat.prime_dvd_prime_iff_eq hl hp).mp hld
  have hal : X ≤ l := by omega
  have castle : (X:ℝ) ≤ l := by exact_mod_cast hal
  linarith


end Erdos853Cover

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R3.H1 := Erdos853Cover.almostPrimeGapsBelow
