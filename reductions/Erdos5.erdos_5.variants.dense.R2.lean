import FormalConjectures.ErdosProblems.«5»
import Mathlib

/-!
# Density of normalized prime-gap limit points

Credit: @lastguru-net. A covered class has two endpoints coprime to a
punctured primorial and no integer coprime to it between them. The covering
step counts such classes. The distribution step counts classes missed by
prime pairs without any condition on intervening integers. Comparing the
counts supplies a prime pair with a composite interior.

The hypotheses and gap construction are those of `limit_point_set.R2`.
The upstream equivalence `Erdos5.dense_iff_limit_point_set` turns their
limit-point-set equality into the density statement.

The log-normalization proof adapts work by @romanasa, @JamesSlash and
@ishaanzee in the project's Banks–Freiberg–Maynard step.
-/

namespace OMA.R_Erdos5_erdos_5_variants_dense_R2
open Filter Finset Nat Real Set
open scoped Topology Classical

/-- Supply of covered classes. For any fixed length multiplier and exponent,
the estimate is uniform over the omitted prime and the positive even shift. -/
def H1 : Prop :=
  ∀ C k : ℕ, ∀ᶠ m : ℕ in atTop, ∀ e d : ℕ, 0 < d → 2 ∣ d → d ≤ C * m →
    let W := ∏ p ∈ (primesLE (16 * m)).erase e, p
    let covered := (Finset.range W).filter fun r =>
      r.Coprime W ∧ (r+d).Coprime W ∧
        ∀ j : ℕ, 0 < j → j < d → ¬ (r+j).Coprime W
    W^k ≤ covered.card^(k+2)

/-- The open distribution estimate. For one even shift in the requested
band, sufficiently few admissible classes modulo W miss all prime pairs
in the dyadic block. The height, sieve cutoff and omitted prime may vary. -/
def H2 : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ C k : ℕ, ∀ M : ℕ, ∃ X m e d : ℕ,
    M ≤ X ∧ M ≤ m ∧ 0 < d ∧ 2 ∣ d ∧ d ≤ C*m ∧
    a*Real.log X < d ∧ (d : ℝ) < b*Real.log X ∧
    let W := ∏ p ∈ (primesLE (16 * m)).erase e, p
    let missed := (Finset.range W).filter fun r =>
      r.Coprime W ∧ (r+d).Coprime W ∧
        ¬ ∃ p : ℕ, X ≤ p ∧ p ≤ 2*X ∧ p ≡ r [MOD W] ∧ p.Prime ∧ (p+d).Prime
    W < X ∧ missed.card^(k+2) < W^k

open Erdos5

private lemma log_nth_prime_index (n : ℕ) (hn : 1 ≤ n) :
    Real.log (Nat.nth Nat.Prime n) ≤ Real.log (n : ℝ) + Real.log 8 + Real.log (Real.log (Nat.nth Nat.Prime n)) := by
  let p := Nat.nth Nat.Prime n
  change Real.log (p : ℝ) ≤ _
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (p : ℝ) := log_pos (by linarith)
  have hcount : Nat.primeCounting p = n + 1 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting',
      Nat.primeCounting'_nth_eq, if_pos (Nat.prime_nth_prime n)]
  have hcheb := Chebyshev.pi_ge p
  rw [hcount, div_le_iff₀ hlog] at hcheb
  push_cast at hcheb
  have hadd : Real.log ((p : ℝ) + 1) ≤ Real.log 2 + Real.log (p : ℝ) := by
    rw [← log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  have hlog₂ : Real.log (2 : ℝ) ≤ Real.log (p : ℝ) := log_le_log (by norm_num) hp
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    norm_num at h
    linarith
  have hbound : (p : ℝ) ≤ (8 * n) * Real.log (p : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ p by positivity),
      mul_le_mul_of_nonneg_right (show (n : ℝ) + 3 ≤ 4 * n by linarith) hlog.le]
  calc
    Real.log (p : ℝ) ≤ Real.log ((8 * n) * Real.log (p : ℝ)) := log_le_log (by positivity) hbound
    _ = _ := by rw [log_mul (by positivity) hlog.ne', log_mul (by norm_num) (by positivity)]
                ring

private theorem log_normalization : Tendsto (fun n : ℕ => Real.log (Nat.nth Nat.Prime n : ℝ) / Real.log n) atTop (𝓝 1) := by
  let p (n : ℕ) : ℝ := Nat.nth Nat.Prime n
  have hle (n : ℕ) : (n : ℝ) ≤ p n := by
    change (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ)
    exact_mod_cast (Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n)
  have hlogPos (n : ℕ) : 0 < Real.log (p n) := by
    change 0 < Real.log (Nat.nth Nat.Prime n : ℝ)
    exact log_pos (by exact_mod_cast (Nat.prime_nth_prime n).one_lt)
  have hp : Tendsto p atTop atTop := tendsto_atTop_mono hle tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n ↦ Real.log (p n)) atTop atTop := tendsto_log_atTop.comp hp
  have herr : Tendsto (fun n ↦ (Real.log 8 + Real.log (Real.log (p n))) / Real.log (p n)) atTop (𝓝 0) := by
    have hc := (tendsto_const_nhds (x := Real.log 8)).div_atTop hlog
    have hsmall := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
    simpa only [Function.comp_apply, id_eq, ← add_div, add_zero] using hc.add hsmall
  have hinv : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (p n)) atTop (𝓝 1) := by
    have hl : Tendsto (fun n ↦ 1 - (Real.log 8 + Real.log (Real.log (p n))) / Real.log (p n)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub herr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hpos := hlogPos n
      rw [le_div_iff₀ hpos, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
      linarith [log_nth_prime_index n (by omega)]
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hpos := hlogPos n
      have hn' : (1 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hpos, one_mul]
      exact log_le_log (by linarith) (hle n)
  simpa only [inv_div, inv_one, p] using hinv.inv₀ one_ne_zero


/-- If a translate past the modulus has prime endpoints, these primes are consecutive. -/
private theorem gap_of_prime_translate {q s d p : ℕ} (hq : 0 < q) (hd : 0 < d)
    (interior : ∀ j : ℕ, 0 < j → j < d → ¬ (s+j).Coprime q)
    (h : p ≡ s [MOD q]) (hqp : q < p) (hp : p.Prime) (hp' : (p+d).Prime) :
    ∃ i : ℕ, nth Nat.Prime i = p ∧ primeGap i = d := by
  obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
  obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := Nat.Prime) hp'
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hi' : i < k := mono.lt_iff_lt.mp (by rw [hi, hk]; exact Nat.lt_add_of_pos_right hd)
  have eq : k = i+1 := by
    by_contra neq
    have hlo := mono (Nat.lt_succ_self i)
    have hhi := mono (show i+1 < k by omega)
    rw [hi] at hlo
    rw [hk] at hhi
    let n := nth Nat.Prime (i+1)
    change p < n at hlo
    change n < p+d at hhi
    have hnp : n.Prime := nth_mem_of_infinite infinite_setOfPred_prime _
    have unit : n.Coprime q := hnp.coprime_iff_not_dvd.mpr fun hdvd => by
      have := le_of_dvd hq hdvd; omega
    have modn : n ≡ s+(n-p) [MOD q] := by
      simpa only [Nat.add_sub_of_le hlo.le] using h.add_right (n-p)
    have gcd_eq : n.gcd q = (s+(n-p)).gcd q := by
      rw [Nat.gcd_comm n, Nat.gcd_rec q n, Nat.gcd_comm (s+(n-p)), Nat.gcd_rec q (s+(n-p))]
      rw [show n % q = (s + (n-p)) % q from modn]
    exact interior (n-p) (by omega) (by omega) (gcd_eq.symm.trans unit)
  refine ⟨i, hi, ?_⟩
  unfold primeGap
  rw [← eq, hk, hi, Nat.add_sub_cancel_left]


private theorem limit_points_of_gap_heights (input : ∀ a b : ℝ, 0<a → a<b →
    ∃ᶠ X : ℕ in atTop, ∃ i : ℕ, X ≤ nth Nat.Prime i ∧ nth Nat.Prime i ≤ 2*X ∧
      a*Real.log X < primeGap i ∧ (primeGap i : ℝ) < b*Real.log X) :
    Erdos5.limitPointSet = Set.Ici 0 := by
  have pos : Ioi (0:ℝ) ⊆ Erdos5.limitPointSet := by
    intro t ht
    change 0<t at ht
    let f (i : ℕ) := (primeGap i:ℝ)/Real.log (nth Nat.Prime i)
    have cluster : MapClusterPt t atTop f := by
      rw [mapClusterPt_iff_frequently]
      intro U Uopen
      obtain ⟨ε,ep,ball⟩ := Metric.mem_nhds_iff.mp Uopen
      rw [frequently_atTop]
      intro M
      let b := t+ε/2
      have tb : t<b := by dsimp [b]; linarith
      have logbig := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
        (eventually_gt_atTop (t*Real.log 2/ε))
      have allow := logbig.and (eventually_ge_atTop (max 2 (nth Nat.Prime M)))
      obtain ⟨X,⟨i,low,high,lower,upper⟩,large,Xlarge⟩ := ((input t b ht tb).and_eventually allow).exists
      let p := nth Nat.Prime i
      have hi : nth Nat.Prime i = p := rfl
      have first : p.Prime := Nat.prime_nth_prime i
      change X≤p at low
      change p≤2*X at high
      have two := (le_max_left 2 (nth Nat.Prime M)).trans Xlarge
      have X1 : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
      have late : M ≤ i := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_iff_le.mp
        (hi ▸ ((le_max_right 2 _).trans Xlarge).trans low)
      refine ⟨i,late,ball ?_⟩
      change dist (f i) t < ε
      rw [Real.dist_eq, abs_lt]
      dsimp [f]
      rw [hi]
      have xp := Real.log_pos X1
      have lelog := Real.log_le_log (zero_lt_one.trans X1) (show (X:ℝ)≤p by exact_mod_cast low)
      have lp : 0 < Real.log p := xp.trans_le lelog
      have up := Real.log_le_log (by exact_mod_cast first.pos : (0:ℝ)<p)
        (show (p:ℝ) ≤ 2*(X:ℝ) by exact_mod_cast high)
      rw [log_mul (by norm_num) (zero_lt_one.trans X1).ne'] at up
      have big := (div_lt_iff₀ ep).mp large
      change t*Real.log 2 < Real.log X*ε at big
      constructor
      · have lb : (t-ε)*Real.log p < primeGap i := by
          linarith only [mul_le_mul_of_nonneg_left up ht.le, mul_le_mul_of_nonneg_left lelog ep.le, big, lower]
        linarith only [(lt_div_iff₀ lp).mpr lb]
      · have ub : (primeGap i:ℝ) < b*Real.log p := upper.trans_le
          (mul_le_mul_of_nonneg_left lelog (ht.trans tb).le)
        have est := (div_lt_iff₀ lp).mpr ub
        dsimp [b] at est
        linarith
    obtain ⟨s,inc,lim⟩ := cluster.tendsto_subseq
    have product := lim.mul (log_normalization.comp inc.tendsto_atTop)
    have primepos (n : ℕ) : 0<Real.log (nth Nat.Prime n) :=
      log_pos (by exact_mod_cast (prime_nth_prime n).one_lt)
    have endlim : Tendsto (Erdos5.normalizedGap ∘ s) atTop (𝓝 t) := by
      simpa only [Function.comp_def, f, Erdos5.normalizedGap, div_mul_div_cancel₀ (primepos _).ne', mul_one] using product
    exact endlim.mapClusterPt.of_comp inc.tendsto_atTop
  exact Set.Subset.antisymm Erdos5.limitPointSet_subset_Ici
    (by simpa only [closure_Ioi, Erdos5.isClosed_limitPointSet.closure_eq] using closure_mono pos)


theorem main : H1 → H2 → type_of% @Erdos5.erdos_5.variants.dense := by
  classical
  intro supply distribution
  apply Erdos5.dense_iff_limit_point_set.mpr
  apply limit_points_of_gap_heights
  intro a b ha hab
  obtain ⟨C,k,chooseHeight⟩ := distribution a b ha hab
  obtain ⟨cutoff,abundance⟩ := eventually_atTop.mp (supply C k)
  rw [frequently_atTop]
  intro bound
  obtain ⟨X,m,e,d,hX,hm,hd,even,length,lo,hi,small,exceptionBound⟩ :=
    chooseHeight (max bound cutoff)
  let W := ∏ p ∈ (primesLE (16*m)).erase e, p
  let covered := (Finset.range W).filter fun r => r.Coprime W ∧ (r+d).Coprime W ∧
    ∀ j : ℕ, 0 < j → j < d → ¬ (r+j).Coprime W
  let missed := (Finset.range W).filter fun r => r.Coprime W ∧ (r+d).Coprime W ∧
    ¬ ∃ p : ℕ, X ≤ p ∧ p ≤ 2*X ∧ p ≡ r [MOD W] ∧ p.Prime ∧ (p+d).Prime
  have enough : W^k ≤ covered.card^(k+2) :=
    abundance m ((le_max_right _ _).trans hm) e d hd even length
  change missed.card^(k+2) < W^k at exceptionBound
  have escapes : ¬ covered ⊆ missed := by
    intro sub
    exact (not_lt_of_ge (Nat.pow_le_pow_left (Finset.card_le_card sub) _))
      (exceptionBound.trans_le enough)
  obtain ⟨r,good,out⟩ := Finset.not_subset.mp escapes
  obtain ⟨rlt,left,right,interior⟩ := Finset.mem_filter.mp good
  have hit : ∃ p : ℕ, X ≤ p ∧ p ≤ 2*X ∧ p ≡ r [MOD W] ∧ p.Prime ∧ (p+d).Prime := by
    by_contra no
    exact out (Finset.mem_filter.mpr ⟨rlt,left,right,no⟩)
  obtain ⟨p,low,high,residue,pr,pr'⟩ := hit
  have wp : 0 < W := Finset.prod_pos fun q hq =>
    (prime_of_mem_primesLE (mem_erase.mp hq).2).pos
  obtain ⟨n,index,gap⟩ := gap_of_prime_translate wp hd interior residue
    (small.trans_le low) pr pr'
  exact ⟨X,((le_max_left _ _).trans hX),n,index ▸ low,index ▸ high,gap ▸ lo,gap ▸ hi⟩

end OMA.R_Erdos5_erdos_5_variants_dense_R2
