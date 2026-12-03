import research.Resolution.ArcPrincipalTransform
import research.Resolution.LocalArcBlowup
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! Eventual regularity along a nonsingular arc, in terms of the local rings of successive
point blowups. The one-step exceptional factor is proved in `local_arc_chart_kernel`. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
attribute [local instance] RingHom.ker_isPrime
universe u v
variable {D : Type v} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]

/-- A principal arc in a Noetherian local domain with DVR quotient has regular ambient ring. -/
theorem regular_of_principal_arc {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B]
    [IsNoetherianRing B] (f : B →+* D) (onto : Function.Surjective f) {t : B}
    (uniformizer : Irreducible (f t)) (principal : (RingHom.ker f).IsPrincipal) :
    IsRegularLocalRing B := by
  let P := RingHom.ker f
  by_cases zero : P = ⊥
  · have eq := RingEquiv.ofBijective f ⟨(RingHom.injective_iff_ker_eq_bot _).mpr zero, onto⟩
    exact IsRegularLocalRing.of_ringEquiv eq.symm
  obtain ⟨z, hz⟩ := principal.principal
  let M := maximalIdeal B
  have eqM : (maximalIdeal D).comap f = M :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f onto)
  have gen : M = Ideal.span {t,z} := by
    rw [← eqM, arc_closed_point_ideal f onto uniformizer, hz, Ideal.span_insert]
  have rank : M.spanFinrank ≤ 2 := by
    rw [gen]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_singleton z).insert t)).trans
      ((Set.ncard_insert_le t {z}).trans_eq (by simp))
  have small : P < M := by
    apply lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (RingHom.ker_isPrime f).ne_top)
    intro bad
    have mem : t ∈ M := gen ▸ Ideal.subset_span (Set.mem_insert _ _)
    exact uniformizer.ne_zero (show t ∈ RingHom.ker f from bad.symm ▸ mem)
  have h1 : (1 : ℕ∞) ≤ P.height := by
    simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr zero)
  have h2 : (2 : ℕ∞) ≤ M.height := (add_le_add h1 (le_refl 1)).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime small)
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have height : M.height ≤ ringKrullDim B := Ideal.height_le_ringKrullDim_of_ne_top
    (Ideal.IsMaximal.ne_top (maximalIdeal.isMaximal B))
  have rank' : (M.spanFinrank : ℕ∞) ≤ 2 := by exact_mod_cast rank
  have le : ((M.spanFinrank : ℕ∞) : WithBot ℕ∞) ≤ (M.height : WithBot ℕ∞) :=
    WithBot.coe_le_coe.mpr (rank'.trans h2)
  exact le.trans height

variable (A : ℕ → Type u) [∀ n, CommRing (A n)] (t : ∀ n, A n)
    (step : ∀ n, A n →+* A (n+1)) (P : ∀ n, Ideal (A n))

/-- The composite of n local blowup charts multiplies the transformed arc ideal by the
n-th power of the uniformizer. -/
theorem arc_composite_kernel (lift_t : ∀ n, step n (t n) = t (n+1))
    (factor : ∀ n, (P n).map (step n) = Ideal.span {t (n+1)} * P (n+1)) (n : ℕ) :
    ∃ φ : A 0 →+* A n, φ (t 0) = t n ∧ (P 0).map φ = Ideal.span {(t n)^n} * P n := by
  induction n with
  | zero => exact ⟨RingHom.id _, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨φ, ht, hP⟩ := ih
    refine ⟨(step n).comp φ, by rw [RingHom.comp_apply, ht, lift_t], ?_⟩
    rw [← Ideal.map_map, hP, Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_pow,
      lift_t, factor, ← mul_assoc, Ideal.span_singleton_mul_span_singleton, ← pow_succ]

variable [∀ n, IsDomain (A n)] [∀ n, IsLocalRing (A n)] [∀ n, IsNoetherianRing (A n)]

/-- Given the local rings and exceptional factors of the point blowups along an arc,
every ring sufficiently far along the sequence is regular. -/
theorem arc_tower_eventually_regular (f : ∀ n, A n →+* D) (onto : ∀ n, Function.Surjective (f n))
    (uniformizer : ∀ n, Irreducible (f n (t n)))
    [IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker (f 0)))]
    (lift_t : ∀ n, step n (t n) = t (n+1))
    (factor : ∀ n, (RingHom.ker (f n)).map (step n) =
      Ideal.span {t (n+1)} * RingHom.ker (f (n+1))) :
    ∃ N : ℕ, ∀ n ≥ N, IsRegularLocalRing (A n) := by
  obtain ⟨N, a, ha, bound⟩ := arc_rank_one_bound (f 0) (onto 0) (uniformizer 0)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨φ, ht, eq⟩ := arc_composite_kernel A t step (fun i => RingHom.ker (f i)) lift_t factor n
  apply regular_of_principal_arc (f n) (onto n) (uniformizer n)
  apply arc_principal_after_bound φ (RingHom.ker (f 0)) _ (t := t 0) (a := a) (n := n)
  · rw [ht]
    exact fun h => (uniformizer n).ne_zero (by rw [h, map_zero])
  · exact ha
  · intro b hb
    obtain ⟨r, hr⟩ := bound b hb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨r, ?_⟩
    rw [add_comm, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ hr
  · simpa only [ht] using eq
  · exact (RingHom.ker (f n)).fg_of_isNoetherianRing
  · rw [jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_isPrime _).ne_top

end Resolution.Lipman
