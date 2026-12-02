import FormalConjectures.Wikipedia.ResolutionOfSingularities

/-! Resolution for integral curves and integral varieties smooth over them, over a perfect field.

The local commutative algebra and regularity criterion are adapted from
resolutionorg/hironaka at 29f3df958d023a944de44adcca91a18e5dabec88. The
finite normalization of curves is adapted from tamnd/singularity-lean at
3c7e33e5a727e311d688db5f81cd597d1ace4754. Both are Apache-2.0 licensed.
This standalone case uses the pinned definitions of `Scheme.HasResolution`.
-/

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u

namespace AlgebraicGeometry

namespace Scheme

variable (X : Scheme.{u})

/-- `X` is *regular at* `x`, and `x` is a *simple point* of `X`, when the stalk `𝒪_{X,x}` is a
regular local ring [Hir64, Ch. I, p. 163; footnote 29, p. 161]. -/
def IsRegularAt (x : X) : Prop :=
  IsRegularLocalRing (X.presheaf.stalk x)


end Scheme

/-- `X` is *regular* when it is regular at every point.

Relation to the source.
* **Translation.** `IsRegular X` is Hironaka's "$X$ is non-singular": he asks of the resolving
  scheme $\tilde X$ that it be "non-singular in the sense that all the local rings of $\tilde X$
  are regular" [Hir64, Introduction, p. 112]. -/
class IsRegular (X : Scheme.{u}) : Prop where
  isRegularAt : ∀ x : X, X.IsRegularAt x

end AlgebraicGeometry

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u

namespace AlgebraicGeometry

namespace Scheme

variable {X : Scheme.{u}}


/-- The affine-local form of regularity at a point: on an affine open `U ∋ x` with
`𝔮 = hU.primeIdealOf ⟨x, hx⟩` the prime of `x`, `X` is regular at `x` iff the localization
`Γ(X, U)_𝔮` is a regular local ring, because `𝒪_{X,x} ≅ Γ(X, U)_𝔮`
(`IsAffineOpen.isLocalization_stalk`) and regularity is invariant under ring isomorphism. -/
theorem isRegularAt_iff_isRegularLocalRing_localization {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) :
    X.IsRegularAt x ↔
      IsRegularLocalRing (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal) := by
  let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  let e := IsLocalization.algEquiv (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal) (X.presheaf.stalk x)
  exact ⟨fun h => haveI : IsRegularLocalRing (X.presheaf.stalk x) := h
      IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv,
    fun _ => IsRegularLocalRing.of_ringEquiv e.toRingEquiv⟩

end Scheme

variable {X : Scheme.{u}}

theorem isRegular_iff : IsRegular X ↔ ∀ x : X, X.IsRegularAt x :=
  ⟨fun h => h.isRegularAt, fun h => ⟨h⟩⟩


end AlgebraicGeometry

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


namespace IsLocalRing

open IsLocalRing Ideal

universe u

variable {R : Type u} [CommRing R]

/- ### Dimension bookkeeping -/

/-- A ring of finite Krull dimension has a natural number as its dimension. -/
theorem exists_ringKrullDim_eq_natCast (R : Type u) [CommRing R] [FiniteRingKrullDim R] :
    ∃ n : ℕ, ringKrullDim R = n := by
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (ringKrullDim_ne_bot (R := R))
  have ha' : a ≠ ⊤ := by
    rintro rfl
    exact ringKrullDim_ne_top (R := R) ha.symm
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ha'
  exact ⟨n, by rw [← ha, ← hn]; rfl⟩

/- ### Quotients of a local ring -/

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

/-- The exchange step: an element `x ∈ 𝔪 ∖ 𝔪²` replaces one member of a minimal generating system
of `𝔪`: `𝔪 = ⟨x⟩ + ⟨t⟩` with `t.card + 1 = spanFinrank 𝔪`. -/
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

/-- For `x ∈ 𝔪 ∖ 𝔪²` the maximal ideal of `R/⟨x⟩` needs one generator fewer than `𝔪`. -/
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

/- ### Prime avoidance -/

/-- The first step of [Sta, Tag 00NP] and [Mat89, Theorem 14.3]: in a Noetherian local ring of
positive dimension there is `x ∈ 𝔪 ∖ 𝔪²` in no minimal prime, since
`𝔪 ⊄ 𝔪² ∪ P₁ ∪ ⋯ ∪ P_k` by prime avoidance (`Ideal.subset_union_prime`, with `𝔪²` in one of the
two non-prime slots). -/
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

/- ### Quotient by a parameter -/

/-- For `x ∈ 𝔪 ∖ 𝔪²` in a regular local ring, `R/⟨x⟩` is regular local and
`dim R/⟨x⟩ + 1 = dim R` [Sta, Tag 00NQ] (named as in Mathlib pull request 28683).  No
nonzerodivisor hypothesis is used. -/
theorem _root_.IsRegularLocalRing.quotient_span_singleton [IsRegularLocalRing R] {x : R}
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

/- ### Regular local rings are domains -/

/-- The induction on the dimension of [Mat89, Theorem 14.3]: a regular local ring of dimension
`n` is a domain. -/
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
    obtain ⟨hQ, hdim⟩ := IsRegularLocalRing.quotient_span_singleton mem nmem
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

/-- A regular local ring is a domain ([Sta, Tag 00NP], [Mat89, Theorem 14.3]; named as in Mathlib
pull request 28683). -/
theorem isDomain_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R := by
  obtain ⟨n, hn⟩ := exists_ringKrullDim_eq_natCast R
  exact isDomain_of_isRegularLocalRing_of_ringKrullDim_eq n R hn

/-- A regular local ring is a domain, as an instance (as in Mathlib pull request 28683). Its
priority is low, so that where Mathlib derives `IsDomain` otherwise (for a field, say) Mathlib's
derivation is found and statements elaborate as against Mathlib alone. -/
instance (priority := 10) instIsDomainOfIsRegularLocalRing (R : Type u) [CommRing R]
    [IsRegularLocalRing R] : IsDomain R :=
  isDomain_of_isRegularLocalRing R

/- ### The converse -/


section Monomials


end Monomials

end IsLocalRing

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


namespace IsLocalRing

open IsLocalRing Ideal

universe u v

variable {R : Type u} [CommRing R]

section Cotangent

variable [IsLocalRing R] [IsNoetherianRing R] {ι : Type v} (s : ι → R)
  (hs : ∀ i, s i ∈ maximalIdeal R)

/-- By Nakayama's lemma, a family of elements of `𝔪` generates `𝔪` iff its classes span
`𝔪/𝔪²`. -/
theorem span_eq_maximalIdeal_iff_span_toCotangent_eq_top :
    maximalIdeal R = span (Set.range s) ↔
      Submodule.span (ResidueField R)
        (Set.range fun i => (maximalIdeal R).toCotangent ⟨s i, hs i⟩) = ⊤ := by
  have h1 : (Set.range fun i => (maximalIdeal R).toCotangent ⟨s i, hs i⟩) =
      (maximalIdeal R).toCotangent '' Set.range (fun i => (⟨s i, hs i⟩ : maximalIdeal R)) := by
    rw [← Set.range_comp]; rfl
  rw [h1, CotangentSpace.span_image_eq_top_iff,
    ← (Submodule.map_injective_of_injective (Submodule.injective_subtype (maximalIdeal R))).eq_iff,
    Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  have h2 : (maximalIdeal R).subtype '' Set.range (fun i => (⟨s i, hs i⟩ : maximalIdeal R)) =
      Set.range s := by
    rw [← Set.range_comp]; rfl
  rw [h2]
  exact eq_comm

/-- Minimal generating systems of `𝔪` are exactly the families whose classes form a basis of
`𝔪/𝔪²`. -/
theorem span_eq_maximalIdeal_and_card_eq_spanFinrank_iff [Fintype ι] :
    (maximalIdeal R = span (Set.range s) ∧ Fintype.card ι = (maximalIdeal R).spanFinrank) ↔
      ∃ b : Module.Basis ι (ResidueField R) (CotangentSpace R),
        ∀ i, b i = (maximalIdeal R).toCotangent ⟨s i, hs i⟩ := by
  rw [span_eq_maximalIdeal_iff_span_toCotangent_eq_top s hs,
    spanFinrank_maximalIdeal_eq_finrank_cotangentSpace R]
  constructor
  · rintro ⟨hsp, hcard⟩
    have hli : LinearIndependent (ResidueField R)
        (fun i => (maximalIdeal R).toCotangent ⟨s i, hs i⟩) := by
      rw [linearIndependent_iff_card_eq_finrank_span, hcard]
      change _ = Module.finrank _ (Submodule.span _ _)
      rw [hsp, finrank_top]
    exact ⟨Module.Basis.mk hli hsp.ge, fun i => Module.Basis.mk_apply hli hsp.ge i⟩
  · rintro ⟨b, hb⟩
    have hbv : ⇑b = fun i => (maximalIdeal R).toCotangent ⟨s i, hs i⟩ := funext hb
    exact ⟨by rw [← hbv]; exact b.span_eq, Module.finrank_eq_card_basis b ▸ rfl⟩

end Cotangent

section Regular

variable [IsRegularLocalRing R] {n : ℕ} (x : Fin n → R)

/-- A regular system of parameters lies in `𝔪`. -/
theorem x_mem_maximalIdeal_of_span_eq (hx : maximalIdeal R = span (Set.range x)) (i : Fin n) :
    x i ∈ maximalIdeal R :=
  hx ▸ Ideal.subset_span ⟨i, rfl⟩

/-- In a regular local ring of dimension `n`, `𝔪` needs `n` generators. -/
theorem spanFinrank_maximalIdeal_eq_of_natCast_eq (hn : (n : WithBot ℕ∞) = ringKrullDim R) :
    (maximalIdeal R).spanFinrank = n := by
  have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [← hn] at h
  exact_mod_cast h

/-- A regular system of parameters is a basis of `𝔪/𝔪²`. -/
theorem exists_basis_cotangentSpace_of_span_eq (hx : maximalIdeal R = span (Set.range x))
    (hn : (n : WithBot ℕ∞) = ringKrullDim R) :
    ∃ b : Module.Basis (Fin n) (ResidueField R) (CotangentSpace R),
      ∀ i, b i = (maximalIdeal R).toCotangent ⟨x i, hx ▸ Ideal.subset_span ⟨i, rfl⟩⟩ :=
  (span_eq_maximalIdeal_and_card_eq_spanFinrank_iff x (x_mem_maximalIdeal_of_span_eq x hx)).mp
    ⟨hx, by rw [Fintype.card_fin, spanFinrank_maximalIdeal_eq_of_natCast_eq hn]⟩

/-- No member of a regular system of parameters lies in `𝔪²`. -/
theorem notMem_sq_of_span_eq (hx : maximalIdeal R = span (Set.range x))
    (hn : (n : WithBot ℕ∞) = ringKrullDim R) (k : Fin n) : x k ∉ maximalIdeal R ^ 2 := by
  obtain ⟨b, hb⟩ := exists_basis_cotangentSpace_of_span_eq x hx hn
  intro hk
  apply b.ne_zero k
  rw [hb k]
  exact (Ideal.toCotangent_eq_zero _ _).mpr hk


/- ### Quotients by initial segments of a regular system of parameters -/

omit [IsRegularLocalRing R] in
theorem span_image_lt_zero : span (x '' {j : Fin n | j.val < 0}) = ⊥ := by
  have : {j : Fin n | j.val < 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun j hj => Nat.not_lt_zero _ hj
  rw [this, Set.image_empty, Ideal.span_empty]

theorem span_image_lt_of_le (hx : maximalIdeal R = span (Set.range x)) {i : ℕ} (hi : n ≤ i) :
    span (x '' {j : Fin n | j.val < i}) = maximalIdeal R := by
  have : {j : Fin n | j.val < i} = Set.univ := Set.eq_univ_of_forall fun j => lt_of_lt_of_le j.2 hi
  rw [this, Set.image_univ, hx]

omit [IsRegularLocalRing R] in
theorem span_image_lt_succ {i : ℕ} (hi : i < n) :
    span (x '' {j : Fin n | j.val < i + 1}) =
      span (x '' {j : Fin n | j.val < i}) ⊔ span {x ⟨i, hi⟩} := by
  have : {j : Fin n | j.val < i + 1} = insert ⟨i, hi⟩ {j : Fin n | j.val < i} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
    omega
  rw [this, Set.image_insert_eq, Ideal.span_insert, sup_comm]

/-- The classes of `xᵢ, …, x_{n-1}` generate the maximal ideal of `R/Pᵢ`. -/
theorem map_maximalIdeal_quotient_span_image_lt (hx : maximalIdeal R = span (Set.range x))
    (i : ℕ) :
    (maximalIdeal R).map (Ideal.Quotient.mk (span (x '' {j : Fin n | j.val < i}))) =
      span ((Ideal.Quotient.mk (span (x '' {j : Fin n | j.val < i})) ∘ x) '' {j | i ≤ j.val}) := by
  rw [hx, Ideal.map_span, ← Set.range_comp]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : i ≤ j.val
    · exact Ideal.subset_span ⟨j, hj, rfl⟩
    · have h0 : (Ideal.Quotient.mk (span (x '' {j : Fin n | j.val < i})) ∘ x) j = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, not_le.mp hj, rfl⟩)
      rw [h0]
      exact zero_mem _
  · exact Ideal.span_mono (Set.image_subset_range _ _)

/-- The step of the induction: if `R/Pᵢ` is regular of dimension `dim R − i`, the class of `xᵢ`
is not in the square of its maximal ideal, because the classes of `xᵢ, …, x_{n-1}` are a regular
system of parameters of `R/Pᵢ`. -/
theorem mk_notMem_maximalIdeal_sq_of (hx : maximalIdeal R = span (Set.range x))
    (hn : (n : WithBot ℕ∞) = ringKrullDim R) {i : ℕ} (hi : i < n)
    [IsRegularLocalRing (R ⧸ span (x '' {j : Fin n | j.val < i}))]
    (hdim : ringKrullDim (R ⧸ span (x '' {j : Fin n | j.val < i})) + i = ringKrullDim R) :
    Ideal.Quotient.mk (span (x '' {j : Fin n | j.val < i})) (x ⟨i, hi⟩) ∉
      maximalIdeal (R ⧸ span (x '' {j : Fin n | j.val < i})) ^ 2 := by
  set P := span (x '' {j : Fin n | j.val < i}) with hP
  let y : Fin (n - i) → R ⧸ P := fun k => Ideal.Quotient.mk P (x ⟨i + k, by omega⟩)
  have hy : maximalIdeal (R ⧸ P) = span (Set.range y) := by
    rw [maximalIdeal_quotient_eq_map, map_maximalIdeal_quotient_span_image_lt x hx i]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Set.mem_range, y]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j.val - i, by omega⟩, ?_⟩
      exact congrArg (fun k => Ideal.Quotient.mk P (x k))
        (Fin.ext (show i + (j.val - i) = j.val by omega))
    · rintro ⟨k, rfl⟩
      exact ⟨⟨i + k.val, by omega⟩, show i ≤ i + k.val by omega, rfl⟩
  have hn' : ((n - i : ℕ) : WithBot ℕ∞) = ringKrullDim (R ⧸ P) := by
    obtain ⟨m, hm⟩ := exists_ringKrullDim_eq_natCast (R ⧸ P)
    rw [hm] at hdim ⊢
    rw [← hn] at hdim
    have : m + i = n := by exact_mod_cast hdim
    congr 1
    omega
  have := notMem_sq_of_span_eq y hy hn' ⟨0, by omega⟩
  simpa [y] using this

/-- The induction: for `i ≤ n`, `R/Pᵢ` is regular local with `dim R/Pᵢ + i = dim R`
[Sta, Tag 00NQ]. -/
theorem isRegularLocalRing_quotient_span_image_lt_and_ringKrullDim
    (hx : maximalIdeal R = span (Set.range x)) (hn : (n : WithBot ℕ∞) = ringKrullDim R)
    {i : ℕ} (hi : i ≤ n) :
    IsRegularLocalRing (R ⧸ span (x '' {j : Fin n | j.val < i})) ∧
      ringKrullDim (R ⧸ span (x '' {j : Fin n | j.val < i})) + i = ringKrullDim R := by
  induction i with
  | zero =>
    rw [span_image_lt_zero]
    refine ⟨IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot R).symm, ?_⟩
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R), Nat.cast_zero, add_zero]
  | succ i ih =>
    have hi' : i < n := hi
    obtain ⟨hreg, hdim⟩ := ih hi'.le
    set P := span (x '' {j : Fin n | j.val < i}) with hP
    have hxi : Ideal.Quotient.mk P (x ⟨i, hi'⟩) ∈ maximalIdeal (R ⧸ P) := by
      rw [maximalIdeal_quotient_eq_map]
      exact Ideal.mem_map_of_mem _ (x_mem_maximalIdeal_of_span_eq x hx _)
    have hxi2 := mk_notMem_maximalIdeal_sq_of x hx hn hi' hdim
    obtain ⟨hQ, hQdim⟩ := IsRegularLocalRing.quotient_span_singleton hxi hxi2
    have hmap : span {Ideal.Quotient.mk P (x ⟨i, hi'⟩)} =
        (span {x ⟨i, hi'⟩}).map (Ideal.Quotient.mk P) := by
      rw [Ideal.map_span, Set.image_singleton]
    let e : ((R ⧸ P) ⧸ span {Ideal.Quotient.mk P (x ⟨i, hi'⟩)}) ≃+*
        R ⧸ span (x '' {j : Fin n | j.val < i + 1}) :=
      (Ideal.quotEquivOfEq hmap).trans
        ((DoubleQuot.quotQuotEquivQuotSup P (span {x ⟨i, hi'⟩})).trans
          (Ideal.quotEquivOfEq (span_image_lt_succ x hi').symm))
    refine ⟨IsRegularLocalRing.of_ringEquiv e, ?_⟩
    rw [← ringKrullDim_eq_of_ringEquiv e, Nat.cast_succ, add_comm (i : WithBot ℕ∞) 1,
      ← add_assoc, hQdim, hdim]

/-- `R/Pᵢ` is a regular local ring. -/
theorem isRegularLocalRing_quotient_span_image_lt (hx : maximalIdeal R = span (Set.range x))
    (hn : (n : WithBot ℕ∞) = ringKrullDim R) (i : ℕ) :
    IsRegularLocalRing (R ⧸ span (x '' {j : Fin n | j.val < i})) := by
  by_cases hi : i ≤ n
  · exact (isRegularLocalRing_quotient_span_image_lt_and_ringKrullDim x hx hn hi).1
  · rw [span_image_lt_of_le x hx (not_le.mp hi).le, ← span_image_lt_of_le x hx le_rfl]
    exact (isRegularLocalRing_quotient_span_image_lt_and_ringKrullDim x hx hn le_rfl).1

/-- `dim R/Pᵢ + i = dim R` for `i ≤ n`. -/
theorem ringKrullDim_quotient_span_image_lt (hx : maximalIdeal R = span (Set.range x))
    (hn : (n : WithBot ℕ∞) = ringKrullDim R) {i : ℕ} (hi : i ≤ n) :
    ringKrullDim (R ⧸ span (x '' {j : Fin n | j.val < i})) + i = ringKrullDim R :=
  (isRegularLocalRing_quotient_span_image_lt_and_ringKrullDim x hx hn hi).2


end Regular

section Existence


end Existence

end IsLocalRing

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u

open IsLocalRing Ideal

open IsLocalRing

variable {R : Type u} [CommRing R]

/-- In a Noetherian local domain, a proper ideal whose quotient has the full Krull dimension is
zero, since a nonzero element of the maximal ideal is a nonzerodivisor and drops the dimension by
one (the last step of [Sta, Tag 00NR], "`R/J → R/I` is an isomorphism"; also used for the
dimension theory of analytic germs, `Hironaka/AnalyticSpace/ConvDimension.lean`). -/
theorem Ideal.eq_bot_of_ringKrullDim_quotient_eq [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    {J : Ideal R} (hJ : J ≤ maximalIdeal R) (hdim : ringKrullDim (R ⧸ J) = ringKrullDim R) :
    J = ⊥ := by
  by_contra hne
  obtain ⟨z, hzJ, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hzm : z ∈ maximalIdeal R := hJ hzJ
  have h1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hz0) hzm
  have h2 : ringKrullDim (R ⧸ J) ≤ ringKrullDim (R ⧸ span {z}) :=
    ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective ((span_singleton_le_iff_mem J).mpr hzJ))
  rw [hdim, ← h1] at h2
  have : IsLocalRing (R ⧸ span {z}) :=
    isLocalRing_quotient_of_le_maximalIdeal ((span_singleton_le_iff_mem _).mpr hzm)
  obtain ⟨m, hm⟩ := exists_ringKrullDim_eq_natCast (R ⧸ span {z})
  rw [hm] at h2
  have : m + 1 ≤ m := by exact_mod_cast h2
  omega

/-- If `R` and `R/I` are regular local, then `I` is generated by an initial segment of a regular
system of parameters `x : Fin n → R` of `R` [Sta, Tag 00NR]; the argument is in the module
docstring. -/
theorem IsRegularLocalRing.exists_span_eq_maximalIdeal_and_eq_span_image_lt [IsRegularLocalRing R]
    (I : Ideal R) [IsRegularLocalRing (R ⧸ I)] :
    ∃ (n c : ℕ) (x : Fin n → R), c ≤ n ∧ (n : WithBot ℕ∞) = ringKrullDim R ∧
      maximalIdeal R = span (Set.range x) ∧ I = span (x '' {j | j.val < c}) := by
  classical
  have hIne : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  have hIle : I ≤ maximalIdeal R := le_maximalIdeal hIne
  -- a minimal generating system of `𝔪̄`, lifted to `𝔪`
  set d := (maximalIdeal (R ⧸ I)).spanFinrank with hd_def
  have hd : (d : WithBot ℕ∞) = ringKrullDim (R ⧸ I) := IsRegularLocalRing.spanFinrank_maximalIdeal
  obtain ⟨s, hs_card, hs_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (R ⧸ I)))
  have hmax : maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) :=
    maximalIdeal_quotient_eq_map I
  have hlift : ∀ a : s, ∃ y : R, y ∈ maximalIdeal R ∧ Ideal.Quotient.mk I y = a := fun a => by
    have ha : (a : R ⧸ I) ∈ maximalIdeal (R ⧸ I) := by
      rw [← hs_span]
      exact Submodule.subset_span (Finset.mem_coe.mpr a.2)
    rw [hmax] at ha
    exact (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ha
  choose y hy using hlift
  -- `𝔪 = (y_a) + I`
  have hmy : maximalIdeal R = span (Set.range y) ⊔ I := by
    apply le_antisymm
    · intro m hm
      have hrange : Set.range (Ideal.Quotient.mk I ∘ y) = (s : Set (R ⧸ I)) := by
        ext z
        simp only [Set.mem_range, Function.comp_apply, Finset.mem_coe]
        constructor
        · rintro ⟨a, rfl⟩
          rw [(hy a).2]
          exact a.2
        · intro hz
          exact ⟨⟨z, hz⟩, (hy ⟨z, hz⟩).2⟩
      have h1 : Ideal.Quotient.mk I m ∈ (span (Set.range y)).map (Ideal.Quotient.mk I) := by
        rw [Ideal.map_span, ← Set.range_comp, hrange]
        change Ideal.Quotient.mk I m ∈ Submodule.span (R ⧸ I) (s : Set (R ⧸ I))
        rw [hs_span, hmax]
        exact Ideal.mem_map_of_mem _ hm
      have h2 : m ∈ ((span (Set.range y)).map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) :=
        Ideal.mem_comap.mpr h1
      rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h2
    · exact sup_le (span_le.mpr (by rintro _ ⟨a, rfl⟩; exact (hy a).1)) hIle
  -- the classes of `I` in `𝔪/𝔪²`, and those of the `y_a`
  let tc : maximalIdeal R →ₗ[R] CotangentSpace R := (maximalIdeal R).toCotangent
  let y' : s → maximalIdeal R := fun a => ⟨y a, (hy a).1⟩
  let i' : I → maximalIdeal R := fun i => ⟨i, hIle i.2⟩
  set t : Set (CotangentSpace R) := Set.range fun i : I => tc (i' i) with ht
  set A := Submodule.span (ResidueField R) (Set.range fun a : s => tc (y' a)) with hA
  set B := Submodule.span (ResidueField R) t with hB
  -- Nakayama: the classes of the `y_a` and of `I` span `𝔪/𝔪²`
  have hsup : A ⊔ B = ⊤ := by
    have hspanI : span (Set.range fun i : I => (i : R)) = I :=
      le_antisymm (span_le.mpr (by rintro _ ⟨i, rfl⟩; exact i.2))
        fun x hx => subset_span ⟨⟨x, hx⟩, rfl⟩
    have hfam : maximalIdeal R = span (Set.range (Sum.elim y fun i : I => (i : R))) := by
      rw [Set.Sum.elim_range, span_union, hspanI]
      exact hmy
    have hmem : ∀ p, Sum.elim y (fun i : I => (i : R)) p ∈ maximalIdeal R := fun p => by
      rcases p with a | i
      exacts [(hy a).1, hIle i.2]
    have := (span_eq_maximalIdeal_iff_span_toCotangent_eq_top _ hmem).mp hfam
    rw [hA, hB, ← Submodule.span_union, ← this]
    congr 1
    ext v
    constructor
    · rintro (⟨a, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
    · rintro ⟨a | i, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  -- a maximal linearly independent subset `b` of the classes of `I`
  obtain ⟨b, hbt, hbspan, hbli⟩ := exists_linearIndependent (ResidueField R) t
  have hbfin : Finite b := hbli.set_finite_of_isNoetherian.to_subtype
  set c := Nat.card b with hc
  have hBcard : Module.finrank (ResidueField R) B = c := by
    have hspan' : Submodule.span (ResidueField R) (Set.range ((↑) : b → CotangentSpace R)) = B := by
      rw [Subtype.range_coe, hbspan]
    have := Module.finrank_eq_nat_card_basis (Module.Basis.span hbli)
    rwa [hspan'] at this
  -- counting: `dim 𝔪/𝔪² ≤ d + c`
  have hcount : Module.finrank (ResidueField R) (CotangentSpace R) ≤ d + c := by
    have h := Submodule.finrank_add_le_finrank_add_finrank A B
    rw [hsup, finrank_top] at h
    refine h.trans (add_le_add ?_ hBcard.le)
    exact (finrank_range_le_card _).trans (by rw [Fintype.card_coe, hs_card])
  -- a basis of `𝔪/𝔪²` extending `b`, reindexed by `Fin (c + e)` with `b` first
  set B0 := Module.Basis.sumExtend hbli with hB0
  have hfin := Module.Finite.finite_basis B0
  have hJfin : Finite (Module.Basis.sumExtendIndex hbli) :=
    Finite.of_injective (Sum.inr : Module.Basis.sumExtendIndex hbli → b ⊕ _) Sum.inr_injective
  set e := Nat.card (Module.Basis.sumExtendIndex hbli) with he
  have hn : Module.finrank (ResidueField R) (CotangentSpace R) = c + e := by
    rw [Module.finrank_eq_nat_card_basis B0, Nat.card_sum]
  have hed : e ≤ d := by omega
  let E : b ⊕ Module.Basis.sumExtendIndex hbli ≃ Fin (c + e) :=
    (Equiv.sumCongr (Finite.equivFin b) (Finite.equivFin _)).trans finSumFinEquiv
  have hb_inl : ∀ i : b, B0 (Sum.inl i) = (i : CotangentSpace R) := fun i => by
    rw [hB0]
    unfold Module.Basis.sumExtend
    rw [Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
    rfl
  -- lifts: elements of `I` for the `b`-part, elements of `𝔪` for the rest
  choose f hf using fun i : b => (show ∃ j : I, tc (i' j) = (i : CotangentSpace R) from hbt i.2)
  choose g hg using fun j : Module.Basis.sumExtendIndex hbli =>
    (maximalIdeal R).toCotangent_surjective (B0 (Sum.inr j))
  let lift0 : b ⊕ Module.Basis.sumExtendIndex hbli → maximalIdeal R :=
    Sum.elim (fun i => i' (f i)) g
  have hlift0 : ∀ p, tc (lift0 p) = B0 p := by
    rintro (i | j)
    · exact (hf i).trans (hb_inl i).symm
    · exact hg j
  let x : Fin (c + e) → R := fun k => (lift0 (E.symm k) : R)
  have hxm : ∀ k, x k ∈ maximalIdeal R := fun k => (lift0 (E.symm k)).2
  have hBx : ∀ k, (B0.reindex E) k = (maximalIdeal R).toCotangent ⟨x k, hxm k⟩ := fun k => by
    rw [Module.Basis.reindex_apply, ← hlift0]
  obtain ⟨hx, hcard⟩ :=
    (span_eq_maximalIdeal_and_card_eq_spanFinrank_iff x hxm).mpr ⟨B0.reindex E, hBx⟩
  have hnR : ((c + e : ℕ) : WithBot ℕ∞) = ringKrullDim R := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), ← hcard, Fintype.card_fin]
  -- the initial segment `J = (x_0, …, x_{c-1})` lies in `I`
  set J := span (x '' {j : Fin (c + e) | j.val < c}) with hJ
  have hJI : J ≤ I := by
    rw [hJ, span_le]
    rintro _ ⟨k, hk, rfl⟩
    have hk' : k.val < c := hk
    have hE : E.symm k = Sum.inl ((Finite.equivFin b).symm ⟨k.val, hk'⟩) := by
      have hk2 : k = Fin.castAdd e ⟨k.val, hk'⟩ := Fin.ext rfl
      conv_lhs => rw [hk2]
      change ((Equiv.sumCongr (Finite.equivFin b) (Finite.equivFin _)).trans finSumFinEquiv).symm
        (Fin.castAdd e ⟨k.val, hk'⟩) = _
      rw [Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_symm,
        Equiv.sumCongr_apply, Sum.map_inl]
    change (lift0 (E.symm k) : R) ∈ I
    rw [hE]
    exact (f _).2
  -- `R/J` is regular of dimension `e ≤ d`, and `R/J → R/I` is onto: `dim R/J = dim R/I`
  have hcle : c ≤ c + e := Nat.le_add_right c e
  have hregJ := isRegularLocalRing_quotient_span_image_lt x hx hnR c
  have hdimJ := ringKrullDim_quotient_span_image_lt x hx hnR hcle
  have hsurjJ : ringKrullDim (R ⧸ I) ≤ ringKrullDim (R ⧸ J) :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hJI)
  have hm : ((maximalIdeal (R ⧸ J)).spanFinrank : WithBot ℕ∞) = ringKrullDim (R ⧸ J) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  set m := (maximalIdeal (R ⧸ J)).spanFinrank with hm_def
  have hme : m + c = c + e := by
    have h := hdimJ
    rw [← hm, ← hnR] at h
    exact_mod_cast h
  have hdm : d ≤ m := by
    have h := hsurjJ
    rw [← hm, ← hd] at h
    exact_mod_cast h
  have hmd : ringKrullDim (R ⧸ I) = ringKrullDim (R ⧸ J) := by
    rw [← hm, ← hd]
    congr 1
    omega
  -- `I/J` is a proper ideal of the regular local domain `R/J` with a quotient of full dimension
  have hIJ : I.map (Ideal.Quotient.mk J) = ⊥ := by
    have hle : I.map (Ideal.Quotient.mk J) ≤ maximalIdeal (R ⧸ J) := by
      rw [maximalIdeal_quotient_eq_map J]
      exact Ideal.map_mono hIle
    refine Ideal.eq_bot_of_ringKrullDim_quotient_eq hle ?_
    rw [← hmd]
    exact ringKrullDim_eq_of_ringEquiv
      ((DoubleQuot.quotQuotEquivQuotSup J I).trans (Ideal.quotEquivOfEq (sup_eq_right.mpr hJI)))
  refine ⟨c + e, c, x, hcle, hnR, hx, ?_⟩
  rw [← hJ]
  exact le_antisymm (((Ideal.map_eq_bot_iff_le_ker _).mp hIJ).trans_eq Ideal.mk_ker) hJI

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u

open IsLocalRing KaehlerDifferential
open scoped TensorProduct

namespace Ideal

variable {R : Type u} [CommRing R]

/-- Transport of the cotangent module `I/I²` along an equality of ideals. -/
def cotangentEquivOfEq {I J : Ideal R} (h : I = J) : I.Cotangent ≃ₗ[R] J.Cotangent := by
  subst h; exact LinearEquiv.refl R _

@[simp]
theorem cotangentEquivOfEq_toCotangent {I J : Ideal R} (h : I = J) (x : I) :
    cotangentEquivOfEq h (I.toCotangent x) = J.toCotangent ⟨x, h ▸ x.2⟩ := by
  subst h; rfl

end Ideal

namespace IsLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- `IsLocalRing.ker_residue` stated for the structure map `R → κ` (the same map). -/
theorem ker_algebraMap_residueField :
    RingHom.ker (algebraMap R (ResidueField R)) = maximalIdeal R :=
  ker_residue

end IsLocalRing

namespace KaehlerDifferential

variable (k R : Type u) [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]

/-- If the residue field `κ` of the local `k`-algebra `R` is formally smooth over `k`, the
conormal map `d̄ : 𝔪/𝔪² → κ ⊗[R] Ω[R⁄k]` is injective ([Sta, Tag 00TU], proved through
[Sta, Tag 02HP] with the section supplied by formal smoothness). Formal smoothness lifts the
identity of `κ` along the square-zero surjection `R/𝔪² → κ` to a `k`-algebra section, and
Mathlib's `retractionKerCotangentToTensorEquivSection` converts the section into a retraction of
`d̄`. -/
theorem injective_kerCotangentToTensor_residueField_of_formallySmooth
    [Algebra.FormallySmooth k (ResidueField R)] :
    Function.Injective (kerCotangentToTensor k R (ResidueField R)) := by
  set φ : R →ₐ[k] ResidueField R := IsScalarTower.toAlgHom k R (ResidueField R) with hφ
  have hsurj : Function.Surjective φ := residue_surjective
  have hsq : RingHom.ker φ.kerSquareLift ^ 2 = ⊥ :=
    (congrArg (· ^ 2) (AlgHom.ker_kerSquareLift φ)).trans (Ideal.cotangentIdeal_square _)
  have hsurj' : Function.Surjective φ.kerSquareLift := fun x => by
    obtain ⟨y, rfl⟩ := hsurj x
    exact ⟨Ideal.Quotient.mk _ y, φ.kerSquareLift_mk y⟩
  set e := Ideal.quotientKerAlgEquivOfSurjective hsurj' with he
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective k (ResidueField R) _ hsq e.symm.toAlgHom
  have hsec : φ.kerSquareLift.comp g = AlgHom.id k (ResidueField R) := by
    ext x
    have h1 : Ideal.Quotient.mkₐ k (RingHom.ker φ.kerSquareLift) (g x) = e.symm x :=
      AlgHom.congr_fun hg x
    have h2 : e (Ideal.Quotient.mkₐ k (RingHom.ker φ.kerSquareLift) (g x)) =
        φ.kerSquareLift (g x) :=
      Ideal.quotientKerAlgEquivOfSurjective_mk hsurj' (g x)
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
    rw [← h2, h1, AlgEquiv.apply_symm_apply]
  obtain ⟨l, hl⟩ :=
    (retractionKerCotangentToTensorEquivSection (R := k) (P := R) (S := ResidueField R) hsurj).symm
      ⟨g, hsec⟩
  exact Function.LeftInverse.injective (g := l) fun x => LinearMap.congr_fun hl x


/-- The conormal map `d̄` as a `κ`-linear map on Mathlib's cotangent space `𝔪/𝔪²`: the domain of
`kerCotangentToTensor k R κ` is the cotangent module of `ker (R → κ) = 𝔪`. -/
noncomputable def cotangentSpaceToTensor :
    CotangentSpace R →ₗ[ResidueField R] ResidueField R ⊗[R] Ω[R⁄k] :=
  (kerCotangentToTensor k R (ResidueField R) ∘ₗ
    (Ideal.cotangentEquivOfEq
      (ker_algebraMap_residueField R).symm).toLinearMap).extendScalarsOfSurjective
      residue_surjective

theorem cotangentSpaceToTensor_apply (x : CotangentSpace R) :
    cotangentSpaceToTensor k R x =
      kerCotangentToTensor k R (ResidueField R)
        (Ideal.cotangentEquivOfEq (ker_algebraMap_residueField R).symm x) :=
  rfl

@[simp]
theorem cotangentSpaceToTensor_toCotangent (x : maximalIdeal R) :
    cotangentSpaceToTensor k R ((maximalIdeal R).toCotangent x) = 1 ⊗ₜ D k R x := by
  rw [cotangentSpaceToTensor_apply, Ideal.cotangentEquivOfEq_toCotangent,
    kerCotangentToTensor_toCotangent]

theorem injective_cotangentSpaceToTensor [Algebra.FormallySmooth k (ResidueField R)] :
    Function.Injective (cotangentSpaceToTensor k R) :=
  (injective_kerCotangentToTensor_residueField_of_formallySmooth k R).comp
    (LinearEquiv.injective _)


end KaehlerDifferential

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u v

open IsLocalRing KaehlerDifferential MvPolynomial
open scoped TensorProduct

namespace KaehlerDifferential

/-- The `i`-th coordinate of `d x` in the basis `d x_j` of `Ω[R[x_j] ⁄ R]` is `∂x/∂x_i`
([Sta, Tag 00RX], "`d f = ∑ (∂f/∂x_i) d x_i`"). -/
theorem mvPolynomialBasis_repr_D_apply {R : Type u} [CommRing R] {σ : Type v}
    (x : MvPolynomial σ R) (i : σ) :
    (mvPolynomialBasis R σ).repr (D R (MvPolynomial σ R) x) i = pderiv i x := by
  classical
  rw [mvPolynomialBasis_repr_D]
  have h : (Finsupp.lapply i : (σ →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R]
      MvPolynomial σ R).compDer
        (mkDerivation R fun j => Finsupp.single j (1 : MvPolynomial σ R)) = pderiv i := by
    refine derivation_ext fun j => ?_
    change (Finsupp.lapply i : (σ →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] MvPolynomial σ R)
        (mkDerivation R (fun j => Finsupp.single j (1 : MvPolynomial σ R)) (X j)) =
      pderiv i (X j)
    rw [mkDerivation_X, Finsupp.lapply_apply, pderiv_X, Finsupp.single_apply, Pi.single_apply]
  exact Derivation.congr_fun h x

variable {k : Type u} [CommRing k] {ι : Type v} (Q : Ideal (MvPolynomial ι k)) [Q.IsPrime]

/-- The basis `d x_i` of `Ω[k[x_i]_Q ⁄ k]`, the localization of the basis `d x_i` of
`Ω[k[x_i] ⁄ k]` [Sta, Tags 00RX, 00RT]. -/
noncomputable def mvPolynomialLocalizationBasis :
    Module.Basis ι (Localization.AtPrime Q) Ω[Localization.AtPrime Q⁄k] :=
  (mvPolynomialBasis k ι).ofIsLocalizedModule (Localization.AtPrime Q) Q.primeCompl
    (map k k (MvPolynomial ι k) (Localization.AtPrime Q))


/-- The coordinates of `d f` in the basis `d x_i` of `Ω[k[x]_Q ⁄ k]` are the partial derivatives
`∂f/∂x_i` [Sta, Tag 00RX]. -/
theorem mvPolynomialLocalizationBasis_repr_D (x : MvPolynomial ι k) (i : ι) :
    (mvPolynomialLocalizationBasis Q).repr
        (D k (Localization.AtPrime Q)
          (algebraMap (MvPolynomial ι k) (Localization.AtPrime Q) x)) i =
      algebraMap (MvPolynomial ι k) (Localization.AtPrime Q) (pderiv i x) := by
  rw [← map_D k k, mvPolynomialLocalizationBasis, Module.Basis.ofIsLocalizedModule_repr_apply,
    mvPolynomialBasis_repr_D_apply]

/-- The basis `1 ⊗ d x_i` of `κ(Q) ⊗[P] Ω[P⁄k]`, `P = k[x_i]_Q` (base change of a basis). -/
noncomputable def residueFieldTensorMvPolynomialLocalizationBasis :
    Module.Basis ι Q.ResidueField
      (Q.ResidueField ⊗[Localization.AtPrime Q] Ω[Localization.AtPrime Q⁄k]) :=
  (mvPolynomialLocalizationBasis Q).baseChange Q.ResidueField


/-- The coordinates of `1 ⊗ d f` in the basis `1 ⊗ d x_i` of `κ(Q) ⊗[P] Ω[P⁄k]` are the residues
`∂f/∂x_i mod Q`; this is how the Jacobian minor enters the proof that smooth implies regular. -/
theorem residueFieldTensorMvPolynomialLocalizationBasis_repr_tmul_D (x : MvPolynomial ι k)
    (i : ι) :
    (residueFieldTensorMvPolynomialLocalizationBasis Q).repr
        (1 ⊗ₜ D k (Localization.AtPrime Q)
          (algebraMap (MvPolynomial ι k) (Localization.AtPrime Q) x)) i =
      algebraMap (MvPolynomial ι k) Q.ResidueField (pderiv i x) := by
  rw [residueFieldTensorMvPolynomialLocalizationBasis, Module.Basis.baseChange_repr_tmul,
    mvPolynomialLocalizationBasis_repr_D, Algebra.smul_def, mul_one,
    ← IsScalarTower.algebraMap_apply]

end KaehlerDifferential

/-- For a field `k` and a prime `Q` of `k[x_1, …, x_N]`, the localization `k[x]_Q` is a regular
local ring (the regularity of the ambient ring in the proof of [Sta, Tag 00TS]). -/
theorem MvPolynomial.isRegularLocalRing_localization_atPrime {k : Type u} [Field k] {ι : Type v}
    [Finite ι] (Q : Ideal (MvPolynomial ι k)) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q) :=
  IsRegularRing.isRegularLocalRing_localization Q

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u v

open IsLocalRing

namespace Localization

variable {A S : Type*} [CommRing A] [CommRing S] (φ : A →+* S) (𝔮 : Ideal S) [𝔮.IsPrime]

/-- The localization at `Q = φ⁻¹(𝔮)` of a surjection `φ : A → S` is a surjection `A_Q → S_𝔮` (as in
the proof of [Sta, Tag 00TS]). -/
theorem localRingHom_surjective_of_surjective (hφ : Function.Surjective φ) :
    Function.Surjective (localRingHom (𝔮.comap φ) 𝔮 φ rfl) := by
  intro z
  obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl z
  dsimp only
  obtain ⟨y', rfl⟩ := hφ y
  obtain ⟨s', hs'⟩ := hφ (s : S)
  have hs'Q : s' ∈ (𝔮.comap φ).primeCompl := by
    change s' ∉ 𝔮.comap φ
    rw [Ideal.mem_comap, hs']
    exact s.2
  refine ⟨IsLocalization.mk' (Localization.AtPrime (𝔮.comap φ)) y' ⟨s', hs'Q⟩, ?_⟩
  rw [localRingHom_mk']
  congr 1
  exact Subtype.ext hs'


/-- The localized surjection `A_Q → S_𝔮` induces an isomorphism of residue fields. -/
theorem bijective_residueField_map_localRingHom_of_surjective (hφ : Function.Surjective φ) :
    letI := isLocalHom_localRingHom (I := 𝔮.comap φ) 𝔮 φ rfl
    Function.Bijective (ResidueField.map (localRingHom (𝔮.comap φ) 𝔮 φ rfl)) := by
  have := isLocalHom_localRingHom (I := 𝔮.comap φ) 𝔮 φ rfl
  refine ⟨(ResidueField.map _).injective, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := residue_surjective z
  obtain ⟨v, rfl⟩ := localRingHom_surjective_of_surjective φ 𝔮 hφ w
  exact ⟨residue _ v, ResidueField.map_residue _ v⟩

end Localization

namespace MvPolynomial

variable {k : Type u} [Field k] {ι : Type v} [Finite ι] (Q : Ideal (MvPolynomial ι k)) [Q.IsPrime]

omit [Finite ι] in
/-- `k[x]_Q` is formally smooth over `k` (a polynomial ring, then a localization). -/
theorem formallySmooth_localization_atPrime : Algebra.FormallySmooth k (Localization.AtPrime Q) :=
  have : Algebra.FormallySmooth (MvPolynomial ι k) (Localization.AtPrime Q) :=
    Algebra.FormallySmooth.of_isLocalization (Rₘ := Localization.AtPrime Q) Q.primeCompl
  Algebra.FormallySmooth.comp k (MvPolynomial ι k) (Localization.AtPrime Q)

omit [Finite ι] in
/-- `Ω[k[x]_Q ⁄ k]` is free, on the `d x_i` [Sta, Tags 00RX, 00RT]. -/
theorem free_kaehlerDifferential_localization_atPrime :
    Module.Free (Localization.AtPrime Q) Ω[Localization.AtPrime Q⁄k] :=
  Module.Free.of_basis (KaehlerDifferential.mvPolynomialLocalizationBasis Q)

/-- `Ω[k[x]_Q ⁄ k]` is a finite module (finitely many variables). -/
theorem finite_kaehlerDifferential_localization_atPrime :
    Module.Finite (Localization.AtPrime Q) Ω[Localization.AtPrime Q⁄k] :=
  Module.Finite.of_basis (KaehlerDifferential.mvPolynomialLocalizationBasis Q)

/-- Every ideal of `k[x]_Q` is finitely generated (`k[x]_Q` is Noetherian). -/
theorem fg_of_localization_atPrime (I : Ideal (Localization.AtPrime Q)) : I.FG :=
  have : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl (Localization.AtPrime Q) inferInstance
  IsNoetherian.noetherian I

end MvPolynomial

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u v

open IsLocalRing KaehlerDifferential
open scoped TensorProduct

namespace Algebra

section Transport

variable {k : Type*} [CommRing k] {P L : Type*} [CommRing P] [CommRing L] [IsLocalRing P]
  [IsLocalRing L] [Algebra k P] [Algebra k L] [Algebra P L] [IsScalarTower k P L]
  [IsLocalHom (algebraMap P L)]

/-- A local `k`-algebra map `P → L` inducing a bijection of residue fields gives a `k`-algebra
isomorphism `κ(P) ≃ κ(L)`. -/
noncomputable def residueFieldAlgEquivOfBijective
    (hbij : Function.Bijective (ResidueField.map (algebraMap P L))) :
    ResidueField P ≃ₐ[k] ResidueField L :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (ResidueField.map (algebraMap P L)) hbij)
    fun c => by
      change ResidueField.map (algebraMap P L) (algebraMap k (ResidueField P) c) =
        algebraMap k (ResidueField L) c
      rw [IsScalarTower.algebraMap_apply k P (ResidueField P), ResidueField.algebraMap_eq,
        ResidueField.map_residue, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply k L (ResidueField L), ResidueField.algebraMap_eq]

/-- Formal smoothness of `κ(L)` over `k` transports to `κ(P)` along the residue field bijection. -/
theorem FormallySmooth.residueField_of_bijective
    (hbij : Function.Bijective (ResidueField.map (algebraMap P L)))
    [Algebra.FormallySmooth k (ResidueField L)] : Algebra.FormallySmooth k (ResidueField P) :=
  Algebra.FormallySmooth.of_equiv (residueFieldAlgEquivOfBijective hbij).symm

omit [Algebra k L] [IsScalarTower k P L] in
/-- A family `1 ⊗ v_i` linearly independent over `κ(P)` in `κ(P) ⊗[P] Ω[P⁄k]` is linearly
independent over `κ(L)` in `κ(L) ⊗[P] Ω[P⁄k]` when `P → L` induces a bijection of residue fields:
the two tensor products are identified along the residue field isomorphism, semilinearly. -/
theorem linearIndependent_tmul_of_bijective_residueField_map
    (hbij : Function.Bijective (ResidueField.map (algebraMap P L))) {ι : Type*} (v : ι → Ω[P⁄k])
    (hv : LinearIndependent (ResidueField P) fun i => (1 : ResidueField P) ⊗ₜ[P] v i) :
    LinearIndependent (ResidueField L) fun i => (1 : ResidueField L) ⊗ₜ[P] v i := by
  set e := RingEquiv.ofBijective (ResidueField.map (algebraMap P L)) hbij with he
  have hemap : ∀ p : P, e (algebraMap P (ResidueField P) p) = algebraMap P (ResidueField L) p :=
    fun p => by
      change ResidueField.map (algebraMap P L) (algebraMap P (ResidueField P) p) =
        algebraMap P (ResidueField L) p
      rw [ResidueField.algebraMap_eq, ResidueField.map_residue,
        IsScalarTower.algebraMap_apply P L (ResidueField L), ResidueField.algebraMap_eq]
  let eₗ : ResidueField P →ₗ[P] ResidueField L :=
    { toFun := e
      map_add' := map_add e
      map_smul' := fun p a => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hemap] }
  let E : ResidueField P ≃ₗ[P] ResidueField L := LinearEquiv.ofBijective eₗ hbij
  let Φ : ResidueField P ⊗[P] Ω[P⁄k] ≃ₗ[P] ResidueField L ⊗[P] Ω[P⁄k] := E.rTensor Ω[P⁄k]
  have hΦ : ∀ (r : ResidueField L) (m : ResidueField P ⊗[P] Ω[P⁄k]),
      Φ (e.symm r • m) = r • Φ m := by
    intro r m
    induction m using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul a w =>
      rw [TensorProduct.smul_tmul']
      change E (e.symm r • a) ⊗ₜ[P] w = r • (E a ⊗ₜ[P] w)
      rw [TensorProduct.smul_tmul']
      congr 1
      change e (e.symm r * a) = r * e a
      rw [map_mul, RingEquiv.apply_symm_apply]
    | add m₁ m₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
  have this : LinearIndependent (ResidueField L)
      (Φ.toLinearMap.toAddMonoidHom ∘ fun i => (1 : ResidueField P) ⊗ₜ[P] v i) :=
    hv.map_of_injective_injective (fun r => e.symm r) Φ.toLinearMap.toAddMonoidHom
      (fun r hr => e.symm.injective (hr.trans (map_zero _).symm))
      (fun m hm => Φ.injective (hm.trans (map_zero _).symm)) hΦ
  have hfun : (Φ.toLinearMap.toAddMonoidHom ∘ fun i => (1 : ResidueField P) ⊗ₜ[P] v i) =
      fun i => (1 : ResidueField L) ⊗ₜ[P] v i := by
    funext i
    change E 1 ⊗ₜ[P] v i = (1 : ResidueField L) ⊗ₜ[P] v i
    congr 1
    exact map_one e
  rwa [hfun] at this

end Transport

section Kernel

variable {k : Type u} [Field k] {S : Type u} [CommRing S] [Algebra k S]

/-- If `S_𝔮` is a regular local ring and its residue field is formally smooth over `k`, then the
finite type `k`-algebra `S` is smooth at `𝔮`: the implication (2) ⇒ (1) of [Sta, Tag 00TV],
proved through Mathlib's Jacobian criterion, [Sta, Tag 00NR] and [Sta, Tag 00TU] as in the
module docstring. -/
theorem IsSmoothAt.of_isRegularLocalRing [Algebra.FiniteType k S] (𝔮 : Ideal S) [𝔮.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime 𝔮)] [Algebra.FormallySmooth k 𝔮.ResidueField] :
    Algebra.IsSmoothAt k 𝔮 := by
  classical
  obtain ⟨N, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType k S›
  set Q : Ideal (MvPolynomial (Fin N) k) := 𝔮.comap φ.toRingHom with hQ
  set P := Localization.AtPrime Q with hP
  set L := Localization.AtPrime 𝔮 with hL
  set g : P →+* L := Localization.localRingHom Q 𝔮 φ.toRingHom rfl with hg
  let _ : Algebra P L := g.toAlgebra
  have hgalg : algebraMap P L = g := RingHom.algebraMap_toAlgebra g
  have hcomm : ∀ c : k, g (algebraMap k P c) = algebraMap k L c := fun c => by
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin N) k) P, hg,
      Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply k S L]
    congr 1
    exact φ.commutes c
  have : IsScalarTower k P L := IsScalarTower.of_algebraMap_eq fun c => by rw [hgalg, hcomm]
  have hloc : IsLocalHom (algebraMap P L) := by
    rw [hgalg]
    exact Localization.isLocalHom_localRingHom (I := Q) 𝔮 φ.toRingHom rfl
  have hsurj : Function.Surjective (algebraMap P L) := by
    rw [hgalg]
    exact Localization.localRingHom_surjective_of_surjective φ.toRingHom 𝔮 hφ
  have hbij : Function.Bijective (ResidueField.map (algebraMap P L)) :=
    Localization.bijective_residueField_map_localRingHom_of_surjective φ.toRingHom 𝔮 hφ
  have hker : (RingHom.ker (algebraMap P L)).FG := MvPolynomial.fg_of_localization_atPrime Q _
  have : Algebra.FormallySmooth k P := MvPolynomial.formallySmooth_localization_atPrime Q
  have : Module.Free P Ω[P⁄k] := MvPolynomial.free_kaehlerDifferential_localization_atPrime Q
  have : Module.Finite P Ω[P⁄k] := MvPolynomial.finite_kaehlerDifferential_localization_atPrime Q
  change Algebra.FormallySmooth k L
  rw [Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField P hsurj hker]
  -- the kernel `K` of `P → L` is generated by an initial segment of a regular system of parameters
  set K := RingHom.ker (algebraMap P L) with hKdef
  have : IsRegularLocalRing P := MvPolynomial.isRegularLocalRing_localization_atPrime Q
  have : IsRegularLocalRing (P ⧸ K) :=
    IsRegularLocalRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj).symm
  obtain ⟨n, c, x, hcn, hnP, hx, hK⟩ :=
    IsRegularLocalRing.exists_span_eq_maximalIdeal_and_eq_span_image_lt K
  have hxK : ∀ j : Fin c, x (Fin.castLE hcn j) ∈ K := fun j => by
    rw [hK]
    exact Ideal.subset_span ⟨Fin.castLE hcn j, j.isLt, rfl⟩
  let v : Fin c → K := fun j => ⟨x (Fin.castLE hcn j), hxK j⟩
  have hrange :
      Set.range (fun j : Fin c => x (Fin.castLE hcn j)) = x '' {j : Fin n | j.val < c} := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.castLE hcn j, j.isLt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.val, hj⟩, congrArg x (Fin.ext rfl)⟩
  -- the `v_j` generate `K`, so the `1 ⊗ v_j` span `κ ⊗[P] K`
  have hvspan : Submodule.span P (Set.range v) = ⊤ := by
    apply Submodule.map_injective_of_injective K.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    have hcomp : Set.range (K.subtype ∘ v) = Set.range fun j : Fin c => x (Fin.castLE hcn j) := rfl
    rw [hcomp, hrange]
    exact hK.symm
  have hTspan : Submodule.span (ResidueField L)
      (Set.range fun j => (1 : ResidueField L) ⊗ₜ[P] v j) = ⊤ := by
    have := congrArg (Submodule.baseChange (ResidueField L)) hvspan
    rw [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp] at this
    exact this
  -- the criterion's map sends `1 ⊗ v_j` to `1 ⊗ d x_j`
  set F := cotangentComplexBaseChange k L P (ResidueField L) with hF
  have hFv : ∀ j, F ((1 : ResidueField L) ⊗ₜ[P] v j) =
      (1 : ResidueField L) ⊗ₜ[P] D k P (x (Fin.castLE hcn j)) := fun j => by
    rw [hF, cotangentComplexBaseChange_tmul, one_smul, kerToTensor_apply]
  -- the classes of the `x_j`, `j < c`, are independent in `𝔪_P/𝔪_P²`, hence the `1 ⊗ d x_j` are
  obtain ⟨b, hb⟩ := exists_basis_cotangentSpace_of_span_eq x hx hnP
  have hliP : LinearIndependent (ResidueField P) fun j : Fin c =>
      (maximalIdeal P).toCotangent
        ⟨x (Fin.castLE hcn j), x_mem_maximalIdeal_of_span_eq x hx _⟩ := by
    have := b.linearIndependent.comp (Fin.castLE hcn) (Fin.castLE_injective hcn)
    convert this using 1
    funext j
    rw [Function.comp_apply, hb]
  have : Algebra.FormallySmooth k (ResidueField P) := FormallySmooth.residueField_of_bijective hbij
  have hliP' : LinearIndependent (ResidueField P) fun j : Fin c =>
      (1 : ResidueField P) ⊗ₜ[P] D k P (x (Fin.castLE hcn j)) := by
    have this : LinearIndependent (ResidueField P) (cotangentSpaceToTensor k P ∘ fun j : Fin c =>
        (maximalIdeal P).toCotangent
          ⟨x (Fin.castLE hcn j), x_mem_maximalIdeal_of_span_eq x hx _⟩) :=
      hliP.map' (cotangentSpaceToTensor k P)
        (LinearMap.ker_eq_bot.mpr (injective_cotangentSpaceToTensor k P))
    have hfun : (cotangentSpaceToTensor k P ∘ fun j : Fin c =>
        (maximalIdeal P).toCotangent
          ⟨x (Fin.castLE hcn j), x_mem_maximalIdeal_of_span_eq x hx _⟩) =
        fun j : Fin c => (1 : ResidueField P) ⊗ₜ[P] D k P (x (Fin.castLE hcn j)) := by
      funext j
      rw [Function.comp_apply, cotangentSpaceToTensor_toCotangent]
    rwa [hfun] at this
  have hliL := linearIndependent_tmul_of_bijective_residueField_map hbij _ hliP'
  -- a linear map sending a spanning family to an independent family is injective
  refine (injective_iff_map_eq_zero F).mpr fun w hw => ?_
  have hwT : w ∈ Submodule.span (ResidueField L)
      (Set.range fun j => (1 : ResidueField L) ⊗ₜ[P] v j) := by
    rw [hTspan]
    exact Submodule.mem_top
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ResidueField L)).mp hwT
  have h0 : ∑ j, a j • ((1 : ResidueField L) ⊗ₜ[P] D k P (x (Fin.castLE hcn j))) = 0 := by
    rw [← hw, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hFv]
  have ha : ∀ j, a j = 0 := Fintype.linearIndependent_iff.mp hliL a h0
  exact Finset.sum_eq_zero fun j _ => by rw [ha j, zero_smul]

/-- For `k` perfect, `S_𝔮` regular implies `S` smooth at `𝔮` over `k` ([Sta, Tag 00TV], (2) ⇒ (1)):
the residue field of `S_𝔮` is essentially of finite type over `k`, hence formally smooth over
the perfect field `k`. -/
theorem IsSmoothAt.of_isRegularLocalRing_of_perfectField [PerfectField k] [Algebra.FiniteType k S]
    (𝔮 : Ideal S) [𝔮.IsPrime] [IsRegularLocalRing (Localization.AtPrime 𝔮)] :
    Algebra.IsSmoothAt k 𝔮 :=
  have : Algebra.EssFiniteType k 𝔮.ResidueField := Algebra.EssFiniteType.comp k S _
  IsSmoothAt.of_isRegularLocalRing 𝔮

end Kernel

end Algebra

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u

namespace AlgebraicGeometry

open CategoryTheory

variable {X Y : Scheme.{u}}


/-- Formal smoothness of a ring map is unchanged by precomposition with a ring isomorphism (the
second half of `RingHom.FormallySmooth.respectsIso`, as an equivalence). -/
theorem _root_.RingHom.FormallySmooth.comp_ringEquiv_iff {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] (g : S →+* T) (e : R ≃+* S) :
    (g.comp e.toRingHom).FormallySmooth ↔ g.FormallySmooth := by
  refine ⟨fun H => ?_, fun H => RingHom.FormallySmooth.respectsIso.2 _ e H⟩
  have := RingHom.FormallySmooth.respectsIso.2 _ e.symm H
  rwa [RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.comp_id] at this

section sectionsAlgebra

variable {k : Type u} [CommRing k]

/-- For `f : X ⟶ Spec k`, the `k`-algebra structure on the sections of `X` over an open `U`, by
`k ≅ Γ(Spec k, ⊤) → Γ(X, U)` (`Scheme.ΓSpecIso` followed by `f.appLE ⊤ U`): the ring `S` of an
affine open `U = Spec S` becomes a `k`-algebra. Not an instance: the structure depends on `f`. -/
noncomputable abbrev Scheme.Hom.sectionsAlgebra (f : X ⟶ Spec (.of k)) (U : X.Opens) :
    Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra


/-- For `f : X ⟶ Spec k` locally of finite type and `U` an affine open, `Γ(X, U)` is a
`k`-algebra of finite type (for the structure `Scheme.Hom.sectionsAlgebra`). -/
theorem Scheme.Hom.finiteType_sectionsAlgebra (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := f.sectionsAlgebra U
    Algebra.FiniteType k Γ(X, U) := by
  let := f.sectionsAlgebra U
  exact (f.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
    (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of k)).inv.hom
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)

/-- The affine-local form of smoothness at a point ([Sta, Tag 00TB]; "the question is local" in
the proof of [Sta, Tag 038X]): for `f : X ⟶ Spec k` locally of finite presentation and an affine
open `U ∋ x` with `𝔮 = hU.primeIdealOf ⟨x, hx⟩` the prime of `x`, the point `x` lies in the smooth
locus of `f` iff `Γ(X, U)` is smooth at `𝔮` over `k`: `Algebra.IsSmoothAt k 𝔮`, i.e. `Γ(X, U)_𝔮`
is formally smooth over `k`. Mathlib's `formallySmooth_stalkMap_iff` for the affine open `⊤` of
`Spec k`, then the base ring `Γ(Spec k, ⊤)` is replaced by `k` along `Scheme.ΓSpecIso`. -/
theorem Scheme.Hom.mem_smoothLocus_iff_isSmoothAt (f : X ⟶ Spec (.of k))
    [LocallyOfFinitePresentation f] {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    letI := f.sectionsAlgebra U
    x ∈ f.smoothLocus ↔ Algebra.IsSmoothAt k (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let := f.sectionsAlgebra U
  let := (f.appLE ⊤ U le_top).hom.toAlgebra
  rw [Scheme.Hom.mem_smoothLocus, formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top _) U hU le_top hx]
  change Algebra.FormallySmooth Γ(Spec (.of k), ⊤) (Localization.AtPrime _) ↔
    Algebra.FormallySmooth k (Localization.AtPrime _)
  rw [← RingHom.formallySmooth_algebraMap, ← RingHom.formallySmooth_algebraMap,
    IsScalarTower.algebraMap_eq k Γ(X, U) (Localization.AtPrime _),
    IsScalarTower.algebraMap_eq Γ(Spec (.of k), ⊤) Γ(X, U) (Localization.AtPrime _)]
  exact (RingHom.FormallySmooth.comp_ringEquiv_iff _
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv).symm

end sectionsAlgebra


end AlgebraicGeometry

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u

namespace AlgebraicGeometry

open CategoryTheory

variable {X : Scheme.{u}} {k : Type u} [CommRing k]


end AlgebraicGeometry

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u

open IsLocalRing

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

/-- The dimension part of [Sta, Tag 00NQ]: if `f : ι → R` takes values in `𝔪` with linearly
independent classes in `𝔪/𝔪²`, then `R ⧸ (f i)` is a regular local ring and
`dim R ⧸ (f i) + |ι| = dim R`. -/
theorem quotient_span_range_of_linearIndependent {ι : Type*} [Fintype ι] (f : ι → R)
    (hf : ∀ i, f i ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) fun i => (maximalIdeal R).toCotangent ⟨f i, hf i⟩) :
    IsRegularLocalRing (R ⧸ Ideal.span (Set.range f)) ∧
      ringKrullDim (R ⧸ Ideal.span (Set.range f)) + Fintype.card ι = ringKrullDim R := by
  classical
  set I := Ideal.span (Set.range f) with hI
  have hIle : I ≤ maximalIdeal R := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hf i)
  have hIne : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hIle
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIne
  have : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  -- the maximal ideal of the quotient is the image of `𝔪`
  have hmax : maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) := by
    refine (IsLocalRing.eq_maximalIdeal ?_).symm
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      (maximalIdeal.isMaximal R)).resolve_left fun h => ?_
    have := Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      (maximalIdeal R)
    rw [h, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIle] at this
    exact (maximalIdeal.isMaximal R).ne_top this.symm
  -- a basis of `𝔪/𝔪²` extending the classes of the `f i`, and lifts of the new vectors to `𝔪`
  set b := Module.Basis.sumExtend hli with hb
  have hfin := Module.Finite.finite_basis b
  have : Finite (Module.Basis.sumExtendIndex hli) :=
    Finite.of_injective (Sum.inr : Module.Basis.sumExtendIndex hli → ι ⊕ _) Sum.inr_injective
  have hb_inl : ∀ i, b (Sum.inl i) = (maximalIdeal R).toCotangent ⟨f i, hf i⟩ := fun i => by
    rw [hb]
    unfold Module.Basis.sumExtend
    rw [Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
    rfl
  choose y hy using fun j : Module.Basis.sumExtendIndex hli =>
    (maximalIdeal R).toCotangent_surjective (b (Sum.inr j))
  let g : ι ⊕ Module.Basis.sumExtendIndex hli → maximalIdeal R := Sum.elim (fun i => ⟨f i, hf i⟩) y
  have hg : ((maximalIdeal R).toCotangent ∘ g) = b := by
    funext s
    rcases s with i | j
    · exact (hb_inl i).symm
    · exact hy j
  -- Nakayama: the family `g` generates `𝔪`
  have hspan : Submodule.span R (Set.range g) = ⊤ := by
    rw [← CotangentSpace.span_image_eq_top_iff, ← Set.range_comp, hg]
    exact b.span_eq
  have hm : maximalIdeal R = Ideal.span (Set.range fun s => ((g s : maximalIdeal R) : R)) := by
    have := congrArg (Submodule.map (maximalIdeal R).subtype) hspan
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
    exact this.symm
  -- in the quotient the `f i` vanish: the maximal ideal is generated by the images of the `y j`
  have hmbar : maximalIdeal (R ⧸ I) =
      Ideal.span (Set.range fun j => Ideal.Quotient.mk I (y j : R)) := by
    have hm' := congrArg (Ideal.map (Ideal.Quotient.mk I)) hm
    rw [hmax, hm', Ideal.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      rcases s with i | j
      · have hfi : f i ∈ I := Ideal.subset_span (Set.mem_range_self i)
        change Ideal.Quotient.mk I (f i) ∈ _
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hfi]
        exact zero_mem _
      · change Ideal.Quotient.mk I (y j : R) ∈ _
        exact Ideal.subset_span (Set.mem_range_self j)
    · refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨Sum.inr j, rfl⟩
  -- generators: the span rank of the quotient's maximal ideal is at most `|J|`
  have h1 : (maximalIdeal (R ⧸ I)).spanFinrank ≤ Nat.card (Module.Basis.sumExtendIndex hli) := by
    rw [hmbar]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ])
  -- `dim R = |ι| + |J|`
  have hdimR : ringKrullDim R =
      ((Fintype.card ι + Nat.card (Module.Basis.sumExtendIndex hli) : ℕ) : WithBot ℕ∞) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal,
      spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, Module.finrank_eq_nat_card_basis b,
      Nat.card_sum, Nat.card_eq_fintype_card]
  -- Krull: `dim R ≤ dim R/I + |ι|`
  have h2 : ringKrullDim R ≤ ringKrullDim (R ⧸ I) + Fintype.card ι := by
    have hs : ((Finset.univ.image f : Finset R) : Set R) ⊆ Ring.jacobson R := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Ideal.jacobson_bot,
        IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      rintro _ ⟨i, rfl⟩
      exact hf i
    have := ringKrullDim_le_ringKrullDim_quotient_add_card (Finset.univ.image f) hs
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← hI] at this
    refine this.trans ?_
    gcongr
    exact_mod_cast Finset.card_image_le.trans Finset.card_univ.le
  -- the dimension of the quotient is a natural number
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (R ⧸ I) = d := by
    have hne_top : ringKrullDim (R ⧸ I) ≠ ⊤ := ringKrullDim_ne_top
    have hne_bot : ringKrullDim (R ⧸ I) ≠ ⊥ :=
      ((WithBot.bot_lt_coe (0 : ℕ∞)).trans_le ringKrullDim_nonneg_of_nontrivial).ne'
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hne_bot
    have he_top : e ≠ ⊤ := fun h => hne_top (by rw [← he, h]; rfl)
    obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp he_top
    exact ⟨d, by rw [← he]; rfl⟩
  have hcardJ : Nat.card (Module.Basis.sumExtendIndex hli) ≤ d := by
    have := h2
    rw [hdimR, hd] at this
    have : Fintype.card ι + Nat.card (Module.Basis.sumExtendIndex hli) ≤ d + Fintype.card ι := by
      exact_mod_cast this
    omega
  have hreg : IsRegularLocalRing (R ⧸ I) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R ⧸ I)
      (by rw [hd]; exact_mod_cast h1.trans hcardJ)
  refine ⟨hreg, ?_⟩
  have hsp : ((maximalIdeal (R ⧸ I)).spanFinrank : WithBot ℕ∞) = d := by
    rw [hreg.spanFinrank_maximalIdeal, hd]
  have hsp' : (maximalIdeal (R ⧸ I)).spanFinrank = d := by exact_mod_cast hsp
  have hdJ : d = Nat.card (Module.Basis.sumExtendIndex hli) := le_antisymm (hsp' ▸ h1) hcardJ
  rw [hd, hdimR, hdJ]
  norm_cast
  omega

end IsRegularLocalRing

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u

open IsLocalRing KaehlerDifferential
open scoped TensorProduct

namespace Algebra

variable {k : Type u} [Field k] {S : Type u} [CommRing S] [Algebra k S]

/-- If the finite type `k`-algebra `S` is smooth at `𝔮` over `k`, there is `g ∉ 𝔮` with `S_g`
standard smooth over `k` (the first sentence of the proof of (1) ⇒ (3) in [Sta, Tag 00TT];
[Sta, Tag 00TA]). Mathlib's statement for finitely presented algebras, with finite type over a
field giving finite presentation. -/
theorem IsSmoothAt.exists_notMem_isStandardSmooth_of_finiteType [Algebra.FiniteType k S]
    (𝔮 : Ideal S) [𝔮.IsPrime] [Algebra.IsSmoothAt k 𝔮] :
    ∃ g ∉ 𝔮, Algebra.IsStandardSmooth k (Localization.Away g) := by
  have : Algebra.FinitePresentation k S :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.IsSmoothAt.exists_notMem_isStandardSmooth (R := k) 𝔮


/-- If `S` is standard smooth over the field `k`, then `S_𝔮` is a regular local ring at every prime
`𝔮`: the Jacobian argument, steps (1)–(5) of the module docstring. -/
theorem IsStandardSmooth.isRegularLocalRing_localization_atPrime [Algebra.IsStandardSmooth k S]
    (𝔮 : Ideal S) [𝔮.IsPrime] : IsRegularLocalRing (Localization.AtPrime 𝔮) := by
  classical
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth k S›.out
  let : Fintype σ := Fintype.ofFinite σ
  -- the presentation `A = k[x_i] → S`, the prime `Q` of `A` over `𝔮`, and `Pl = A_Q`
  set A := P.Ring with hA
  have hsurj : Function.Surjective (algebraMap A S) := P.algebraMap_surjective
  set Q : Ideal A := 𝔮.comap (algebraMap A S) with hQ
  have : Q.IsPrime := Ideal.IsPrime.comap _
  have : IsRegularLocalRing (Localization.AtPrime Q) :=
    MvPolynomial.isRegularLocalRing_localization_atPrime (k := k) (ι := ι) Q
  -- the localized surjection `φ : A_Q → S_𝔮`
  set φ : Localization.AtPrime Q →+* Localization.AtPrime 𝔮 :=
    Localization.localRingHom Q 𝔮 (algebraMap A S) rfl with hφ
  have hφsurj : Function.Surjective φ := by
    intro z
    obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl z
    dsimp only
    obtain ⟨y', rfl⟩ := hsurj y
    obtain ⟨s', hs'⟩ := hsurj (s : S)
    have hs'Q : s' ∈ Q.primeCompl := by
      change s' ∉ Q
      rw [hQ, Ideal.mem_comap, hs']
      exact s.2
    refine ⟨IsLocalization.mk' (Localization.AtPrime Q) y' ⟨s', hs'Q⟩, ?_⟩
    rw [hφ, Localization.localRingHom_mk']
    congr 1
    exact Subtype.ext hs'
  -- the relations, moved to `A_Q`
  set f : σ → Localization.AtPrime Q :=
    fun j => algebraMap A (Localization.AtPrime Q) (P.relation j) with hf_def
  have hrel : ∀ j, algebraMap A S (P.relation j) = 0 := fun j =>
    (RingHom.mem_ker).mp (P.relation_mem_ker j)
  have hker : RingHom.ker φ = Ideal.span (Set.range f) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl x
      dsimp only at hx ⊢
      rw [RingHom.mem_ker, hφ, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hx
      obtain ⟨⟨t, ht⟩, ht0⟩ := hx
      obtain ⟨t', rfl⟩ := hsurj t
      have ht' : t' ∈ Q.primeCompl := by
        change t' ∉ Q
        rw [hQ, Ideal.mem_comap]
        exact ht
      have hmem : t' * a ∈ Ideal.span (Set.range P.relation) := by
        rw [P.span_range_relation_eq_ker]
        change t' * a ∈ RingHom.ker (algebraMap A S)
        rw [RingHom.mem_ker, map_mul]
        exact ht0
      have hx' : IsLocalization.mk' (Localization.AtPrime Q) a s =
          algebraMap A (Localization.AtPrime Q) (t' * a) *
            IsLocalization.mk' (Localization.AtPrime Q) (1 : A) (⟨t', ht'⟩ * s) := by
        rw [← IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.mk'_eq_iff_eq]
        simp only [Submonoid.coe_mul]
        congr 1
        ring
      rw [hx']
      refine Ideal.mul_mem_right _ _ ?_
      have := Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime Q)) hmem
      rwa [Ideal.map_span, ← Set.range_comp] at this
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      change φ (f j) = 0
      rw [hf_def, hφ, Localization.localRingHom_to_map, hrel, map_zero]
  -- the relations lie in the maximal ideal of `A_Q`
  have hf : ∀ j, f j ∈ maximalIdeal (Localization.AtPrime Q) := fun j => by
    rw [mem_maximalIdeal, mem_nonunits_iff, hf_def,
      IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q]
    change ¬ P.relation j ∉ Q
    rw [not_not, hQ, Ideal.mem_comap, hrel]
    exact zero_mem _
  -- step (3): the vectors `1 ⊗ d f_j` are linearly independent over `κ(Q)`
  set κ := Q.ResidueField with hκ
  set bκ := residueFieldTensorMvPolynomialLocalizationBasis (k := k) (ι := ι) Q with hbκ
  let π : (κ ⊗[Localization.AtPrime Q] Ω[Localization.AtPrime Q⁄k]) →ₗ[κ] (σ → κ) :=
    LinearMap.pi fun j => Finsupp.lapply (P.map j) ∘ₗ bκ.repr.toLinearMap
  let M : Matrix σ σ κ :=
    fun j i => algebraMap A κ (MvPolynomial.pderiv (P.map i) (P.relation j))
  have hπ : ∀ j, π (1 ⊗ₜ D k (Localization.AtPrime Q) (f j)) = M.row j := fun j => by
    funext i
    simp only [π, LinearMap.pi_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply, M, hf_def]
    exact residueFieldTensorMvPolynomialLocalizationBasis_repr_tmul_D (k := k) (ι := ι) Q
      (P.relation j) (P.map i)
  have hM : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hMeq : M = (P.jacobiMatrix.map (algebraMap A κ)).transpose := by
      ext j i
      simp [M, Matrix.transpose_apply, Matrix.map_apply,
        PreSubmersivePresentation.jacobiMatrix_apply]
    rw [hMeq, Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      isUnit_iff_ne_zero, Ne, Ideal.algebraMap_residueField_eq_zero]
    intro hdet
    have hunit := P.jacobian_isUnit
    rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det] at hunit
    exact ‹𝔮.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.mp hdet) hunit)
  have hli' : LinearIndependent κ fun j =>
      (1 : κ) ⊗ₜ[Localization.AtPrime Q] D k (Localization.AtPrime Q) (f j) := by
    refine LinearIndependent.of_comp π ?_
    have := Matrix.linearIndependent_rows_iff_isUnit.mpr hM
    convert this using 1
    funext j
    exact hπ j
  -- step (4): the classes of the `f_j` in `𝔪/𝔪²` are linearly independent
  have hli : LinearIndependent κ fun j =>
      (maximalIdeal (Localization.AtPrime Q)).toCotangent ⟨f j, hf j⟩ := by
    refine LinearIndependent.of_comp (cotangentSpaceToTensor k (Localization.AtPrime Q)) ?_
    convert hli' using 1
    funext j
    exact cotangentSpaceToTensor_toCotangent k (Localization.AtPrime Q) ⟨f j, hf j⟩
  -- step (5): the quotient is regular, and it is `S_𝔮`
  obtain ⟨hreg, -⟩ := IsRegularLocalRing.quotient_span_range_of_linearIndependent f hf hli
  rw [← hker] at hreg
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime Q ⧸ RingHom.ker φ) (RingHom.quotientKerEquivOfSurjective hφsurj)

/-- If the finite type `k`-algebra `S` is smooth at `𝔮` over `k`, then `S_𝔮` is a regular local
ring, for any field `k` (the last sentence of [Sta, Tag 00TT], assembled from [Sta, Tags 00T6,
00RX, 00RU, 00NQ]). Standard smoothness of some `S_g` with `g ∉ 𝔮`, then the Jacobian argument on
`S_g`, whose localization at `𝔮 S_g` is `S_𝔮`. -/
theorem IsSmoothAt.isRegularLocalRing [Algebra.FiniteType k S] (𝔮 : Ideal S) [𝔮.IsPrime]
    [Algebra.IsSmoothAt k 𝔮] : IsRegularLocalRing (Localization.AtPrime 𝔮) := by
  obtain ⟨g, hg, hsm⟩ := IsSmoothAt.exists_notMem_isStandardSmooth_of_finiteType (k := k) 𝔮
  set T := Localization.Away g with hT
  set 𝔮' : Ideal T := 𝔮.map (algebraMap S T) with h𝔮'
  have hdisj : Disjoint (Submonoid.powers g : Set S) (𝔮 : Set S) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime g).mpr hg
  have : 𝔮'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) T 𝔮 ‹_› hdisj
  have hcomap : 𝔮'.comap (algebraMap S T) = 𝔮 :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) T ‹𝔮.IsPrime› hdisj
  have hcompl : (𝔮'.comap (algebraMap S T)).primeCompl = 𝔮.primeCompl :=
    Submonoid.ext fun x => by
      change x ∉ 𝔮'.comap (algebraMap S T) ↔ x ∉ 𝔮
      rw [hcomap]
  have hloc : IsLocalization 𝔮.primeCompl (Localization.AtPrime 𝔮') := by
    have := IsLocalization.isLocalization_atPrime_localization_atPrime (Submonoid.powers g) 𝔮'
    rwa [IsLocalization.AtPrime, hcompl] at this
  have : IsRegularLocalRing (Localization.AtPrime 𝔮') :=
    IsStandardSmooth.isRegularLocalRing_localization_atPrime (k := k) 𝔮'
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv 𝔮.primeCompl (Localization.AtPrime 𝔮')
      (Localization.AtPrime 𝔮)).toRingEquiv

end Algebra

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u

open KaehlerDifferential
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin

namespace Algebra

variable (k K : Type u) [Field k] [Field K] [Algebra k K]


end Algebra

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u

open IsLocalRing KaehlerDifferential
open scoped TensorProduct

namespace Algebra.IsStandardSmoothOfRelativeDimension

variable {k : Type u} [Field k] {S : Type u} [CommRing S] [Algebra k S]


end Algebra.IsStandardSmoothOfRelativeDimension

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- For `X` locally of finite type over a field `k`, a point of the smooth locus of `X → Spec k` is
a regular point (the last sentence of [Sta, Tag 00TT]). -/
theorem Scheme.isRegularAt_of_mem_smoothLocus (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {x : X} (hx : x ∈ f.smoothLocus) : X.IsRegularAt x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let := f.sectionsAlgebra U
  have : Algebra.FiniteType k Γ(X, U) := f.finiteType_sectionsAlgebra hU
  have : Algebra.IsSmoothAt k (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    (f.mem_smoothLocus_iff_isSmoothAt hU hxU).mp hx
  rw [Scheme.isRegularAt_iff_isRegularLocalRing_localization hU hxU]
  exact Algebra.IsSmoothAt.isRegularLocalRing (k := k) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal


end AlgebraicGeometry

end

section

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/


universe u

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- For `X` locally of finite type over a perfect field `k`, a point lies in the smooth locus of
`X → Spec k` iff it is a regular point ([Sta, Tag 00TV] with [Sta, Tag 00TT]; see also
[Sta, Tag 038X]). -/
theorem Scheme.mem_smoothLocus_iff_isRegularAt [PerfectField k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (x : X) : x ∈ f.smoothLocus ↔ X.IsRegularAt x := by
  refine ⟨Scheme.isRegularAt_of_mem_smoothLocus f, fun hx => ?_⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let := f.sectionsAlgebra U
  have : Algebra.FiniteType k Γ(X, U) := f.finiteType_sectionsAlgebra hU
  rw [Scheme.isRegularAt_iff_isRegularLocalRing_localization hU hxU] at hx
  rw [f.mem_smoothLocus_iff_isSmoothAt hU hxU]
  exact Algebra.IsSmoothAt.of_isRegularLocalRing_of_perfectField (k := k)
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal

/-- Over a perfect field `k`, `X → Spec k` locally of finite type is smooth iff `X` is regular. -/
theorem Scheme.smooth_iff_isRegular [PerfectField k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] : Smooth f ↔ IsRegular X := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, isRegular_iff, eq_top_iff]
  constructor
  · intro h x
    exact (Scheme.mem_smoothLocus_iff_isRegularAt f x).mp
      (SetLike.le_def.mp h (TopologicalSpace.Opens.mem_top x))
  · intro h
    exact SetLike.le_def.mpr fun x _ => (Scheme.mem_smoothLocus_iff_isRegularAt f x).mpr (h x)

end AlgebraicGeometry

end

section

open AlgebraicGeometry CategoryTheory

namespace Resolution

universe u

/-- Convert a proper regular model that is an isomorphism on dense opens into
the integral, smooth, birational model used in the resolution target. -/
theorem of_regular_model (k : Type u) [Field k] [PerfectField k] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX] [IsIntegral X]
    (π : Y ⟶ X) [IsProper π] [IsRegular Y] (U : X.Opens)
    (hU : Dense (U : Set X)) (hV : Dense (π ⁻¹' (U : Set X))) [IsIso (π ∣_ U)] :
    IsIntegral Y ∧ IsProper π ∧ Smooth (π ≫ sX) ∧ Scheme.BirationalOver π (𝟙 X) := by
  let V := π ⁻¹ᵁ U
  have : Nonempty U.toScheme := hU.nonempty.to_subtype
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : IsIntegral V.toScheme := IsIntegral.of_isIso (inv (π ∣_ U))
  have : IrreducibleSpace (V : Set Y) := inferInstanceAs (IrreducibleSpace V.toScheme)
  have hI : IsIrreducible (V : Set Y) := IsIrreducible.of_subtype
  have : IrreducibleSpace Y := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set Y)
    rw [← hV.closure_eq]
    exact hI.closure)
  have : IsReduced Y := by
    apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro y
    have : IsRegularLocalRing (Y.presheaf.stalk y) := IsRegular.isRegularAt y
    infer_instance
  refine ⟨isIntegral_of_irreducibleSpace_of_isReduced _, inferInstance,
    (Scheme.smooth_iff_isRegular _).mpr inferInstance, ?_⟩
  refine ⟨⟨V, hV, U, hU, asIso (π ∣_ U)⟩, ?_⟩
  change ((π ∣_ U) ≫ U.ι ≫ 𝟙 X) = (V.ι ≫ π)
  rw [Category.comp_id, morphismRestrict_ι]

end Resolution

end

section

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/


open Module
open scoped nonZeroDivisors

universe u

namespace Singularity.Algebra


/-- Let `P → A` be a finite injective map of domains, with `P` Noetherian. If the integral closure of `P` in `Frac A` is a finite `P`-module, then the integral closure of `A` in `Frac A` is a finite `A`-module. -/
theorem finite_integralClosure_of_finite_of_finite (P A : Type*) [CommRing P] [IsDomain P]
    [IsNoetherianRing P] [CommRing A] [IsDomain A] [Algebra P A] [IsTorsionFree P A]
    [Module.Finite P A] (hC : Module.Finite P (integralClosure P (FractionRing A))) :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  have hN : IsNoetherian P (integralClosure P (FractionRing A)) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  have hN' : IsNoetherian P (Subalgebra.toSubmodule
      ((integralClosure P (FractionRing A)).restrictScalars P)) := hN
  have hle : (Subalgebra.toSubmodule (integralClosure A (FractionRing A))).restrictScalars P ≤
      Subalgebra.toSubmodule ((integralClosure P (FractionRing A)).restrictScalars P) :=
    fun x hx => isIntegral_trans (R := P) x hx
  have hfg : ((Subalgebra.toSubmodule (integralClosure A (FractionRing A))).restrictScalars P).FG :=
    Module.Finite.iff_fg.mp (isNoetherian_of_le hle).finite
  exact Module.Finite.iff_fg.mpr (Submodule.FG.of_restrictScalars P hfg)


end Singularity.Algebra

end

section

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/


open Module Polynomial
open scoped nonZeroDivisors

universe u v

namespace Singularity.Algebra

noncomputable local instance normalizationcharpFractionAlgebra
    (R K : Type*) [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K] :
    Algebra (FractionRing R) K := FractionRing.liftAlgebra R K

/-- Let `L` be a normal extension of `K`. Then the field of the elements of `L` that each `K`-automorphism of `L` fixes is purely inseparable over `K`. -/
theorem isPurelyInseparable_fixedField_top (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Normal K L] :
    IsPurelyInseparable K (IntermediateField.fixedField (⊤ : Subgroup Gal(L/K))) := by
  classical
  rw [isPurelyInseparable_iff_natSepDegree_eq_one]
  intro x
  have hx : IsIntegral K (x : L) := Algebra.IsIntegral.isIntegral (x : L)
  rw [IntermediateField.minpoly_eq x, natSepDegree_eq_of_splits _ (Normal.splits' (x : L)),
    Finset.card_eq_one]
  refine ⟨(x : L), ?_⟩
  ext y
  simp only [Finset.mem_singleton, Multiset.mem_toFinset]
  constructor
  · intro hy
    rw [mem_aroots] at hy
    have hmy : minpoly K (x : L) = minpoly K y :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) hy.2 (minpoly.monic hx)
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (E := L)).mp hmy.symm
    have hfix := (IntermediateField.mem_fixedField_iff _ _).mp x.2 σ (Subgroup.mem_top _)
    rw [← hσ]
    exact hfix
  · rintro rfl
    exact mem_aroots.mpr ⟨minpoly.ne_zero hx, minpoly.aeval K _⟩

/-- Let `P` be a Noetherian domain with field of fractions `K`, and let `K ⊆ M ⊆ L` be finite extensions with `L` separable over `M`. If the integral closure of `P` in `M` is a finite `P`-module, then the integral closure of `P` in `L` is a finite `P`-module. -/
theorem finite_integralClosure_of_tower (P K M L : Type*) [CommRing P] [IsDomain P]
    [IsNoetherianRing P] [Field K] [Field M] [Field L] [Algebra P K] [IsFractionRing P K]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [Algebra P M] [Algebra P L] [IsScalarTower P K M] [IsScalarTower P K L] [IsScalarTower P M L]
    [FiniteDimensional K L] [Algebra.IsSeparable M L]
    (hM : Module.Finite P (integralClosure P M)) :
    Module.Finite P (integralClosure P L) := by
  have : IsNoetherianRing (integralClosure P M) := IsNoetherianRing.of_finite P _
  have : FiniteDimensional K M := FiniteDimensional.left K M L
  have : IsFractionRing (integralClosure P M) M :=
    integralClosure.isFractionRing_of_finite_extension K M
  have : IsIntegrallyClosed (integralClosure P M) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension K
  have : IsScalarTower P (integralClosure P M) L := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [IsScalarTower.algebraMap_apply P M L]; rfl)
  have : FiniteDimensional M L := FiniteDimensional.right K M L
  have hC : Module.Finite (integralClosure P M) (integralClosure (integralClosure P M) L) :=
    IsIntegralClosure.finite (integralClosure P M) M L _
  have hfg : ((Subalgebra.toSubmodule (integralClosure (integralClosure P M) L)).restrictScalars
      P).FG := Submodule.FG.restrictScalars (Module.Finite.iff_fg.mp hC)
  have hN : IsNoetherian P ((Subalgebra.toSubmodule
      (integralClosure (integralClosure P M) L)).restrictScalars P) :=
    isNoetherian_of_fg_of_noetherian _ hfg
  have hle : Subalgebra.toSubmodule (integralClosure P L) ≤
      (Subalgebra.toSubmodule (integralClosure (integralClosure P M) L)).restrictScalars P :=
    fun x hx => IsIntegral.tower_top (A := integralClosure P M) hx
  exact (isNoetherian_of_le hle).finite


/-- Let `P` be a Noetherian domain with field of fractions `K`. Suppose that for each finite purely inseparable extension `M` of `K`, the integral closure of `P` in `M` is a finite `P`-module. Then this is also true for each finite extension `L` of `K`. The proof uses the normal closure of `L` and the fixed field of its automorphism group. -/
theorem finite_integralClosure_of_isPurelyInseparable (P K : Type*) [CommRing P] [IsDomain P]
    [IsNoetherianRing P] [Field K] [Algebra P K] [IsFractionRing P K] (L : Type u) [Field L]
    [Algebra K L] [Algebra P L] [IsScalarTower P K L] [FiniteDimensional K L]
    (h : ∀ (M : Type u) [Field M] [Algebra K M] [Algebra P M] [IsScalarTower P K M]
      [FiniteDimensional K M] [IsPurelyInseparable K M], Module.Finite P (integralClosure P M)) :
    Module.Finite P (integralClosure P L) := by
  let L' := IntermediateField.normalClosure K L (AlgebraicClosure L)
  let M := IntermediateField.fixedField (⊤ : Subgroup Gal(L'/K))
  have : Algebra.IsSeparable M L' := by
    have := IsGalois.of_fixed_field L' (⊤ : Subgroup Gal(L'/K))
    exact this.to_isSeparable
  have : IsPurelyInseparable K M := isPurelyInseparable_fixedField_top K L'
  have : IsScalarTower P M L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hL' : Module.Finite P (integralClosure P L') :=
    finite_integralClosure_of_tower P K M L' (h M)
  have : IsNoetherian P (integralClosure P L') := isNoetherian_of_isNoetherianRing_of_finite _ _
  let f : L →ₐ[P] L' := (IsScalarTower.toAlgHom K L L').restrictScalars P
  refine Module.Finite.of_injective (f.mapIntegralClosure).toLinearMap (fun x y hxy => ?_)
  exact Subtype.ext (f.injective (congrArg Subtype.val hxy))

/-- Let `T` be a normal Noetherian domain that is a finite `P`-algebra, with `P` Noetherian, and let `K'` be the field of fractions of `T`. If a field `M` has a `P`-algebra map to `K'`, then the integral closure of `P` in `M` is a finite `P`-module. -/
theorem finite_integralClosure_of_algHom (P T K' M : Type*) [CommRing P] [IsNoetherianRing P]
    [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [Algebra P T] [Module.Finite P T]
    [Field K'] [Algebra T K'] [IsFractionRing T K'] [Algebra P K'] [IsScalarTower P T K']
    [Field M] [Algebra P M] (ι : M →ₐ[P] K') :
    Module.Finite P (integralClosure P M) := by
  let N := LinearMap.range ((Algebra.linearMap T K').restrictScalars P)
  have hfg : N.FG := by
    change (LinearMap.range _).FG
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map _
  have : IsNoetherian P N := isNoetherian_of_fg_of_noetherian N hfg
  have hmem : ∀ x : integralClosure P M, ι x ∈ N := by
    intro x
    have h1 : IsIntegral T (ι x) := (x.2.map ι).tower_top
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
    exact ⟨t, ht⟩
  let g : integralClosure P M →ₗ[P] N :=
    LinearMap.codRestrict N (ι.toLinearMap ∘ₗ (integralClosure P M).val.toLinearMap) hmem
  refine Module.Finite.of_injective g (fun x y hxy => ?_)
  have : ι x = ι y := congrArg Subtype.val hxy
  exact Subtype.ext (ι.injective this)


/-- Let `k'` be an extension of `k` of characteristic `p`, and let `q = p ^ e`. If each coefficient of `f` has a `q`-th root in `k'`, then the polynomial `f(X₁ ^ q, ..., Xₛ ^ q)` over `k'` is the `q`-th power of a polynomial over `k'`. -/
theorem expand_map_eq_pow {σ k k' : Type*} [Field k] [Field k'] [Algebra k k'] (p e : ℕ)
    [ExpChar k' p] (root : k → k') (f : MvPolynomial σ k)
    (hroot : ∀ c ∈ f.coeffs, root c ^ p ^ e = algebraMap k k' c) :
    MvPolynomial.expand (p ^ e) (MvPolynomial.map (algebraMap k k') f) =
      (∑ α ∈ f.support, MvPolynomial.monomial α (root (f.coeff α))) ^ p ^ e := by
  rw [← MvPolynomial.map_iterateFrobenius_expand, MvPolynomial.map_expand]
  congr 1
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
  simp only [map_sum, MvPolynomial.map_monomial, iterateFrobenius_def]
  refine Finset.sum_congr rfl (fun α hα => ?_)
  rw [hroot _ (MvPolynomial.coeff_mem_coeffs α (MvPolynomial.mem_support_iff.mp hα))]


/-- The map `k[X₁, ..., Xₛ] → k'[X₁, ..., Xₛ]` that sends `Xᵢ` to `Xᵢ ^ q`. -/
noncomputable def expandMap (σ k k' : Type*) [Field k] [Field k'] [Algebra k k'] (q : ℕ) :
    MvPolynomial σ k →+* MvPolynomial σ k' :=
  (MvPolynomial.expand q).toRingHom.comp (MvPolynomial.map (algebraMap k k'))

theorem expandMap_C {σ k k' : Type*} [Field k] [Field k'] [Algebra k k'] (q : ℕ) (c : k) :
    expandMap σ k k' q (MvPolynomial.C c) = MvPolynomial.C (algebraMap k k' c) := by
  simp [expandMap]

theorem expandMap_X {σ k k' : Type*} [Field k] [Field k'] [Algebra k k'] (q : ℕ) (i : σ) :
    expandMap σ k k' q (MvPolynomial.X i) = MvPolynomial.X i ^ q := by
  simp [expandMap]

/-- If `k'` is finite over `k` and `q > 0`, then `k'[X₁, ..., Xₛ]` is finite over `k[X₁, ..., Xₛ]` by the map `Xᵢ ↦ Xᵢ ^ q`. -/
theorem expandMap_finite (σ k k' : Type*) [Finite σ] [Field k] [Field k'] [Algebra k k']
    [FiniteDimensional k k'] {q : ℕ} (hq : 0 < q) : (expandMap σ k k' q).Finite := by
  let : Algebra (MvPolynomial σ k) (MvPolynomial σ k') := (expandMap σ k k' q).toAlgebra
  have : IsScalarTower k (MvPolynomial σ k) (MvPolynomial σ k') :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      rw [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq, expandMap_C]; rfl)
  have : Algebra.FiniteType k (MvPolynomial σ k') := Algebra.FiniteType.trans (S := k')
    inferInstance inferInstance
  have : Algebra.FiniteType (MvPolynomial σ k) (MvPolynomial σ k') :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have : Algebra.IsIntegral (MvPolynomial σ k) (MvPolynomial σ k') := by
    constructor
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have h : IsIntegral k (MvPolynomial.C a : MvPolynomial σ k') :=
        (Algebra.IsIntegral.isIntegral (R := k) a).map (IsScalarTower.toAlgHom k k' _)
      exact h.tower_top
    | add f g hf hg => exact hf.add hg
    | mul_X f i hf =>
      refine hf.mul ⟨X ^ q - C (MvPolynomial.X i), monic_X_pow_sub_C _ hq.ne', ?_⟩
      simp [RingHom.algebraMap_toAlgebra, expandMap_X]
  exact Algebra.IsIntegral.finite

theorem expandMap_injective (σ k k' : Type*) [Field k] [Field k'] [Algebra k k'] (p e : ℕ)
    [ExpChar k' p] : Function.Injective (expandMap σ k k' (p ^ e)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h := MvPolynomial.map_iterateFrobenius_expand p (MvPolynomial.map (algebraMap k k') f) e
  rw [show MvPolynomial.expand (p ^ e) (MvPolynomial.map (algebraMap k k') f) = 0 from hf,
    map_zero] at h
  have h2 : MvPolynomial.map (algebraMap k k') f = 0 :=
    (pow_eq_zero_iff (pow_pos (expChar_pos k' p) e).ne').mp h.symm
  exact MvPolynomial.map_injective _ (algebraMap k k').injective (h2.trans (map_zero _).symm)


/-- Let `k` be a field of characteristic `p > 0`, let `P = k[X₁, ..., Xₛ]`, and let `M` be a finite purely inseparable extension of `Frac P`. Then the integral closure of `P` in `M` is a finite `P`-module. -/
theorem finite_integralClosure_mvPolynomial_of_isPurelyInseparable (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (s : ℕ) (M : Type v) [Field M]
    [Algebra (FractionRing (MvPolynomial (Fin s) k)) M] [Algebra (MvPolynomial (Fin s) k) M]
    [IsScalarTower (MvPolynomial (Fin s) k) (FractionRing (MvPolynomial (Fin s) k)) M]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin s) k)) M]
    [IsPurelyInseparable (FractionRing (MvPolynomial (Fin s) k)) M] :
    Module.Finite (MvPolynomial (Fin s) k) (integralClosure (MvPolynomial (Fin s) k) M) := by
  classical
  set P := MvPolynomial (Fin s) k
  set K := FractionRing P
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  set e := IsPurelyInseparable.exponent K M
  set q := p ^ e
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos e
  let b := Module.finBasis K M
  have ha : ∀ j, ∃ a : K, algebraMap K M a = b j ^ q := fun j =>
    IsPurelyInseparable.exponent_def' K p (b j)
  choose a ha using ha
  have hfg : ∀ j, ∃ x : P × P⁰, IsLocalization.mk' K x.1 x.2 = a j := fun j =>
    IsLocalization.mk'_surjective P⁰ (a j)
  choose fg hfg using hfg
  let S : Finset k := Finset.univ.biUnion (fun j => (fg j).1.coeffs ∪ ((fg j).2 : P).coeffs)
  let Ω := AlgebraicClosure k
  have hrt : ∀ c : k, ∃ r : Ω, r ^ q = algebraMap k Ω c := fun c =>
    IsAlgClosed.exists_pow_nat_eq _ hq
  choose rt hrt using hrt
  let k' := IntermediateField.adjoin k (↑(S.image rt) : Set Ω)
  have : FiniteDimensional k k' :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : CharP k' p := charP_of_injective_algebraMap (algebraMap k k').injective p
  let root : k → k' := fun c => if hc : c ∈ S then
    ⟨rt c, IntermediateField.subset_adjoin k _ (by simpa using Finset.mem_image_of_mem rt hc)⟩
    else 0
  have hroot : ∀ c ∈ S, root c ^ q = algebraMap k k' c := by
    intro c hc
    apply (algebraMap k' Ω).injective
    rw [map_pow, ← IsScalarTower.algebraMap_apply, ← hrt c]
    simp only [root, hc, ↓reduceDIte]
    rfl
  let T := MvPolynomial (Fin s) k'
  let φ := expandMap (Fin s) k k' q
  let : Algebra P T := φ.toAlgebra
  have : Module.Finite P T := expandMap_finite (Fin s) k k' hq
  let K' := FractionRing T
  have hinj : Function.Injective (algebraMap P K') := by
    rw [IsScalarTower.algebraMap_eq P T K']
    exact (IsFractionRing.injective T K').comp (expandMap_injective (Fin s) k k' p e)
  let algKK' : Algebra K K' := (IsFractionRing.lift (K := K) hinj).toAlgebra
  letI : SMul K K' := algKK'.toSMul
  have : IsScalarTower P K K' := IsScalarTower.of_algebraMap_eq (R := P) (S := K) (A := K') (fun x =>
    (IsFractionRing.lift_algebraMap (K := K) hinj x).symm)
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  have hpow : ∀ x : P, x.coeffs ⊆ S → ∃ z : T, φ x = z ^ q := fun x hx =>
    ⟨_, expand_map_eq_pow p e root x (fun c hc => hroot c (hx hc))⟩
  have hsplit : ∀ j, ((minpoly K (b j)).map (algebraMap K K')).Splits := by
    intro j
    obtain ⟨z1, hz1⟩ := hpow (fg j).1 (fun c hc => Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_union_left _ hc⟩)
    obtain ⟨z2, hz2⟩ := hpow ((fg j).2 : P) (fun c hc => Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hc⟩)
    have hz : algebraMap K K' (a j) =
        (algebraMap T K' z1 / algebraMap T K' z2) ^ q := by
      rw [← hfg j, RingHom.algebraMap_toAlgebra, IsFractionRing.lift_mk', div_pow,
        ← map_pow, ← map_pow, ← hz1, ← hz2]
      rfl
    have hdvd : minpoly K (b j) ∣ X ^ q - C (a j) :=
      minpoly.dvd K (b j) (by simp [ha j])
    have hne : (X ^ q - C (algebraMap K K' (a j)) : K'[X]) ≠ 0 :=
      (monic_X_pow_sub_C _ hq.ne').ne_zero
    refine Splits.of_dvd (g := X ^ q - C (algebraMap K K' (a j))) ?_ hne ?_
    · rw [hz, C_pow, ← sub_pow_char_pow]
      exact (Splits.X_sub_C _).pow _
    · simpa using Polynomial.map_dvd (algebraMap K K') hdvd
  have hadj : IntermediateField.adjoin K (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← b.sum_repr x]
    exact sum_mem (fun j _ => IntermediateField.smul_mem _
      (IntermediateField.subset_adjoin K (Set.range b) (Set.mem_range_self j)))
  obtain ⟨ι⟩ := IntermediateField.nonempty_algHom_of_adjoin_splits (fun x hx => by
    obtain ⟨j, rfl⟩ := hx
    exact ⟨Algebra.IsIntegral.isIntegral _, hsplit j⟩) hadj
  have : IsIntegrallyClosed T := UniqueFactorizationMonoid.instIsIntegrallyClosed
  exact finite_integralClosure_of_algHom P T K' M (ι.restrictScalars P)

/-- Let `k` be a field and let `L` be a finite extension of the field of fractions of `P = k[X₁, ..., Xₛ]`. Then the integral closure of `P` in `L` is a finite `P`-module. -/
theorem finite_integralClosure_mvPolynomial (k : Type u) [Field k] (s : ℕ) (L : Type u) [Field L]
    [Algebra (FractionRing (MvPolynomial (Fin s) k)) L] [Algebra (MvPolynomial (Fin s) k) L]
    [IsScalarTower (MvPolynomial (Fin s) k) (FractionRing (MvPolynomial (Fin s) k)) L]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin s) k)) L] :
    Module.Finite (MvPolynomial (Fin s) k) (integralClosure (MvPolynomial (Fin s) k) L) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    refine finite_integralClosure_of_isPurelyInseparable (MvPolynomial (Fin s) k)
      (FractionRing (MvPolynomial (Fin s) k)) L ?_
    intro M _ _ _ _ _ _
    exact finite_integralClosure_mvPolynomial_of_isPurelyInseparable k p s M
  · have : CharZero k := CharP.charP_to_charZero k
    have : CharZero (FractionRing (MvPolynomial (Fin s) k)) :=
      charZero_of_injective_algebraMap (algebraMap k _).injective
    have : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin s) k)) L :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    exact IsIntegralClosure.finite _ (FractionRing (MvPolynomial (Fin s) k)) L _

/-- **Finiteness of the normalization** (E. Noether). Let `A` be a domain that is a finitely generated algebra over a field `k`. Then the integral closure of `A` in `Frac A` is a finite `A`-module. -/
theorem finite_integralClosure (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] : Module.Finite A (integralClosure A (FractionRing A)) := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin s) k) A := hfin
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ A).mpr hinj
  have : IsTorsionFree (MvPolynomial (Fin s) k) A :=
    Module.IsTorsionFree.trans_faithfulSMul (R := MvPolynomial (Fin s) k) (A := A) (M := A)
  exact finite_integralClosure_of_finite_of_finite (MvPolynomial (Fin s) k) A
    (finite_integralClosure_mvPolynomial k s (FractionRing A))

end Singularity.Algebra

end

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

/- ### 5. Dimension 1 -/

section DimOne

variable [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]

omit [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] in
/-- A ring of dimension 1 is not a field. -/
theorem not_isField_of_ringKrullDim_eq_one (h : ringKrullDim R = 1) : ¬ IsField R := by
  intro hF
  rw [ringKrullDim_eq_zero_of_isField hF] at h
  exact zero_ne_one h

/-- In a local domain of dimension 1, the maximal ideal is the only nonzero prime. -/
theorem eq_maximalIdeal_of_isPrime_of_ne_bot (h : ringKrullDim R = 1) {P : Ideal R}
    [hP : P.IsPrime] (hne : P ≠ ⊥) : P = maximalIdeal R := by
  by_contra hPm
  have hlt : P < maximalIdeal R := lt_of_le_of_ne (le_maximalIdeal hP.ne_top) hPm
  have hm : (maximalIdeal R).height = 1 := by
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [h] at this
    exact_mod_cast this
  have hPh : P.height < 1 := by
    have := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
    rwa [hm] at this
  have h0 : P.height = 0 := Order.lt_one_iff.mp hPh
  exact hne (Ideal.height_eq_zero_iff_eq_bot.mp h0)

/-- A Noetherian local domain of dimension 1 is regular if and only if it is a discrete
valuation ring ([AM69, Proposition 9.2]). -/
theorem isRegularLocalRing_iff_isDiscreteValuationRing (h : ringKrullDim R = 1) :
    IsRegularLocalRing R ↔ IsDiscreteValuationRing R := by
  have hF := not_isField_of_ringKrullDim_eq_one h
  have e := (IsDiscreteValuationRing.TFAE R hF).out 0 5
  rw [e, IsRegularLocalRing.iff_finrank_cotangentSpace R, h]
  constructor
  · intro e; exact_mod_cast e
  · intro e; exact_mod_cast e

/-- A Noetherian local domain of dimension 1 is regular if and only if it is integrally closed
([AM69, Proposition 9.2], [Mat89, Theorem 11.2]). -/
theorem isRegularLocalRing_iff_isIntegrallyClosed (h : ringKrullDim R = 1) :
    IsRegularLocalRing R ↔ IsIntegrallyClosed R := by
  have hF := not_isField_of_ringKrullDim_eq_one h
  have e := (IsDiscreteValuationRing.TFAE R hF).out 0 3
  rw [isRegularLocalRing_iff_isDiscreteValuationRing h, e]
  refine ⟨And.left, fun hic => ⟨hic, ⟨maximalIdeal R, ⟨?_, inferInstance⟩, ?_⟩⟩⟩
  · intro hm
    exact hF ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr hm)
  · rintro P ⟨hne, hP⟩
    exact eq_maximalIdeal_of_isPrime_of_ne_bot h hne

end DimOne

end Singularity.Algebra

end

section


universe u v

namespace Singularity.Algebra

open Polynomial

/-- The theorem of E. Noether for a field of fractions `B` of `A` that is not `FractionRing A`. -/
theorem finite_integralClosure_of_isFractionRing (k A : Type u) (B : Type v) [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [Algebra A B]
    [IsFractionRing A B] : Module.Finite A (integralClosure A B) := by
  have := finite_integralClosure k A
  let e : FractionRing A ≃ₐ[A] B := IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) B
  exact Module.Finite.equiv e.mapIntegralClosure.toLinearEquiv

variable {A : Type u} {K : Type v} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K]

omit [IsDomain A] [IsFractionRing A K] in
/-- Let `A` be a domain with field of fractions `K` and a finite normalization. Let `p` be a prime ideal of `A`, and assume that a localization `S` of `A` at `p` is integrally closed. Then there is an element `s ∉ p` such that `s b ∈ A` for each element `b` of `K` that is integral over `A`. -/
theorem exists_smul_mem_of_isIntegrallyClosed_localization
    [Module.Finite A (integralClosure A K)] (p : Ideal A) [p.IsPrime]
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.AtPrime S p] [Algebra S K]
    [IsScalarTower A S K] [IsFractionRing S K] [IsIntegrallyClosed S] :
    ∃ s ∉ p, ∀ b : K, IsIntegral A b → ∃ a : A, algebraMap A K a = s • b := by
  classical
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := A) (M := integralClosure A K)
  have key : ∀ g : integralClosure A K, ∃ u ∈ p.primeCompl, ∃ a : A,
      algebraMap A K a = u • (g : K) := by
    intro g
    have hg : IsIntegral S (g : K) := (g.2 : IsIntegral A (g : K)).tower_top
    obtain ⟨t, ht⟩ := (IsIntegrallyClosed.isIntegral_iff (R := S) (K := K)).mp hg
    obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl t
    refine ⟨u, u.2, a, ?_⟩
    simp only [Algebra.smul_def, ← ht, IsScalarTower.algebraMap_apply A S K, ← map_mul,
      IsLocalization.mk'_spec']
  choose u hu a ha using key
  have H : ∀ x ∈ Submodule.span A (G : Set (integralClosure A K)),
      ∃ c : A, algebraMap A K c = (∏ g ∈ G, u g) • (x : K) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem g hg =>
      refine ⟨(∏ h ∈ G.erase g, u h) * a g, ?_⟩
      rw [map_mul, ha, ← Finset.prod_erase_mul G _ hg]
      simp only [Algebra.smul_def, map_mul, mul_assoc]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨cx, hx⟩ := hx
      obtain ⟨cy, hy⟩ := hy
      exact ⟨cx + cy, by rw [map_add, hx, hy, Subalgebra.coe_add, smul_add]⟩
    | smul r x _ hx =>
      obtain ⟨cx, hx⟩ := hx
      refine ⟨r * cx, ?_⟩
      show _ = _ • (r • (x : K))
      rw [map_mul, hx, smul_comm, Algebra.smul_def r]
  refine ⟨∏ g ∈ G, u g, ?_, fun b hb => H ⟨b, hb⟩ (by rw [hG]; trivial)⟩
  show _ ∈ p.primeCompl
  exact Submonoid.prod_mem _ fun g _ => hu g

omit [IsDomain A] in
/-- Let `A` be a domain with field of fractions `K`, and let `s ∈ A` be an element with `s b ∈ A` for each element `b` of `K` that is integral over `A`. Then the localization `A_s` is integrally closed. -/
theorem isIntegrallyClosed_of_isLocalization_away (s : A)
    (hs : ∀ b : K, IsIntegral A b → ∃ a : A, algebraMap A K a = s • b)
    (R : Type*) [CommRing R] [IsDomain R] [Algebra A R] [IsLocalization.Away s R] [Algebra R K]
    [IsScalarTower A R K] [IsFractionRing R K] : IsIntegrallyClosed R := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : Subsingleton R := IsLocalization.subsingleton (M := Submonoid.powers (0 : A))
      (Submonoid.mem_powers 0)
    exact not_subsingleton R this
  have hsK : algebraMap A K s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hs0
  refine (isIntegrallyClosed_iff K).mpr fun {x} hx => ?_
  obtain ⟨⟨m, n, rfl⟩, hm⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers s) (Rₘ := R) x hx
  obtain ⟨a, ha⟩ := hs _ hm
  let t : Submonoid.powers s := ⟨s ^ (n + 1), n + 1, rfl⟩
  refine ⟨IsLocalization.mk' R a t, ?_⟩
  have hsn : algebraMap A K (s ^ (n + 1)) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hsK
  have hspec : IsLocalization.mk' R a t * algebraMap A R (s ^ (n + 1)) = algebraMap A R a :=
    IsLocalization.mk'_spec R a t
  apply mul_right_cancel₀ hsn
  rw [IsScalarTower.algebraMap_apply A R K (s ^ (n + 1)), ← map_mul, hspec,
    ← IsScalarTower.algebraMap_apply, ha]
  simp only [Submonoid.smul_def, Algebra.smul_def, map_pow, ← IsScalarTower.algebraMap_apply]
  ring

end Singularity.Algebra

end

section

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/


universe u

namespace Singularity.Curves

open Singularity.Algebra

/-- Let `A` be a domain that is a finitely generated algebra of dimension at most 1 over a field. Then the normalization of `A` is a Dedekind domain. -/
theorem isDedekindDomain_integralClosure (k A : Type u) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Ring.DimensionLEOne A] :
    IsDedekindDomain (integralClosure A (FractionRing A)) := by
  have : Module.Finite A (integralClosure A (FractionRing A)) := finite_integralClosure k A
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (integralClosure A (FractionRing A)) :=
    IsNoetherianRing.of_finite A (integralClosure A (FractionRing A))
  have : IsIntegrallyClosed (integralClosure A (FractionRing A)) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing A)
  have : IsDedekindRing (integralClosure A (FractionRing A)) :=
    (isDedekindRing_iff _ (FractionRing (integralClosure A (FractionRing A)))).mpr
      ⟨inferInstance, inferInstance,
        fun hx => (isIntegrallyClosed_iff (FractionRing _)).mp inferInstance hx⟩
  infer_instance


end Singularity.Curves

end

section

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/


open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- The points of `X` whose local ring is a regular local ring. -/
def regularLocus (X : Scheme.{u}) : Set X :=
  {x | IsRegularLocalRing (X.presheaf.stalk x)}

/-- The scheme `X` is regular: each local ring of `X` is a regular local ring. -/
def IsRegularScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

/-- A morphism `π : Y ⟶ X` is a resolution of singularities of `X`.

The four conditions are:
* `Y` is regular;
* `π` is proper;
* the regular locus of `X` is open, and `π` is an isomorphism over it;
* the preimage of the regular locus is dense in `Y`.

The last condition stops `Y` from having a component that lies over the singular locus only. -/
structure IsResolution {X Y : Scheme.{u}} (π : Y ⟶ X) : Prop where
  regular : IsRegularScheme Y
  proper : IsProper π
  isIso_over : ∃ U : X.Opens, (U : Set X) = regularLocus X ∧ IsIso (π ∣_ U)
  dense : Dense (π.base ⁻¹' regularLocus X)


end Singularity

end

section

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/


open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity


end Singularity

end

section

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/


open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity.Fidelity


end Singularity.Fidelity

end

section

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/


open AlgebraicGeometry CategoryTheory Order Topology

universe u

namespace Singularity

/-- A field is a regular local ring. -/
lemma isRegularLocalRing_of_isField {R : Type*} [CommRing R] (h : IsField R) :
    IsRegularLocalRing R := by
  let := h.toField
  infer_instance


end Singularity

end

section

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/


open AlgebraicGeometry Order Topology

universe u

namespace Singularity

/-- The dimension of a local ring of a scheme is at most the dimension of the scheme. -/
lemma ringKrullDim_stalk_le_topologicalKrullDim {X : Scheme.{u}} (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ topologicalKrullDim X := by
  rw [ringKrullDim_stalk_eq_coheight x]
  calc (coheight x : WithBot ℕ∞)
      = coheight ((irreducibleSetEquivPoints (α := X)).symm x) := by
        rw [coheight_orderIso]
    _ ≤ topologicalKrullDim X := coheight_le_krullDim _

/-- A Noetherian local domain of dimension at most 1 that is integrally closed is a regular local ring. -/
theorem isRegularLocalRing_of_isIntegrallyClosed {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] (h : ringKrullDim R ≤ 1) :
    IsRegularLocalRing R := by
  obtain ⟨n, hn⟩ := Algebra.exists_ringKrullDim_eq_natCast R
  rw [hn] at h
  have hn1 : n ≤ 1 := by exact_mod_cast h
  interval_cases n
  · have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (by rw [hn])
    exact isRegularLocalRing_of_isField Ring.KrullDimLE.isField_of_isDomain
  · exact (Algebra.isRegularLocalRing_iff_isIntegrallyClosed (by rw [hn]; rfl)).mpr inferInstance


end Singularity

end

section

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/


open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Singularity.Curves

section Generic

variable (X : Scheme.{u}) [IsIntegral X]

/-- The morphism from the spectrum of the function field to `X`. -/
noncomputable abbrev genericHom : Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

lemma genericPoint_mem (U : X.Opens) [h : Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using h)

lemma genericHom_preimage (U : X.Opens) [Nonempty U] : genericHom X ⁻¹ᵁ U = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  have : y = IsLocalRing.closedPoint X.functionField :=
    Subsingleton.elim (α := PrimeSpectrum X.functionField) _ _
  subst this
  change X.fromSpecStalk (genericPoint X) (IsLocalRing.closedPoint _) ∈ U
  rw [Scheme.fromSpecStalk_closedPoint]
  exact genericPoint_mem X U

/-- The sections of `Spec K` over the preimage of `U` are the function field `K`. -/
noncomputable def genericIso (U : X.Opens) [Nonempty U] :
    X.functionField ≅ Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U) :=
  (Scheme.ΓSpecIso _).symm ≪≫
    (Spec X.functionField).presheaf.mapIso (eqToIso (genericHom_preimage X U)).op

lemma genericHom_app (U : X.Opens) [Nonempty U] :
    (genericHom X).app U = X.germToFunctionField U ≫ (genericIso X U).hom := by
  rw [Scheme.fromSpecStalk_app (genericPoint_mem X U)]
  simp only [genericIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
  rfl

/-- The function field and the sections of `Spec K` over the preimage of `U` are isomorphic as algebras over `Γ(X, U)`. -/
noncomputable def genericAlgEquiv (U : X.Opens) [Nonempty U] :
    letI := ((genericHom X).app U).hom.toAlgebra
    X.functionField ≃ₐ[Γ(X, U)] Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U) :=
  letI := ((genericHom X).app U).hom.toAlgebra
  AlgEquiv.ofRingEquiv (f := (genericIso X U).commRingCatIsoToRingEquiv) fun a => by
    change _ = ((genericHom X).app U).hom a
    rw [genericHom_app]
    rfl

lemma isFractionRing_genericHom (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := ((genericHom X).app U).hom.toAlgebra
    IsFractionRing Γ(X, U) Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U) :=
  letI := ((genericHom X).app U).hom.toAlgebra
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  IsLocalization.isLocalization_of_algEquiv _ (genericAlgEquiv X U)

end Generic

section Variety

variable {k : Type u} [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))

/-- The structure of a `k`-algebra on the sections of `X` over `U`. -/
noncomputable abbrev sectionAlgebra (U : X.Opens) : Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra

lemma finiteType_sectionAlgebra [LocallyOfFiniteType f] (U : X.Opens) (hU : IsAffineOpen U) :
    letI := sectionAlgebra X f U
    Algebra.FiniteType k Γ(X, U) := by
  have h := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f ‹_›
    ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have h' : (Scheme.ΓSpecIso (.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
  exact RingHom.FiniteType.comp h h'

/-- If `X` has dimension at most 1, then so has the ring of sections over each affine open. -/
lemma ringKrullDim_sections_le (h : topologicalKrullDim X ≤ 1) (U : X.Opens)
    (hU : IsAffineOpen U) : ringKrullDim Γ(X, U) ≤ 1 := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)]
  change topologicalKrullDim (Spec Γ(X, U)) ≤ 1
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
  exact (topologicalKrullDim_subspace_le X U).trans h

end Variety

lemma dimensionLEOne_of_ringKrullDim_le {R : Type*} [CommRing R] [IsDomain R]
    (h : ringKrullDim R ≤ 1) : Ring.DimensionLEOne R := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr h
  exact ⟨fun hne hp => hp.isMaximal_of_ne_bot hne⟩

section Normalization

variable {k : Type u} [Field k] (X : Scheme.{u}) [IsIntegral X] (f : X ⟶ Spec (.of k))

/-- The normalization of `X`: the relative normalization of the generic point. -/
noncomputable abbrev normalizationHom : (genericHom X).normalization ⟶ X :=
  (genericHom X).fromNormalization

lemma finite_integralClosure_sections [LocallyOfFiniteType f] (U : X.Opens) (hU : IsAffineOpen U)
    [Nonempty U] :
    letI := ((genericHom X).app U).hom.toAlgebra
    Module.Finite Γ(X, U) (integralClosure Γ(X, U) Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U)) := by
  let := ((genericHom X).app U).hom.toAlgebra
  let := sectionAlgebra X f U
  have := finiteType_sectionAlgebra X f U hU
  have := isFractionRing_genericHom X U hU
  exact Singularity.Algebra.finite_integralClosure_of_isFractionRing k Γ(X, U) _

/-- The normalization of an integral variety is a finite morphism. -/
lemma isFinite_normalizationHom [LocallyOfFiniteType f] : IsFinite (normalizationHom X) := by
  refine ⟨fun U hU => ?_⟩
  rcases isEmpty_or_nonempty U with hU0 | hU0
  · have hU' : U = ⊥ := by
      ext x
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hU0.false ⟨x, hx⟩
    subst hU'
    have : Subsingleton Γ((genericHom X).normalization, normalizationHom X ⁻¹ᵁ ⊥) :=
      inferInstanceAs (Subsingleton Γ((genericHom X).normalization, (⊥ : (genericHom X).normalization.Opens)))
    exact RingHom.Finite.of_surjective _ fun y => ⟨0, Subsingleton.elim _ _⟩
  · rw [Scheme.Hom.fromNormalization_app _ hU]
    let := ((genericHom X).app U).hom.toAlgebra
    have := finite_integralClosure_sections X f U hU
    have h' : ((genericHom X).normalizationObjIso hU).inv.hom.Finite :=
      RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
    exact RingHom.Finite.comp h' (RingHom.finite_algebraMap.mpr this)

/-- Over an affine open `V` such that `Γ(X, V)` is integrally closed, the normalization is an isomorphism. -/
lemma isIso_normalizationHom_restrict (V : X.Opens) (hV : IsAffineOpen V) [Nonempty V]
    [IsIntegrallyClosed Γ(X, V)] : IsIso (normalizationHom X ∣_ V) := by
  rw [isIso_morphismRestrict_iff_isIso_app _ hV, Scheme.Hom.fromNormalization_app _ hV]
  let := ((genericHom X).app V).hom.toAlgebra
  have := isFractionRing_genericHom X V hV
  suffices IsIso (CommRingCat.ofHom (algebraMap Γ(X, V)
      (integralClosure Γ(X, V) Γ(Spec X.functionField, genericHom X ⁻¹ᵁ V)))) from inferInstance
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b h => IsFractionRing.injective Γ(X, V) Γ(Spec X.functionField, genericHom X ⁻¹ᵁ V)
    (congrArg Subtype.val h), fun b => ?_⟩
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Γ(X, V))
    (K := Γ(Spec X.functionField, genericHom X ⁻¹ᵁ V))).mp b.2
  exact ⟨a, Subtype.ext ha⟩

end Normalization

/-- A regular local ring of dimension at most 1 is integrally closed. -/
lemma isIntegrallyClosed_of_isRegularLocalRing {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (h : ringKrullDim R ≤ 1) : IsIntegrallyClosed R := by
  have := Singularity.Algebra.isDomain_of_isRegularLocalRing R
  obtain ⟨n, hn⟩ := Singularity.Algebra.exists_ringKrullDim_eq_natCast R
  rw [hn] at h
  have hn1 : n ≤ 1 := by exact_mod_cast h
  interval_cases n
  · have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (by rw [hn])
    exact (isIntegrallyClosed_iff (FractionRing R)).mpr fun {x} _ =>
      (IsFractionRing.surjective_iff_isField.mpr Ring.KrullDimLE.isField_of_isDomain) x
  · exact (Singularity.Algebra.isRegularLocalRing_iff_isIntegrallyClosed (by rw [hn]; rfl)).mp
      inferInstance

section RegularLocus

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))

/-- A regular point of an integral curve has an affine neighbourhood with an integrally closed ring of sections. -/
lemma exists_isIntegrallyClosed_of_mem_regularLocus [LocallyOfFiniteType f]
    (hX : topologicalKrullDim X ≤ 1) {x : X} (hx : x ∈ regularLocus X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ IsIntegrallyClosed Γ(X, V) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : IsRegularLocalRing (X.presheaf.stalk x) := hx
  have : IsIntegrallyClosed (X.presheaf.stalk (⟨x, hxU⟩ : U)) :=
    isIntegrallyClosed_of_isRegularLocalRing ((ringKrullDim_stalk_le_topologicalKrullDim x).trans hX)
  let := sectionAlgebra X f U
  have := finiteType_sectionAlgebra X f U hU
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := Singularity.Algebra.finite_integralClosure_of_isFractionRing k Γ(X, U) X.functionField
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  have := functionField_isScalarTower X U ⟨x, hxU⟩
  obtain ⟨s, hs, hsK⟩ := Singularity.Algebra.exists_smul_mem_of_isIntegrallyClosed_localization
    (K := X.functionField) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal (X.presheaf.stalk (⟨x, hxU⟩ : U))
  have hxV : x ∈ X.basicOpen s := by
    have h : hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
    rw [← h]
    change hU.primeIdealOf ⟨x, hxU⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen s
    rw [hU.fromSpec_preimage_basicOpen]
    exact hs
  have : Nonempty (X.basicOpen s) := ⟨⟨x, hxV⟩⟩
  have := hU.isLocalization_basicOpen s
  have := functionField_isFractionRing_of_isAffineOpen X _ (hU.basicOpen s)
  have : IsScalarTower Γ(X, U) Γ(X, X.basicOpen s) X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp]
    congr 1
    exact (X.presheaf.germ_res _ _ _).symm
  exact ⟨_, hU.basicOpen s, hxV,
    Singularity.Algebra.isIntegrallyClosed_of_isLocalization_away s hsK _⟩

/-- A point with an affine neighbourhood whose ring of sections is integrally closed is a regular point. -/
lemma mem_regularLocus_of_isIntegrallyClosed [LocallyOfFiniteType f]
    (hX : topologicalKrullDim X ≤ 1) {V : X.Opens} (hV : IsAffineOpen V)
    [IsIntegrallyClosed Γ(X, V)] {x : X} (hxV : x ∈ V) : x ∈ regularLocus X := by
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have := LocallyOfFiniteType.isLocallyNoetherian f
  let := X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  have : IsIntegrallyClosed (X.presheaf.stalk (⟨x, hxV⟩ : V)) :=
    isIntegrallyClosed_of_isLocalization (R := Γ(X, V)) (S := X.presheaf.stalk (⟨x, hxV⟩ : V))
      (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors _)
  exact isRegularLocalRing_of_isIntegrallyClosed
    ((ringKrullDim_stalk_le_topologicalKrullDim x).trans hX)

end RegularLocus

section Resolution

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))

variable (X) in
/-- The affine opens of `X` that are nonempty and have an integrally closed ring of sections. -/
def NormalOpen : Type u :=
  {V : X.Opens // IsAffineOpen V ∧ Nonempty V ∧ IsIntegrallyClosed Γ(X, V)}

variable (X) in
/-- The union of the nonempty affine opens with an integrally closed ring of sections. -/
noncomputable def normalLocus : X.Opens :=
  ⨆ V : NormalOpen X, V.1

/-- For an integral curve, the open set `normalLocus X` is the regular locus. -/
lemma coe_normalLocus [LocallyOfFiniteType f] (hX : topologicalKrullDim X ≤ 1) :
    (normalLocus X : Set X) = regularLocus X := by
  ext x
  change x ∈ normalLocus X ↔ _
  rw [normalLocus, Opens.mem_iSup]
  constructor
  · rintro ⟨⟨V, hV, _, _⟩, hxV⟩
    exact mem_regularLocus_of_isIntegrallyClosed f hX hV hxV
  · intro hx
    obtain ⟨V, hV, hxV, hVc⟩ := exists_isIntegrallyClosed_of_mem_regularLocus f hX hx
    exact ⟨⟨V, hV, ⟨⟨x, hxV⟩⟩, hVc⟩, hxV⟩

variable (X) in
/-- The normalization is an isomorphism over `normalLocus X`. -/
lemma isIso_normalizationHom_restrict_normalLocus :
    IsIso (normalizationHom X ∣_ normalLocus X) := by
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x => ?_
  obtain ⟨⟨V, hV, hVne, hVc⟩, hxV⟩ := Opens.mem_iSup.mp x.2
  have hVW : V ≤ normalLocus X :=
    le_iSup (fun V : NormalOpen X => V.1) ⟨V, hV, hVne, hVc⟩
  refine ⟨(normalLocus X).ι ⁻¹ᵁ V, hxV, ?_⟩
  rw [(MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict _ _ _ ≪≫ morphismRestrictEq _ ?_)]
  · exact isIso_normalizationHom_restrict X V hV
  · rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hVW]

/-- The normalization of an integral curve is regular. -/
lemma isRegularScheme_normalization [LocallyOfFiniteType f] (hX : topologicalKrullDim X ≤ 1) :
    IsRegularScheme (genericHom X).normalization := fun y => by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (normalizationHom X y)) isOpen_univ
  have : Nonempty U := ⟨⟨_, hyU⟩⟩
  let := ((genericHom X).app U).hom.toAlgebra
  let := sectionAlgebra X f U
  have := finiteType_sectionAlgebra X f U hU
  have := isFractionRing_genericHom X U hU
  have := dimensionLEOne_of_ringKrullDim_le (ringKrullDim_sections_le X hX U hU)
  have hD := isDedekindDomain_integralClosure k Γ(X, U)
  let e : FractionRing Γ(X, U) ≃ₐ[Γ(X, U)] Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U) :=
    IsLocalization.algEquiv (nonZeroDivisors _) _ _
  have : IsRegularRing (integralClosure Γ(X, U) Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U)) :=
    IsRegularRing.of_ringEquiv e.mapIntegralClosure.toRingEquiv
  have hV : IsAffineOpen (normalizationHom X ⁻¹ᵁ U) := hU.preimage _
  have : IsRegularRing Γ((genericHom X).normalization, normalizationHom X ⁻¹ᵁ U) :=
    IsRegularRing.of_ringEquiv
      ((genericHom X).normalizationObjIso hU).commRingCatIsoToRingEquiv.symm
  let := ((genericHom X).normalization).presheaf.algebra_section_stalk
    (U := normalizationHom X ⁻¹ᵁ U) ⟨y, hyU⟩
  have := hV.isLocalization_stalk ⟨y, hyU⟩
  let P := (hV.primeIdealOf ⟨y, hyU⟩).asIdeal
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) _).toRingEquiv

/-- The normalization of an integral curve over a field is a resolution of singularities. -/
theorem isResolution_normalizationHom [LocallyOfFiniteType f] (hX : topologicalKrullDim X ≤ 1) :
    IsResolution (normalizationHom X) where
  regular := isRegularScheme_normalization f hX
  proper := by
    have := isFinite_normalizationHom X f
    infer_instance
  isIso_over := ⟨normalLocus X, coe_normalLocus f hX, isIso_normalizationHom_restrict_normalLocus X⟩
  dense := by
    rw [← coe_normalLocus f hX]
    refine ((normalLocus X).2.preimage (normalizationHom X).continuous).dense ?_
    refine ⟨(genericHom X).toNormalization (IsLocalRing.closedPoint X.functionField), ?_⟩
    have h : normalizationHom X ((genericHom X).toNormalization
        (IsLocalRing.closedPoint X.functionField)) = genericPoint X := by
      change ((genericHom X).toNormalization ≫ (genericHom X).fromNormalization) _ = _
      rw [Scheme.Hom.toNormalization_fromNormalization]
      exact Scheme.fromSpecStalk_closedPoint
    change normalizationHom X _ ∈ (normalLocus X : Set X)
    rw [h, coe_normalLocus f hX]
    exact isRegularLocalRing_of_isField (Field.toIsField X.functionField)

end Resolution

end Singularity.Curves

end

section

open AlgebraicGeometry CategoryTheory

namespace Resolution

universe u

/-- An integral variety over a perfect field admits a smooth resolution in
dimension at most one. A finite normalization supplies the regular model. -/
theorem curveModel (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    [IsIntegral X] (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    (hdim : topologicalKrullDim X ≤ 1) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
      IsIntegral Y ∧ IsProper π ∧ Smooth (π ≫ sX) ∧ Scheme.BirationalOver π (𝟙 X) := by
  let π := Singularity.Curves.normalizationHom X
  have h : Singularity.IsResolution π :=
    Singularity.Curves.isResolution_normalizationHom sX hdim
  obtain ⟨U, hU, iso⟩ := h.isIso_over
  have reg : IsRegular _ := ⟨h.regular⟩
  have prop : IsProper π := h.proper
  have hdense : Dense (U : Set X) := by
    apply U.isOpen.dense
    refine ⟨genericPoint X, ?_⟩
    rw [hU]
    exact Singularity.isRegularLocalRing_of_isField (Field.toIsField X.functionField)
  refine ⟨_, π, of_regular_model k sX π U hdense ?_⟩
  simpa only [hU] using h.dense

end Resolution

end

open AlgebraicGeometry CategoryTheory

universe u

/-- The resolution target for integral curves over any perfect field. -/
theorem Resolution.hasResolution_dim_le_one (k : Type u) [Field k] [PerfectField k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX]
    (hdim : topologicalKrullDim X ≤ 1) : Scheme.HasResolution sX :=
  Resolution.curveModel k sX hdim

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Singularity.Curves

namespace Resolution


/-- The pullback of a morphism which is an isomorphism over `U` is an
isomorphism over the inverse image of `U`. -/
theorem pullback_iso_over {S X Y : Scheme.{u}} (q : X ⟶ S) (π : Y ⟶ S) (U : S.Opens)
    [IsIso (π ∣_ U)] : IsIso (pullback.fst q π ∣_ q ⁻¹ᵁ U) := by
  have hw : (pullback.fst q π) ⁻¹ᵁ (q ⁻¹ᵁ U) = (pullback.snd q π) ⁻¹ᵁ (π ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
  have hs := Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback q π)
    (US := U) (UT := π ⁻¹ᵁ U) (UX := q ⁻¹ᵁ U) le_rfl le_rfl
    (UY := (pullback.fst q π) ⁻¹ᵁ (q ⁻¹ᵁ U)) (inf_eq_left.mpr hw.le).symm
  simp only [Scheme.Hom.resLE_eq_morphismRestrict] at hs
  exact hs.isIso_fst_of_isIso

/-- A proper regular model which is an isomorphism over dense opens stays a
resolution after smooth base change by an integral variety. -/
theorem smooth_pullback_model {k : Type u} [Field k] [PerfectField k] {C X Y : Scheme.{u}}
    (s : C ⟶ Spec (.of k)) [LocallyOfFiniteType s] (π : Y ⟶ C) [IsProper π] [IsRegular Y]
    (q : X ⟶ C) [Smooth q] [IsIntegral X] (U : C.Opens) (hU : Dense (U : Set C))
    (hV : Dense (π ⁻¹' (U : Set C))) [IsIso (π ∣_ U)] :
    IsIntegral (pullback q π) ∧ IsProper (pullback.fst q π) ∧
      Smooth (pullback.fst q π ≫ q ≫ s) ∧ Scheme.BirationalOver (pullback.fst q π) (𝟙 X) := by
  let p := pullback.fst q π
  let r := pullback.snd q π
  have := (Scheme.smooth_iff_isRegular (π ≫ s)).mpr (inferInstance : IsRegular Y)
  have hs : Smooth (p ≫ q ≫ s) := by
    rw [← Category.assoc, show (p ≫ q) = (r ≫ π) from pullback.condition, Category.assoc]
    infer_instance
  have := (Scheme.smooth_iff_isRegular (p ≫ q ≫ s)).mp hs
  have := pullback_iso_over q π U
  apply of_regular_model k (q ≫ s) p (q ⁻¹ᵁ U) (hU.preimage q.isOpenMap)
  have he : p ⁻¹ᵁ (q ⁻¹ᵁ U) = r ⁻¹ᵁ (π ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, show (p ≫ q) = (r ≫ π) from pullback.condition,
      Scheme.Hom.comp_preimage]
  change Dense (↑(p ⁻¹ᵁ (q ⁻¹ᵁ U)) : Set ↥(pullback q π : Scheme))
  rw [he]
  exact hV.preimage r.isOpenMap

/-- An integral variety smooth over a possibly singular integral curve admits
resolution in every characteristic, with no bound on its own dimension. -/
theorem model_smooth_over_curve {k : Type u} [Field k] [PerfectField k] {C X : Scheme.{u}}
    (s : C ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsIntegral C]
    (dim : topologicalKrullDim C ≤ 1) (q : X ⟶ C) [Smooth q] [IsIntegral X] :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ X), IsIntegral Y ∧ IsProper g ∧ Smooth (g ≫ q ≫ s) ∧
      Scheme.BirationalOver g (𝟙 X) := by
  let π := normalizationHom C
  have h := isResolution_normalizationHom s dim
  obtain ⟨U, hU, iso⟩ := h.isIso_over
  have reg : IsRegular _ := ⟨h.regular⟩
  have prop : IsProper π := h.proper
  have hd : Dense (U : Set C) := by
    apply U.isOpen.dense
    refine ⟨genericPoint C, ?_⟩
    rw [hU]
    exact Singularity.isRegularLocalRing_of_isField (Field.toIsField C.functionField)
  refine ⟨_, pullback.fst q π, smooth_pullback_model s π q U hd ?_⟩
  simpa only [hU] using h.dense

end Resolution

end

/-- The upstream resolution predicate for an integral variety smooth over a curve. -/
theorem Resolution.hasResolution_smooth_over_curve {k : Type u} [Field k] [PerfectField k]
    {C X : Scheme.{u}} (s : C ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsIntegral C]
    (dim : topologicalKrullDim C ≤ 1) (q : X ⟶ C) [Smooth q] [IsIntegral X] :
    Scheme.HasResolution (q ≫ s) :=
  Resolution.model_smooth_over_curve s dim q

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Resolution

theorem hasResolution_smooth_pullback {k : Type u} [Field k] [PerfectField k] {C X : Scheme.{u}}
    (s : C ⟶ Spec (.of k)) (q : X ⟶ C) [Smooth q] [IsIntegral X]
    (h : Scheme.HasResolution s) : Scheme.HasResolution (q ≫ s) := by
  obtain ⟨Y, π, hY, hprop, hsmooth, e, he⟩ := h
  let p := pullback.fst q π
  let r := pullback.snd q π
  have hs : Smooth (p ≫ q ≫ s) := by
    rw [← Category.assoc, show (p ≫ q) = (r ≫ π) from pullback.condition, Category.assoc]
    infer_instance
  let V := r ⁻¹ᵁ e.source
  let j := V.ι ≫ p
  have hv : Dense (V : Set (pullback q π : Scheme)) := e.dense_source.preimage r.isOpenMap
  have : IsDominant V.ι := ⟨by simpa only [DenseRange, Scheme.Opens.range_ι] using hv⟩
  have heq : (e.source.ι ≫ π) = (e.iso.hom ≫ e.target.ι) := by
    simpa only [Scheme.PartialIso.IsOver, Category.comp_id] using Eq.symm he
  have : IsOpenImmersion (e.source.ι ≫ π) := by rw [heq]; infer_instance
  have hb : IsPullback (r ∣_ e.source) j (e.source.ι ≫ π) q :=
    (isPullback_morphismRestrict r e.source).paste_vert (IsPullback.of_hasPullback q π).flip
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hb ‹_›
  have hr : Set.range (e.source.ι ≫ π) = (e.target : Set C) := by
    rw [heq]
    change Set.range (e.target.ι ∘ e.iso.hom) = _
    rw [Set.range_comp, (e.iso.hom).surjective.range_eq,
      Set.image_univ, Scheme.Opens.range_ι]
  have hj : IsDominant j := by
    rw [isDominant_iff, DenseRange]
    have hrange := Scheme.image_preimage_eq_of_isPullback hb Set.univ
    rw [Set.preimage_univ, Set.image_univ, Set.image_univ, hr] at hrange
    rw [hrange]
    exact e.dense_target.preimage q.isOpenMap
  have : Nonempty V.toScheme := j.denseRange.nonempty
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion j
  have : IrreducibleSpace (V : Set (pullback q π : Scheme)) :=
    inferInstanceAs (IrreducibleSpace V.toScheme)
  have : IrreducibleSpace (pullback q π : Scheme) := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set (pullback q π : Scheme))
    rw [← hv.closure_eq]
    exact (IsIrreducible.of_subtype (s := (V : Set (pullback q π : Scheme)))).closure)
  have hreg := (Scheme.smooth_iff_isRegular (p ≫ q ≫ s)).mp hs
  have : IsReduced (pullback q π : Scheme) := by
    apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro x
    have : IsRegularLocalRing ((pullback q π : Scheme).presheaf.stalk x) := hreg.isRegularAt x
    infer_instance
  exact ⟨_, p, isIntegral_of_irreducibleSpace_of_isReduced _, inferInstance, hs,
    (V.ι.birationalOver p j rfl).symm.trans (j.birationalOver (𝟙 X) j (Category.comp_id j))⟩
end Resolution

end
