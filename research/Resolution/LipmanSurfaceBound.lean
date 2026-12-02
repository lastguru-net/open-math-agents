import FormalConjectures.Wikipedia.ResolutionOfSingularities

/-! Reduced curves on normal local surfaces and the reduction to the reduced case of Stacks 0AXJ. -/

/- The affine domain normalization proof below is adapted from tamnd/singularity-lean at commit 3c7e33e5a727e311d688db5f81cd597d1ace4754 (Apache-2.0). -/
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

section LipmanLength
/- A bound for the module lengths occurring in the separable transfer of rational
singularities. The input is a factorization of scalar multiplication through another module. -/
open CategoryTheory Module
namespace Resolution.Lipman
universe u v w
variable {A : Type u} [CommRing A]

theorem length_le_of_scalar_factorization {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) (g : N →ₗ[A] M) (d : A)
    (h : g.comp f = d • LinearMap.id) :
    Module.length A M ≤ Module.length A (Submodule.torsionBy A M d) + Module.length A N := by
  have hk : f.ker ≤ Submodule.torsionBy A M d := by
    intro x hx
    change d • x = 0
    change f x = 0 at hx
    simpa [LinearMap.comp_apply, hx] using (LinearMap.congr_fun h x).symm
  have hlen := Module.length_eq_add_of_exact f.rangeRestrict.ker.subtype f.rangeRestrict
    (Submodule.subtype_injective _) f.surjective_rangeRestrict f.rangeRestrict.exact_subtype_ker_map
  rw [LinearMap.ker_rangeRestrict] at hlen
  rw [hlen]
  exact add_le_add (Module.length_le_of_injective (Submodule.inclusion hk)
    (Submodule.inclusion_injective hk)) (Module.length_le_of_injective f.range.subtype
    (Submodule.subtype_injective _))

/-- The factorization and length bound hold after any A-linear functor, so they apply
to the induced maps once a cohomology functor with coefficients in A-modules is given. -/
theorem functor_length_le_of_scalar_factorization {C : Type*} [Category C] [Preadditive C]
    [Linear A C] (H : C ⥤ ModuleCat.{v} A) [H.Linear A]
    {M N : C} (f : M ⟶ N) (g : N ⟶ M) (d : A) (h : (f ≫ g) = d • 𝟙 M) :
    Module.length A (H.obj M) ≤ Module.length A (Submodule.torsionBy A (H.obj M) d) +
      Module.length A (H.obj N) := by
  apply length_le_of_scalar_factorization (H.map f).hom (H.map g).hom d
  change ((H.map f ≫ H.map g) : H.obj M ⟶ H.obj M).hom = _
  rw [← H.map_comp, h, H.map_smul, H.map_id]
  rfl

end Resolution.Lipman
end LipmanLength

/- The length estimate of Stacks 0AXL on actual Ext modules. Applying the estimate to a
constant coefficient sheaf in the first variable gives the cohomology bound in every degree. -/
noncomputable section LipmanCohomology
open CategoryTheory CategoryTheory.Abelian
namespace Resolution.Lipman
universe w v u
variable (A : Type*) [CommRing A] {C : Type u} [Category.{v} C] [Abelian C] [Linear A C]
  [HasExt.{w} C]

theorem ext_length_le_trace (P M N : C) (k : ℕ) {ι : Type*} [Fintype ι]
    (f : ι → (M ⟶ N)) (g : ι → (N ⟶ M)) (d : A) (h : ∑ i, (f i ≫ g i) = d • 𝟙 M) :
    Module.length A (Ext.{w} P M k) ≤ Module.length A (Submodule.torsionBy A (Ext.{w} P M k) d) +
      Fintype.card ι • Module.length A (Ext.{w} P N k) := by
  let F : Ext P M k →ₗ[A] (ι → Ext P N k) :=
    LinearMap.pi fun i => (Ext.mk₀ (f i)).postcompOfLinear A P (add_zero k)
  let G : (ι → Ext P N k) →ₗ[A] Ext P M k :=
    ∑ i, ((Ext.mk₀ (g i)).postcompOfLinear A P (add_zero k)).comp (LinearMap.proj i)
  have he : G.comp F = d • LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (∑ i, ((Ext.mk₀ (g i)).postcompOfLinear A P (add_zero k)).comp (LinearMap.proj i)) (F x) = d • x
    rw [LinearMap.sum_apply]
    change (∑ i, (x.comp (Ext.mk₀ (f i)) (add_zero k)).comp (Ext.mk₀ (g i)) (add_zero k)) = _
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    rw [← Ext.comp_sum, ← Ext.mk₀_sum, h, ← Ext.smul_eq_comp_mk₀]
  simpa only [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ] using
    length_le_of_scalar_factorization F G d he

/-- The estimate for the cohomology of sheaves of A-modules computed by Ext from
the constant sheaf A. -/
theorem sheaf_cohomology_length_le_trace (A : Type v) [CommRing A] {D : Type*} [Category.{v} D]
    (J : GrothendieckTopology D) [HasSheafify J (ModuleCat.{v} A)]
    [HasExt.{w} (Sheaf J (ModuleCat.{v} A))]
    (M N : Sheaf J (ModuleCat.{v} A)) (k : ℕ) {ι : Type*} [Fintype ι]
    (f : ι → (M ⟶ N)) (g : ι → (N ⟶ M)) (d : A) (h : ∑ i, (f i ≫ g i) = d • 𝟙 M) :
    let P := (constantSheaf J _).obj (ModuleCat.of A A)
    Module.length A (Ext.{w} P M k) ≤ Module.length A (Submodule.torsionBy A (Ext.{w} P M k) d) +
      Fintype.card ι • Module.length A (Ext.{w} P N k) :=
  ext_length_le_trace A _ M N k f g d h
end Resolution.Lipman
end LipmanCohomology

/- A sheaf of rings with coefficients in a fixed base ring, viewed as a sheaf of modules. -/
noncomputable section LipmanCoefficients
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
namespace Resolution.Lipman
universe u

variable {A : Type u} [CommRing A] {X : TopCat.{u}} (R : X.Sheaf CommRingCat.{u})
abbrev Coefficients (A : Type u) [CommRing A] {X : TopCat.{u}} (R : X.Sheaf CommRingCat.{u}) :=
  (Functor.const (Opens X)ᵒᵖ).obj (CommRingCat.of A) ⟶ R.obj

variable (c : Coefficients A R)

abbrev sectionsAlgebra (U : (Opens X)ᵒᵖ) : Algebra A (R.obj.obj U) :=
  (show A →+* R.obj.obj U from (c.app U).hom).toAlgebra

abbrev sectionsModule (U : (Opens X)ᵒᵖ) : ModuleCat.{u} A :=
  letI := sectionsAlgebra R c U
  ModuleCat.of A (R.obj.obj U)

def moduleRestriction {U V : (Opens X)ᵒᵖ} (j : U ⟶ V) :
    sectionsModule R c U ⟶ sectionsModule R c V := by
  letI := sectionsAlgebra R c U
  letI := sectionsAlgebra R c V
  exact ModuleCat.ofHom
   { toFun := R.obj.map j
     map_add' := map_add _
     map_smul' := fun a x => by
      change R.obj.map j (c.app U a * x) = c.app V a * R.obj.map j x
      rw [map_mul]
      exact congrArg (· * R.obj.map j x) (ConcreteCategory.congr_hom (c.naturality j).symm a) }

def modulePresheaf : X.Presheaf (ModuleCat.{u} A) where
  obj := sectionsModule R c
  map := moduleRestriction R c
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (R.obj.map_id U) x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (R.obj.map_comp f g) x

def coefficientSheaf : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} A) where
  obj := modulePresheaf R c
  property := (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat A)) _).mpr
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).mp R.property)

variable {S : X.Sheaf CommRingCat.{u}} (e : Coefficients A S)

/-- An additive map on sections, commuting with restrictions and base scalars,
lifts to a morphism of sheaves of A-modules. -/
def coefficientMap (m : ∀ U, R.obj.obj U →+ S.obj.obj U)
    (res : ∀ {U V} (j : U ⟶ V) x, m V (R.obj.map j x) = S.obj.map j (m U x))
    (lin : ∀ U (a : A) x, m U (c.app U a * x) = e.app U a * m U x) :
    coefficientSheaf R c ⟶ coefficientSheaf S e where
  hom :=
    { app U := by
        letI := sectionsAlgebra R c U
        letI := sectionsAlgebra S e U
        exact ModuleCat.ofHom { toAddHom := m U, map_smul' := lin U }
      naturality {U V} j := by ext x; exact res j x }

/-- The coefficients coming from a map to the global sections. -/
def globalCoefficient (X : Scheme.{u}) (a : A →+* Γ(X,⊤)) :
    Coefficients A X.sheaf where
  app U := CommRingCat.ofHom a ≫ X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
  naturality {U V} j := by
    ext x
    exact ConcreteCategory.congr_hom
      (X.presheaf.map_comp (homOfLE (show U.unop ≤ ⊤ from le_top)).op j) (a x)

end Resolution.Lipman
end LipmanCoefficients

/- Regularity of the generic trace for finite dominant morphisms of integral schemes. -/
noncomputable section LipmanSheafTrace
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
namespace Resolution.Lipman
universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
variable (f : Y ⟶ X) [IsDominant f]

theorem image_generic : f (genericPoint Y) = genericPoint X := by
  symm
  apply (genericPoint_spec X).eq
  have h := (genericPoint_spec Y).image f.continuous
  simpa only [Set.image_univ, f.denseRange.closure_range] using h

/-- Pullback of rational functions by a dominant morphism. -/
def rationalPullback : X.functionField ⟶ Y.functionField :=
  X.presheaf.stalkSpecializes (show f (genericPoint Y) ⤳ genericPoint X by rw [image_generic]) ≫ f.stalkMap _

theorem preimage_nonempty (U : X.Opens) [Nonempty U] : Nonempty (f ⁻¹ᵁ U) := by
  have h : genericPoint X ∈ U := (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr
    (by simpa using (inferInstance : Nonempty U))
  refine ⟨⟨genericPoint Y, ?_⟩⟩
  change f (genericPoint Y) ∈ U
  rwa [image_generic]

theorem rationalPullback_germ (U : X.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] :
    (X.germToFunctionField U ≫ rationalPullback f) = (f.app U ≫ Y.germToFunctionField _) := by
  unfold rationalPullback Scheme.germToFunctionField
  rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes]
  exact f.germ_stalkMap _ _ _

omit [IsIntegral Y] in
theorem affine_sections_normal (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] : IsIntegrallyClosed Γ(X, U) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  let y : PrimeSpectrum Γ(X, U) := ⟨p, hp.isPrime⟩
  let x := hU.fromSpec y
  have hx : x ∈ U := by
    change x ∈ (U : Set X)
    rw [← hU.range_fromSpec]
    exact ⟨y, rfl⟩
  letI := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p := hU.isLocalization_stalk' y hx
  have := normal x
  exact IsIntegrallyClosed.of_equiv (IsLocalization.algEquiv p.primeCompl
    (X.presheaf.stalk x) (Localization.AtPrime p)).toRingEquiv

section Trace
variable [Algebra X.functionField Y.functionField] [FiniteDimensional X.functionField Y.functionField]
  (compatible : algebraMap X.functionField Y.functionField = (rationalPullback f).hom)
  [IsFinite f] (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))

include compatible normal in
/-- The generic field trace of a regular function above a nonempty affine open is regular
on the base open. -/
theorem trace_regular_on_affine (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    [Nonempty (f ⁻¹ᵁ U)] (z : Γ(Y, f ⁻¹ᵁ U)) :
    ∃ a : Γ(X, U), X.germToFunctionField U a =
      Algebra.trace X.functionField Y.functionField (Y.germToFunctionField _ z) := by
  let A := Γ(X, U)
  let B := Γ(Y, f ⁻¹ᵁ U)
  letI : Algebra A B := (f.app U).hom.toAlgebra
  letI : Algebra A Y.functionField := ((algebraMap X.functionField Y.functionField).comp
    (algebraMap A X.functionField)).toAlgebra
  have : IsScalarTower A X.functionField Y.functionField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B Y.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change algebraMap X.functionField Y.functionField (X.germToFunctionField U x) =
      Y.germToFunctionField _ (f.app U x)
    rw [compatible]
    exact ConcreteCategory.congr_hom (rationalPullback_germ f U) x
  have : Module.Finite A B := f.finite_app U hU
  have hz : IsIntegral A (algebraMap B Y.functionField z) :=
    (Algebra.IsIntegral.isIntegral (R := A) z).algebraMap
  have : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsIntegrallyClosed A := affine_sections_normal normal U hU
  exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace hz)

end Trace

end Resolution.Lipman
end LipmanSheafTrace

/- The field trace on a finite dominant map extends to the additive structure sheaves. -/
noncomputable section LipmanTraceGluing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
namespace Resolution.Lipman
universe u

abbrev additiveStructure (X : Scheme.{u}) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (sheafCompose _ (forget₂ RingCat.{u} AddCommGrpCat.{u})).obj X.ringCatSheaf

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
variable (f : Y ⟶ X) [IsDominant f] [IsFinite f]
  [Algebra X.functionField Y.functionField] [FiniteDimensional X.functionField Y.functionField]
  (compatible : algebraMap X.functionField Y.functionField = (rationalPullback f).hom)
  (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))

private def affineValue (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (z : Γ(Y, f ⁻¹ᵁ U)) : Γ(X,U) :=
  have := preimage_nonempty f U
  (trace_regular_on_affine f compatible normal U hU z).choose

private theorem affineValue_spec (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    [Nonempty (f ⁻¹ᵁ U)] (z : Γ(Y, f ⁻¹ᵁ U)) :
    X.germToFunctionField U (affineValue f compatible normal U hU z) =
      Algebra.trace X.functionField Y.functionField (Y.germToFunctionField _ z) :=
  (trace_regular_on_affine f compatible normal U hU z).choose_spec

private def affineTrace (U : X.Opens) (hU : IsAffineOpen U) : Γ(Y, f ⁻¹ᵁ U) →+ Γ(X,U) := by
  classical
  by_cases hu : Nonempty U
  · have := preimage_nonempty f U
    refine ⟨⟨affineValue f compatible normal U hU, ?_⟩, ?_⟩
    · apply X.germToFunctionField_injective U
      rw [affineValue_spec, map_zero, map_zero, map_zero]
    · intro a b
      apply X.germToFunctionField_injective U
      rw [map_add, affineValue_spec, affineValue_spec, affineValue_spec, map_add, map_add]
  · exact 0

private theorem affineTrace_spec (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    [Nonempty (f ⁻¹ᵁ U)] (z : Γ(Y, f ⁻¹ᵁ U)) :
    X.germToFunctionField U (affineTrace f compatible normal U hU z) =
      Algebra.trace X.functionField Y.functionField (Y.germToFunctionField _ z) := by
  simp only [affineTrace, dif_pos (inferInstance : Nonempty U), AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact affineValue_spec _ _ _ _ _ _

private theorem germ_restriction {S : Scheme.{u}} [IsIntegral S] {U V : S.Opens}
    [Nonempty U] [Nonempty V] (j : V ⟶ U) (x : Γ(S,U)) :
    S.germToFunctionField V (S.presheaf.map j.op x) = S.germToFunctionField U x :=
  ConcreteCategory.congr_hom (S.presheaf.germ_res j _ _) x

private theorem affineTrace_res {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (j : V ⟶ U) (x : Γ(Y,f ⁻¹ᵁ U)) :
    X.presheaf.map j.op (affineTrace f compatible normal U hU x) =
      affineTrace f compatible normal V hV (Y.presheaf.map ((Opens.map f.base).map j).op x) := by
  classical
  by_cases hv : Nonempty V
  · have : Nonempty U := hv.map fun z => ⟨z.val, j.le z.2⟩
    have := preimage_nonempty f V
    have := preimage_nonempty f U
    apply X.germToFunctionField_injective V
    rw [germ_restriction, affineTrace_spec, affineTrace_spec, germ_restriction]
  · have h : V = ⊥ := by ext x; exact ⟨fun hx => (hv ⟨⟨x,hx⟩⟩).elim, False.elim⟩
    subst V
    exact Subsingleton.elim _ _

abbrev pushAdd (f : Y ⟶ X) : TopCat.Presheaf AddCommGrpCat.{u} X :=
  (Opens.map f.base).op ⋙ (additiveStructure Y).obj

private theorem affineBasis (X : Scheme.{u}) :
    Opens.IsBasis (Set.range (Subtype.val : X.affineOpens → X.Opens)) := by
  simpa only [Subtype.range_coe] using X.isBasis_affineOpens

private def affineTraceHom :
    (inducedFunctor (Subtype.val : X.affineOpens → X.Opens)).op ⋙ pushAdd f ⟶
      (inducedFunctor (Subtype.val : X.affineOpens → X.Opens)).op ⋙ (additiveStructure X).obj where
  app U := AddCommGrpCat.ofHom (affineTrace f compatible normal U.unop.1 U.unop.2)
  naturality {U V} j := by
    ext x
    exact (affineTrace_res f compatible normal U.unop.2 V.unop.2 j.unop.hom x).symm

/-- The extension of the generic field trace to sections over every open set. -/
def sheafTrace : pushAdd f ⟶ (additiveStructure X).obj :=
  TopCat.Sheaf.restrictHomEquivHom _ _ (affineBasis X) (affineTraceHom f compatible normal)

theorem sheafTrace_affine (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    [Nonempty (f ⁻¹ᵁ U)] (x : Γ(Y, f ⁻¹ᵁ U)) :
    X.germToFunctionField U ((sheafTrace f compatible normal).app (op U) x) =
      Algebra.trace X.functionField Y.functionField (Y.germToFunctionField _ x) := by
  have heq := TopCat.Sheaf.extend_hom_app (pushAdd f) (additiveStructure X) (affineBasis X)
    (affineTraceHom f compatible normal) (⟨U,hU⟩ : X.affineOpens)
  change X.germToFunctionField U ((sheafTrace f compatible normal).app (op U) x) = _
  rw [show (sheafTrace f compatible normal).app (op U) = _ from heq]
  exact affineTrace_spec _ _ _ _ _ _


/-- The component of the sheaf trace with its section rings displayed. -/
def traceApp (U : X.Opens) : Γ(Y, f ⁻¹ᵁ U) →+ Γ(X,U) :=
  ((sheafTrace f compatible normal).app (op U)).hom

/-- On every nonempty open the trace is characterized by its value at the generic point. -/
theorem sheafTrace_germ (U : X.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)]
    (x : Γ(Y, f ⁻¹ᵁ U)) :
    X.germToFunctionField U (traceApp f compatible normal U x) =
      Algebra.trace X.functionField Y.functionField (Y.germToFunctionField _ x) := by
  obtain ⟨z⟩ := ‹Nonempty U›
  obtain ⟨V, hV, hz, hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens z.2
  have : Nonempty V := ⟨⟨z.val, hz⟩⟩
  have := preimage_nonempty f V
  let j : V ⟶ U := homOfLE hVU
  have hj : traceApp f compatible normal V
      (Y.presheaf.map ((Opens.map f.base).map j).op x) =
      X.presheaf.map j.op (traceApp f compatible normal U x) :=
    ConcreteCategory.congr_hom ((sheafTrace f compatible normal).naturality j.op) x
  calc
    _ = X.germToFunctionField V (X.presheaf.map j.op (traceApp f compatible normal U x)) :=
      (germ_restriction j _).symm
    _ = X.germToFunctionField V (traceApp f compatible normal V
        (Y.presheaf.map ((Opens.map f.base).map j).op x)) := congrArg _ hj.symm
    _ = _ := (sheafTrace_affine f compatible normal V hV _).trans
      (congrArg _ (germ_restriction ((Opens.map f.base).map j) x))

/-- The extension is linear over the structure sheaf, on arbitrary opens. -/
theorem sheafTrace_mul (U : X.Opens) (a : Γ(X,U)) (x : Γ(Y, f ⁻¹ᵁ U)) :
    traceApp f compatible normal U (f.app U a * x) =
      a * traceApp f compatible normal U x := by
  classical
  by_cases hu : Nonempty U
  · have := preimage_nonempty f U
    apply X.germToFunctionField_injective U
    rw [sheafTrace_germ, map_mul (X.germToFunctionField U).hom, sheafTrace_germ, map_mul (Y.germToFunctionField _).hom]
    have ha := ConcreteCategory.congr_hom (rationalPullback_germ f U) a
    change (rationalPullback f).hom (X.germToFunctionField U a) =
      Y.germToFunctionField _ (f.app U a) at ha
    rw [← ha, ← compatible, ← Algebra.smul_def, map_smul, smul_eq_mul]
  · have h : U = ⊥ := by ext x; exact ⟨fun hx => (hu ⟨⟨x,hx⟩⟩).elim, False.elim⟩
    subst U
    exact Subsingleton.elim _ _

end Resolution.Lipman
end LipmanTraceGluing

/- Trace and multiplication as morphisms of coefficient sheaves. -/
noncomputable section LipmanModuleTrace
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace Opposite
namespace Resolution.Lipman
universe u w
variable {A : Type u} [CommRing A] {X Y : Scheme.{u}}

def restrictTop (S : Scheme.{u}) (U : S.Opens) : Γ(S,⊤) →+* Γ(S,U) :=
  (S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom

theorem restrictTop_res (S : Scheme.{u}) {U V : S.Opens} (j : V ⟶ U) (x : Γ(S,⊤)) :
    restrictTop S V x = S.presheaf.map j.op (restrictTop S U x) :=
  ConcreteCategory.congr_hom (S.presheaf.map_comp (homOfLE (show U ≤ ⊤ from le_top)).op j.op) x

theorem nonemptyTop (S : Scheme.{u}) [IsIntegral S] : Nonempty (⊤ : S.Opens) :=
  ⟨⟨genericPoint S, trivial⟩⟩

attribute [local instance] nonemptyTop

theorem multiply_res (S : Scheme.{u}) {U V : S.Opens} (j : V ⟶ U)
    (b : Γ(S,⊤)) (x : Γ(S,U)) :
    S.presheaf.map j.op x * restrictTop S V b = S.presheaf.map j.op (x * restrictTop S U b) := by
  rw [map_mul, ← restrictTop_res]

theorem germ_restrictTop (S : Scheme.{u}) [IsIntegral S] (U : S.Opens) [Nonempty U] (x : Γ(S,⊤)) :
    S.germToFunctionField U (restrictTop S U x) = S.germToFunctionField ⊤ x :=
  ConcreteCategory.congr_hom (S.presheaf.germ_res (homOfLE (show U ≤ ⊤ from le_top)) _ _) x

abbrev pushRing (f : Y ⟶ X) : TopCat.Sheaf CommRingCat.{u} X :=
  (TopCat.Sheaf.pushforward CommRingCat f.base).obj Y.sheaf

abbrev pushCoeff (f : Y ⟶ X) (c : Coefficients A X.sheaf) : Coefficients A (pushRing f) := c ≫ f.c

variable (f : Y ⟶ X) (c : Coefficients A X.sheaf)

def modulePullback : coefficientSheaf X.sheaf c ⟶ coefficientSheaf (pushRing f) (pushCoeff f c) :=
  coefficientMap X.sheaf c _ (fun U => (f.app U.unop).hom.toAddMonoidHom)
    (fun j x => ConcreteCategory.congr_hom (f.c.naturality j) x)
    (fun U a x => map_mul (f.app U.unop).hom _ _)

def pushMultiply (b : Γ(Y,⊤)) : coefficientSheaf (pushRing f) (pushCoeff f c) ⟶
    coefficientSheaf (pushRing f) (pushCoeff f c) :=
  coefficientMap (pushRing f) (pushCoeff f c) _
    (fun U => AddMonoidHom.mulRight (restrictTop Y (f ⁻¹ᵁ U.unop) b))
    (fun j x => multiply_res Y ((Opens.map f.base).map j.unop) b x)
    (fun U a x => mul_assoc _ _ _)

variable [IsIntegral X] [IsIntegral Y] [IsDominant f] [IsFinite f]
  [Algebra X.functionField Y.functionField] [FiniteDimensional X.functionField Y.functionField]
  (compatible : algebraMap X.functionField Y.functionField = (rationalPullback f).hom)
  (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))

def moduleTrace : coefficientSheaf (pushRing f) (pushCoeff f c) ⟶ coefficientSheaf X.sheaf c :=
  coefficientMap (pushRing f) (pushCoeff f c) c (fun U => traceApp f compatible normal U.unop)
    (fun j x => ConcreteCategory.congr_hom ((sheafTrace f compatible normal).naturality j) x)
    (fun U a x => sheafTrace_mul f compatible normal U.unop (c.app U a) x)

end Resolution.Lipman
end LipmanModuleTrace

/- On a normal integral scheme any rational function integral over the original
coefficient ring is a global section. This supplies trace vectors on every model. -/
noncomputable section LipmanIntegralSections
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
namespace Resolution.Lipman
universe u
attribute [local instance] nonemptyTop

variable {A : Type u} [CommRing A] (Y : Scheme.{u}) [IsIntegral Y]
  (normal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
  (a : A →+* Γ(Y,⊤)) [Algebra A Y.functionField]
  (ha : ∀ t, algebraMap A Y.functionField t = Y.germToFunctionField ⊤ (a t))
include normal ha in
theorem integral_rational_global (z : Y.functionField) (hz : IsIntegral A z) :
    ∃ b : Γ(Y,⊤), Y.germToFunctionField ⊤ b = z := by
  classical
  have affineValue (U : Y.Opens) (hU : IsAffineOpen U) [Nonempty U] :
      ∃ s : Γ(Y,U), Y.germToFunctionField U s = z := by
    letI : Algebra A Γ(Y,U) := ((restrictTop Y U).comp a).toAlgebra
    have : IsScalarTower A Γ(Y,U) Y.functionField := by
      apply IsScalarTower.of_algebraMap_eq
      intro t
      exact (ha t).trans (germ_restrictTop Y U (a t)).symm
    have : IsIntegrallyClosed Γ(Y,U) := affine_sections_normal normal U hU
    have : IsFractionRing Γ(Y,U) Y.functionField := functionField_isFractionRing_of_isAffineOpen Y U hU
    exact IsIntegrallyClosed.isIntegral_iff.mp hz.tower_top
  choose U hU hy htop using fun y : Y => Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (Opens.mem_top y)
  have inh (i : Y) : Nonempty (U i) := ⟨⟨i, hy i⟩⟩
  have gen (i : Y) : genericPoint Y ∈ U i :=
    ((genericPoint_spec Y).mem_open_set_iff (U i).isOpen).mpr (by simpa using inh i)
  choose s hs using fun i => @affineValue (U i) (hU i) (inh i)
  have hcmp : TopCat.Presheaf.IsCompatible Y.presheaf U s := by
    intro i j
    have : Nonempty (U i ⊓ U j : Y.Opens) := ⟨⟨genericPoint Y, gen i, gen j⟩⟩
    apply Y.germToFunctionField_injective _
    calc
      _ = Y.germToFunctionField (U i) (s i) :=
        ConcreteCategory.congr_hom (Y.presheaf.germ_res _ _ _) _
      _ = z := hs i
      _ = Y.germToFunctionField (U j) (s j) := (hs j).symm
      _ = _ := (ConcreteCategory.congr_hom (Y.presheaf.germ_res _ _ _) _).symm
  have hcover : ⊤ ≤ iSup U := fun y _ => Opens.mem_iSup.mpr ⟨y, hy y⟩
  obtain ⟨b, hb, -⟩ := Y.sheaf.existsUnique_gluing' U ⊤ (fun i => homOfLE (htop i)) hcover s hcmp
  refine ⟨b, ?_⟩
  let i := genericPoint Y
  exact (germ_restrictTop Y (U i) b).symm.trans <| (congrArg (Y.germToFunctionField (U i)) (hb i)).trans (hs i)

end Resolution.Lipman
end LipmanIntegralSections

/- The integral trace map for Lipman's reduction of normal surface singularities.
One multiplier from the original base works on all normal affine overrings in its
fraction field. -/
noncomputable section LipmanTrace
namespace Resolution.Lipman
open Algebra Module
universe u v w
variable {A : Type u} [CommRing A] [IsDomain A] {K : Type v} [Field K]
  {L : Type w} [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- An integral basis of the generic field extension and one common denominator for
its dual basis under the trace pairing. -/
theorem exists_integral_trace_pair (A K L) [CommRing A] [IsDomain A] [Field K] [Field L] [DecidableEq L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ (s : Finset L) (b : Basis s K L) (d : A), d ≠ 0 ∧
      (∀ i, IsIntegral A (b i)) ∧ ∀ i, IsIntegral A (d • b.traceDual i) := by
  classical
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A K L
  obtain ⟨d, hd, ht⟩ := exists_integral_multiples A K (Finset.univ.image b.traceDual)
  exact ⟨s, b, d, hd, hb, fun i => ht _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

variable [IsIntegrallyClosed A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K L)
  (hb : ∀ i, IsIntegral A (b i))

private def traceEntry (i : ι) (x : integralClosure A L) : A :=
  (IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := K) (x.2.mul (hb i)))).choose

private theorem algebraMap_traceEntry (i : ι) (x : integralClosure A L) :
    algebraMap A K (traceEntry b hb i x) = Algebra.trace K L (x.val * b i) :=
  (IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := K) (x.2.mul (hb i)))).choose_spec

/-- The trace map on integral elements has coordinates Tr(x bᵢ). -/
def traceCoordinates : integralClosure A L →ₗ[A] (ι → A) where
  toFun x i := traceEntry b hb i x
  map_add' x y := by
    funext i
    apply IsFractionRing.injective A K
    simp [algebraMap_traceEntry, add_mul]
  map_smul' a x := by
    funext i
    apply IsFractionRing.injective A K
    change algebraMap A K (traceEntry b hb i (a • x)) = algebraMap A K (a * traceEntry b hb i x)
    rw [map_mul, algebraMap_traceEntry, algebraMap_traceEntry]
    change Algebra.trace K L ((a • (x : L)) * b i) = _
    rw [smul_mul_assoc, ← algebraMap_smul K a, map_smul, smul_eq_mul]

theorem traceCoordinates_apply (x : integralClosure A L) (i : ι) :
    algebraMap A K (traceCoordinates b hb x i) = Algebra.trace K L (x.val * b i) :=
  algebraMap_traceEntry b hb i x

theorem traceCoordinates_injective : Function.Injective (traceCoordinates b hb) := by
  intro x y heq
  apply Subtype.ext
  apply b.traceDual.repr.injective
  ext i
  simp only [Basis.traceDual_repr_apply, Algebra.traceForm_apply]
  simpa only [traceCoordinates_apply] using congrArg (algebraMap A K) (congrFun heq i)

variable (d : A) (ht : ∀ i, IsIntegral A (d • b.traceDual i))

/-- The reverse linear map sends the i-th standard vector to d times the i-th dual basis vector. -/
def scaledTraceDual : (ι → A) →ₗ[A] integralClosure A L :=
  (Pi.basisFun A ι).constr A (fun i => (⟨d • b.traceDual i, ht i⟩ : integralClosure A L))

theorem trace_scaledDual :
    (traceCoordinates b hb).comp (scaledTraceDual b d ht) = d • LinearMap.id := by
  apply (Pi.basisFun A ι).ext
  intro i
  funext j
  apply IsFractionRing.injective A K
  rw [LinearMap.comp_apply, scaledTraceDual, Basis.constr_basis, traceCoordinates_apply]
  change Algebra.trace K L ((d • b.traceDual i) * b j) = algebraMap A K (d * Pi.basisFun A ι i j)
  rw [smul_mul_assoc, ← algebraMap_smul K d, map_smul, Basis.trace_traceDual_mul]
  by_cases h : i = j <;> simp [h, Ne.symm, Pi.basisFun_apply, smul_eq_mul]

theorem scaledDual_trace :
    (scaledTraceDual b d ht).comp (traceCoordinates b hb) = d • LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply traceCoordinates_injective b hb
  have h := LinearMap.congr_fun (trace_scaledDual b hb d ht) (traceCoordinates b hb x)
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul] using h

include hb ht in
/-- The same basis and scalar give compatible formulas on every normal model chart T with
the same fraction field. Both composites are multiplication by the original scalar. -/
theorem trace_maps_on_overring (T : Type*) [CommRing T] [IsDomain T] [IsIntegrallyClosed T]
    [Algebra A T] [Algebra T K] [IsFractionRing T K] [Algebra T L]
    [IsScalarTower A T L] [IsScalarTower T K L] :
    ∃ (f : integralClosure T L →ₗ[T] (ι → T)) (g : (ι → T) →ₗ[T] integralClosure T L),
      (∀ x i, algebraMap T K (f x i) = Algebra.trace K L (x.val * b i)) ∧
      Function.Injective f ∧ f.comp g = algebraMap A T d • LinearMap.id ∧
      g.comp f = algebraMap A T d • LinearMap.id := by
  let d' := algebraMap A T d
  have hb' (i : ι) : IsIntegral T (b i) := (hb i).tower_top
  have ht' (i : ι) : IsIntegral T (d' • b.traceDual i) := by
    rw [show d' • b.traceDual i = d • b.traceDual i from IsScalarTower.algebraMap_smul T d _]
    exact (ht i).tower_top
  exact ⟨traceCoordinates b hb', scaledTraceDual b d' ht',
    traceCoordinates_apply b hb', traceCoordinates_injective b hb',
    trace_scaledDual b hb' d' ht', scaledDual_trace b hb' d' ht'⟩

end Resolution.Lipman
end LipmanTrace

/- The trace factorization on models of a finite separable extension and its consequence
for the cohomology of the pushed-forward structure sheaf. -/
noncomputable section LipmanSeparableTransfer
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace Opposite Module
namespace Resolution.Lipman
universe u w
attribute [local instance] nonemptyTop

private theorem fieldTrace_sum {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K L) (D : K) (l : L) :
    ∑ i, algebraMap K L (Algebra.trace K L (l * b i)) * (D • b.traceDual i) = algebraMap K L D * l := by
  calc
    _ = ∑ i, D • (b.traceDual.repr l i • b.traceDual i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply, ← Algebra.smul_def, smul_comm]
    _ = _ := by rw [← Finset.smul_sum, Basis.sum_repr, Algebra.smul_def]

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : Y ⟶ X) [IsDominant f] [IsFinite f] [Algebra X.functionField Y.functionField]
  [FiniteDimensional X.functionField Y.functionField] [Algebra.IsSeparable X.functionField Y.functionField]
  (compatible : algebraMap X.functionField Y.functionField = (rationalPullback f).hom)
  (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι X.functionField Y.functionField)
  (d : Γ(X,⊤)) (β γ : ι → Γ(Y,⊤))
  (hβ : ∀ i, Y.germToFunctionField ⊤ (β i) = b i)
  (hγ : ∀ i, Y.germToFunctionField ⊤ (γ i) = X.germToFunctionField ⊤ d • b.traceDual i)

include compatible in
private theorem germ_pull (U : X.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] (a : Γ(X,U)) :
    Y.germToFunctionField _ (f.app U a) =
      algebraMap X.functionField Y.functionField (X.germToFunctionField U a) := by
  rw [compatible]
  exact (ConcreteCategory.congr_hom (rationalPullback_germ f U) a).symm

include hβ hγ in
theorem trace_factorization_on_sections (U : X.Opens) (x : Γ(Y, f ⁻¹ᵁ U)) :
    ∑ i, f.app U (traceApp f compatible normal U (x * restrictTop Y _ (β i))) *
      restrictTop Y _ (γ i) = f.app U (restrictTop X U d) * x := by
  classical
  by_cases hu : Nonempty U
  · have := preimage_nonempty f U
    apply Y.germToFunctionField_injective _
    change (Y.germToFunctionField _).hom (∑ _, _) = (Y.germToFunctionField _).hom (_ * x)
    rw [map_sum, map_mul, germ_pull f compatible, germ_restrictTop]
    calc
      _ = ∑ i, algebraMap X.functionField Y.functionField
          (Algebra.trace X.functionField Y.functionField (Y.germToFunctionField _ x * b i)) *
          (X.germToFunctionField ⊤ d • b.traceDual i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, germ_pull f compatible, sheafTrace_germ,
          map_mul (Y.germToFunctionField _).hom, germ_restrictTop, germ_restrictTop, hβ, hγ]
      _ = _ := fieldTrace_sum b _ _
  · have hu' : U = ⊥ := by ext y; exact ⟨fun hy => (hu ⟨⟨y,hy⟩⟩).elim, False.elim⟩
    subst U
    have : Subsingleton Γ(Y, f ⁻¹ᵁ ⊥) := by rw [f.preimage_bot]; infer_instance
    exact Subsingleton.elim _ _

private theorem scalar_sum_of_sections {D : Type*} [Category.{u} D] (J : GrothendieckTopology D)
    {M : Sheaf J (ModuleCat.{u} A)} (r : A) (v : ι → (M ⟶ M))
    (h : ∀ U (x : M.obj.obj U), ∑ i, ((v i).hom.app U) x = r • x) :
    ∑ i, v i = r • 𝟙 M := by
  let F := sheafToPresheaf J (ModuleCat.{u} A)
  apply F.map_injective
  rw [F.map_sum, F.map_smul, F.map_id]
  apply NatTrans.ext
  funext U
  rw [NatTrans.app_sum, NatTrans.app_smul]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_sum, ModuleCat.hom_smul]
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply, LinearMap.smul_apply]
  exact h U x

include hβ in
theorem sheaf_trace_factorization (a : A →+* Γ(X,⊤)) (r : A)
    (hγ' : ∀ i, Y.germToFunctionField ⊤ (γ i) = X.germToFunctionField ⊤ (a r) • b.traceDual i) :
    let c := globalCoefficient X a
    let V := fun i => pushMultiply f c (β i) ≫ moduleTrace f c compatible normal
    let W := fun i => modulePullback f c ≫ pushMultiply f c (γ i)
    ∑ i, (V i ≫ W i) = r • 𝟙 (coefficientSheaf (pushRing f) (pushCoeff f c)) := by
  apply scalar_sum_of_sections
  intro U x
  exact trace_factorization_on_sections f compatible normal b (a r) β γ hβ hγ' U.unop x

section Bound
variable [Algebra A X.functionField] [Algebra A Y.functionField]
  [IsScalarTower A X.functionField Y.functionField]
  (normalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
  (a : A →+* Γ(X,⊤)) (ha : ∀ t, algebraMap A X.functionField t = X.germToFunctionField ⊤ (a t))
  [HasExt.{w} (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} A))]

include compatible normal normalY ha in
/-- The factorization and its length estimate for a fixed integral trace pair.
The multiplier and the basis can be chosen before the model. -/
theorem geometric_trace_bound (r : A) (hb : ∀ i, IsIntegral A (b i))
    (ht : ∀ i, IsIntegral A (r • b.traceDual i))
    (P : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} A)) (k : ℕ) :
    let c := globalCoefficient X a
    let M := coefficientSheaf (pushRing f) (pushCoeff f c)
    let N := coefficientSheaf X.sheaf c
    Module.length A (Ext.{w} P M k) ≤ Module.length A (Submodule.torsionBy A (Ext.{w} P M k) r) +
      Fintype.card ι • Module.length A (Ext.{w} P N k) := by
  have := preimage_nonempty f (⊤ : X.Opens)
  let aY := (f.appTop).hom.comp a
  have haY (t : A) : algebraMap A Y.functionField t = Y.germToFunctionField ⊤ (aY t) := by
    rw [IsScalarTower.algebraMap_apply A X.functionField Y.functionField, ha]
    exact (germ_pull f compatible ⊤ (a t)).symm
  choose β hβ using fun i => integral_rational_global Y normalY aY haY (b i) (hb i)
  choose γ hγ using fun i => integral_rational_global Y normalY aY haY (r • b.traceDual i) (ht i)
  have hγ' (i) : Y.germToFunctionField ⊤ (γ i) = X.germToFunctionField ⊤ (a r) • b.traceDual i := by
    rw [hγ, ← ha, IsScalarTower.algebraMap_smul]
  exact ext_length_le_trace A _ _ _ k _ _ r
    (sheaf_trace_factorization f compatible normal b β γ hβ a r hγ')

include compatible normal normalY ha in
/-- A nonzero scalar bounds the cohomology of the pushed-forward structure sheaf
in every degree by its torsion and the cohomology of the base structure sheaf. -/
theorem exists_geometric_trace_bound [IsDomain A] [IsFractionRing A X.functionField] :
    ∃ r : A, r ≠ 0 ∧ ∀ (P : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} A)) (k : ℕ),
      let c := globalCoefficient X a
      let M := coefficientSheaf (pushRing f) (pushCoeff f c)
      let N := coefficientSheaf X.sheaf c
      Module.length A (Ext.{w} P M k) ≤ Module.length A (Submodule.torsionBy A (Ext.{w} P M k) r) +
        Module.finrank X.functionField Y.functionField • Module.length A (Ext.{w} P N k) := by
  classical
  obtain ⟨s, B, r, hr, hB, hT⟩ := exists_integral_trace_pair A X.functionField Y.functionField
  refine ⟨r, hr, fun P k => ?_⟩
  simpa only [Module.finrank_eq_card_basis B] using
    geometric_trace_bound f compatible normal B normalY a ha r hB hT P k

end Bound
section DegreeOne

attribute [local instance] HasExt.standard

/-- The first cohomology group with constant coefficients in the source of Ext. -/
abbrev firstCohomology (X : Scheme.{u}) (A : Type u) [CommRing A]
    (M : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} A)) :=
  Ext.{u+1} ((constantSheaf (Opens.grothendieckTopology X) _).obj (ModuleCat.of A A)) M 1

variable [IsDomain A] [Algebra A X.functionField] [IsFractionRing A X.functionField]
  [Algebra A Y.functionField] [IsScalarTower A X.functionField Y.functionField]
  (normalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
  (a : A →+* Γ(X,⊤)) (ha : ∀ t, algebraMap A X.functionField t = X.germToFunctionField ⊤ (a t))

include compatible normal normalY ha in
theorem finite_separable_H1_length :
    ∃ r : A, r ≠ 0 ∧
      let c := globalCoefficient X a
      let M := firstCohomology X A (coefficientSheaf (pushRing f) (pushCoeff f c))
      let N := firstCohomology X A (coefficientSheaf X.sheaf c)
      Module.length A M ≤ Module.length A (Submodule.torsionBy A M r) +
        Module.finrank X.functionField Y.functionField • Module.length A N := by
  obtain ⟨r, hr, h⟩ := exists_geometric_trace_bound.{u,u+1} f compatible normal normalY a ha
  exact ⟨r, hr, h _ 1⟩

end DegreeOne

end Resolution.Lipman
end LipmanSeparableTransfer

/- The long exact sequence for a principal divisor identifies a cokernel of
sections with the torsion in first cohomology (Stacks 0AXK). -/
noncomputable section LipmanDivisorTorsion
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
namespace Resolution.Lipman
universe w v u
variable {A : Type*} [CommRing A] {C : Type u} [Category.{v} C] [Abelian C] [Linear A C]
  [HasExt.{w} C]
variable {M Q : C} (P : C) (r : A) (q : M ⟶ Q)
  (z : ((r • 𝟙 M) ≫ q) = 0) (h : (ShortComplex.mk _ _ z).ShortExact)

/-- Connecting homomorphism for the scalar exact sequence, with its source divided by
the classes extending across the divisor. -/
def scalarConnectingEquiv (n : ℕ) :
    (Ext.{w} P Q n ⧸ LinearMap.range ((Ext.mk₀ q).postcompOfLinear A P (add_zero n))) ≃ₗ[A]
      Submodule.torsionBy A (Ext.{w} P M (n + 1)) r := by
  let δ := h.extClass.postcompOfLinear A P (show n+1=n+1 from rfl)
  let v := (Ext.mk₀ q).postcompOfLinear A P (add_zero n)
  have he : Function.Exact v δ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₃' P h n (n+1) rfl)
  have he' : Function.Exact δ ((Ext.mk₀ (r • 𝟙 M)).postcompOfLinear A P (add_zero (n+1))) :=
    (ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₁' P h n (n+1) rfl)
  have ht : LinearMap.range δ = Submodule.torsionBy A (Ext.{w} P M (n + 1)) r := by
    rw [← he'.linearMap_ker_eq]
    ext x
    exact (congrArg (· = 0) (Ext.smul_eq_comp_mk₀ x r).symm).to_iff
  exact ((Submodule.quotEquivOfEq _ _ he.linearMap_ker_eq.symm).trans δ.quotKerEquivRange).trans
    (LinearEquiv.ofEq _ _ ht)

end Resolution.Lipman
end LipmanDivisorTorsion

/- Degree zero Ext from the constant coefficient sheaf identifies naturally with
sections over the whole space. -/
noncomputable section LipmanGlobalSections
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace
namespace Resolution.Lipman
universe u w
variable {A : Type u} [CommRing A] {D : Type*} [Category.{u} D]
  (J : GrothendieckTopology D) [HasSheafify J (ModuleCat.{u} A)]
  [HasExt.{w} (Sheaf J (ModuleCat.{u} A))] {T : D} (hT : IsTerminal T)

abbrev unitSheaf (J : GrothendieckTopology D) (A : Type u) [CommRing A]
    [HasSheafify J (ModuleCat.{u} A)] := (constantSheaf J _).obj (ModuleCat.of A A)

/-- Evaluate a morphism out of the constant rank-one module at 1 on the terminal object. -/
def homSectionsEquiv (M : Sheaf J (ModuleCat.{u} A)) :
    (unitSheaf J A ⟶ M) ≃ₗ[A] M.obj.obj (op T) := by
  let adj := constantSheafAdj J (ModuleCat.{u} A) hT
  let e := adj.homEquiv (ModuleCat.of A A) M
  let e' : (unitSheaf J A ⟶ M) ≃ₗ[A] ((ModuleCat.of A A) ⟶ M.obj.obj (op T)) :=
    { toEquiv := e
      map_add' := fun f g => by
        change (adj.unit.app _ ≫ (f.hom.app (op T) + g.hom.app (op T))) = _
        rw [Preadditive.comp_add]
        rfl
      map_smul' := fun a f => by
        change (adj.unit.app _ ≫ (a • f.hom.app (op T))) = _
        rw [Linear.comp_smul]
        rfl }
  exact (e'.trans ModuleCat.homLinearEquiv).trans (LinearMap.ringLmapEquivSelf A A _)

def zeroExtSections (M : Sheaf J (ModuleCat.{u} A)) :
    Ext.{w} (unitSheaf J A) M 0 ≃ₗ[A] M.obj.obj (op T) :=
  (Ext.linearEquiv₀ (R := A)).trans (homSectionsEquiv J hT M)

theorem zeroExtSections_naturality {M N : Sheaf J (ModuleCat.{u} A)}
    (q : M ⟶ N) (x : Ext.{w} (unitSheaf J A) M 0) :
    zeroExtSections J hT N (x.comp (Ext.mk₀ q) (add_zero 0)) =
      q.hom.app (op T) (zeroExtSections J hT M x) := by
  obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  change zeroExtSections J hT N ((Ext.mk₀ g).comp (Ext.mk₀ q) _) = _
  rw [Ext.mk₀_comp_mk₀]
  change homSectionsEquiv J hT N (Ext.addEquiv₀ (Ext.mk₀ (g ≫ q))) =
    q.hom.app (op T) (homSectionsEquiv J hT M (Ext.addEquiv₀ (Ext.mk₀ g)))
  rw [show Ext.addEquiv₀ (Ext.mk₀ (g ≫ q)) = (g ≫ q) from Ext.addEquiv₀.apply_symm_apply _,
    show Ext.addEquiv₀ (Ext.mk₀ g) = g from Ext.addEquiv₀.apply_symm_apply _]
  exact ConcreteCategory.congr_hom
    ((constantSheafAdj J (ModuleCat.{u} A) hT).homEquiv_naturality_right g q) 1

/-- The cokernel of the actual map on sections over the terminal object is
the scalar torsion in first cohomology. -/
def divisorSectionsEquivTorsion {M Q : Sheaf J (ModuleCat.{u} A)} (r : A) (q : M ⟶ Q)
    (z : ((r • 𝟙 M) ≫ q) = 0) (h : (ShortComplex.mk _ _ z).ShortExact) :
    (Q.obj.obj (op T) ⧸ LinearMap.range (q.hom.app (op T)).hom) ≃ₗ[A]
      Submodule.torsionBy A (Ext.{w} (unitSheaf J A) M 1) r := by
  let e := zeroExtSections.{u,w} J hT Q
  let v := (Ext.mk₀ q).postcompOfLinear A (unitSheaf J A) (add_zero 0)
  have he : Submodule.map e.toLinearMap v.range = LinearMap.range (q.hom.app (op T)).hom := by
    ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨zeroExtSections J hT M t, (zeroExtSections_naturality J hT q t).symm⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨t, rfl⟩ := (zeroExtSections.{u,w} J hT M).surjective s
      exact ⟨v t, ⟨t, rfl⟩, zeroExtSections_naturality J hT q t⟩
  exact ((Submodule.Quotient.equiv _ _ e he).symm).trans (scalarConnectingEquiv (unitSheaf J A) r q z h 0)

end Resolution.Lipman
end LipmanGlobalSections

/- A sequence of sheaves of modules that is short exact on sections on a basis is short exact. -/
noncomputable section LipmanBasisExact
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace Resolution.Lipman
universe u
variable {A : Type u} [CommRing A] {X : TopCat.{u}} {ι : Type u} (B : ι → Opens X)
  (hb : Opens.IsBasis (Set.range B))
local notation "J" => Opens.grothendieckTopology X

private abbrev basisRestriction :=
  sheafToPresheaf J (ModuleCat.{u} A) ⋙ (Functor.whiskeringLeft _ _ _).obj (inducedFunctor B).op

private def restrictionFullyFaithful : (basisRestriction (A := A) B).FullyFaithful where
  preimage {M N} t := ⟨TopCat.Sheaf.restrictHomEquivHom M.obj N hb t⟩
  map_preimage {M N} t := by
    apply NatTrans.ext
    funext i
    exact TopCat.Sheaf.extend_hom_app M.obj N hb t i.unop
  preimage_map {M N} t := by
    apply ObjectProperty.hom_ext
    exact (TopCat.Sheaf.restrictHomEquivHom M.obj N hb).right_inv t.hom

include hb in
theorem shortExact_of_sections_on_basis (S : ShortComplex (Sheaf J (ModuleCat.{u} A)))
    (hs : ∀ i, (S.map ((sheafSections J _).obj (op (B i)))).ShortExact) : S.ShortExact := by
  let F := basisRestriction (A := A) B
  let ff := restrictionFullyFaithful (A := A) B hb
  have : F.Full := ff.full
  have : F.Faithful := ff.faithful
  have cok : IsColimit (CokernelCofork.ofπ S.g S.zero) := by
    apply isColimitOfReflects F
    apply evaluationJointlyReflectsColimits
    intro i
    let E := (sheafSections J (ModuleCat.{u} A)).obj (op (B i.unop))
    exact (CokernelCofork.isColimitMapCoconeEquiv _ E).symm
      ((hs i.unop).gIsCokernel.ofIsoColimit (Cofork.ext (Iso.refl _) (Category.comp_id _)))
  obtain ⟨hex, epi⟩ := S.exact_and_epi_g_iff_g_is_cokernel.mpr ⟨cok⟩
  refine ShortComplex.ShortExact.mk' hex ⟨fun {Z} a b h => ?_⟩ epi
  apply ObjectProperty.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ hb
  intro i
  haveI : Mono (S.f.hom.app (op (B i))) := (hs i).mono_f
  exact (cancel_mono _).mp (congrArg (fun t : Z ⟶ S.X₂ => t.hom.app (op (B i))) h)

end Resolution.Lipman
end LipmanBasisExact

/- The exact sequence of coefficient sheaves of a principal divisor and the
identification of its extra global sections with the torsion in first cohomology. -/
noncomputable section LipmanPrincipalDivisor
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
namespace Resolution.Lipman
universe u
attribute [local instance] nonemptyTop
variable {A : Type u} [CommRing A] (X : Scheme.{u}) (a : A →+* Γ(X,⊤)) (r : A)

abbrev divisorIdeal := Scheme.IdealSheafData.ofIdealTop (X := X) (Ideal.span {a r})
abbrev divisorMap := (divisorIdeal X a r).subschemeι
abbrev structureModule := coefficientSheaf X.sheaf (globalCoefficient X a)
abbrev divisorModule := coefficientSheaf (pushRing (divisorMap X a r))
  (pushCoeff (divisorMap X a r) (globalCoefficient X a))
abbrev divisorRestriction : structureModule X a ⟶ divisorModule X a r :=
  modulePullback (divisorMap X a r) (globalCoefficient X a)

private theorem affineDivisorKer (U : X.affineOpens) :
    RingHom.ker (((divisorMap X a r).app U).hom) = Ideal.span {restrictTop X U (a r)} := by
  rw [(divisorIdeal X a r).ker_subschemeι_app, divisorIdeal,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
  rfl

private theorem affineDivisorZero (U : X.affineOpens) :
    (divisorMap X a r).app U (restrictTop X U (a r)) = 0 := by
  change restrictTop X U (a r) ∈ RingHom.ker ((divisorMap X a r).app U).hom
  rw [affineDivisorKer]
  exact Ideal.mem_span_singleton_self _

private theorem schemeAffineBasis :
    Opens.IsBasis (Set.range (Subtype.val : X.affineOpens → X.Opens)) := by
  simpa only [Subtype.range_coe] using X.isBasis_affineOpens

theorem scalar_divisor_zero : ((r • 𝟙 (structureModule X a)) ≫ divisorRestriction X a r) = 0 := by
  apply ObjectProperty.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ (schemeAffineBasis X)
  intro U
  apply ConcreteCategory.hom_ext
  intro (t : Γ(X,U))
  change (divisorMap X a r).app U (restrictTop X U (a r) * t) = 0
  rw [map_mul, affineDivisorZero, zero_mul]

def divisorSequence := ShortComplex.mk _ _ (scalar_divisor_zero X a r)

private theorem regularScalar [IsIntegral X] (hr : a r ≠ 0) (U : X.Opens) :
    Function.Injective (fun t : Γ(X,U) => restrictTop X U (a r) * t) := by
  classical
  by_cases hu : Nonempty U
  · have h : X.germToFunctionField ⊤ (a r) ≠ 0 :=
      fun h => hr (X.germToFunctionField_injective ⊤ (h.trans (map_zero _).symm))
    intro s t he
    apply X.germToFunctionField_injective U
    have hh := congrArg (X.germToFunctionField U) he
    change (X.germToFunctionField U).hom (restrictTop X U (a r) * s) =
      (X.germToFunctionField U).hom (restrictTop X U (a r) * t) at hh
    rw [map_mul, map_mul, germ_restrictTop] at hh
    exact mul_left_cancel₀ h hh
  · have h : U = ⊥ := by ext x; exact ⟨fun hx => (hu ⟨⟨x,hx⟩⟩).elim, False.elim⟩
    subst U
    exact Function.injective_of_subsingleton _

/-- 0 → O_X → O_X → i_*O_Z → 0 for Z the closed subscheme cut out by a(r). -/
theorem divisor_shortExact [IsIntegral X] (hr : a r ≠ 0) : (divisorSequence X a r).ShortExact := by
  apply shortExact_of_sections_on_basis _ (schemeAffineBasis X)
  intro U
  refine ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).mpr ?_)
    ((ModuleCat.mono_iff_injective _).mpr (regularScalar X a r hr U))
    ((ModuleCat.epi_iff_surjective _).mpr ((divisorIdeal X a r).subschemeι_app_surjective U))
  intro (t : Γ(X,U)) ht
  change t ∈ RingHom.ker ((divisorMap X a r).app U).hom at ht
  rw [affineDivisorKer, Ideal.mem_span_singleton] at ht
  obtain ⟨s, hs⟩ := ht
  exact ⟨s, hs.symm⟩

attribute [local instance] HasExt.standard

/-- The extra global regular functions on the actual divisor are exactly the r-torsion
of first cohomology of the structure sheaf, as A-modules. -/
def principalDivisorTorsion [IsIntegral X] (hr : a r ≠ 0) :
    ((divisorModule X a r).obj.obj (op (⊤ : X.Opens)) ⧸
        LinearMap.range ((divisorRestriction X a r).hom.app (op ⊤)).hom) ≃ₗ[A]
      Submodule.torsionBy A (firstCohomology X A (structureModule X a)) r :=
  divisorSectionsEquivTorsion _ isTerminalTop r _ (scalar_divisor_zero X a r)
    (divisor_shortExact X a r hr)
end Resolution.Lipman
end LipmanPrincipalDivisor

/- Global functions on a proper integral model over a normal affine base. -/
noncomputable section LipmanProperFunctions
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
namespace Resolution.Lipman
universe u
attribute [local instance] nonemptyTop

/-- Global functions evaluated at a point with values in a ring. -/
def evalFunctions {X : Scheme.{u}} {R : CommRingCat.{u}} (g : Spec R ⟶ X) : Γ(X,⊤) ⟶ R :=
  g.appTop ≫ (Scheme.ΓSpecIso R).hom

theorem evalFunctions_map {X : Scheme.{u}} {R S : CommRingCat.{u}} (v : R ⟶ S) (g : Spec R ⟶ X) :
    evalFunctions (Spec.map v ≫ g) = (evalFunctions g ≫ v) := by
  unfold evalFunctions
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc]

variable {A K : Type u} [CommRing A] [Field K] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A)) [UniversallyClosed f] (g : Spec (.of K) ⟶ X) [Algebra A K]
  (w : (g ≫ f) = Spec.map (CommRingCat.ofHom (algebraMap A K)))

include w in
theorem eval_mem_valuation (V : ValuationSubring K) (hV : ∀ t : A, algebraMap A K t ∈ V)
    (s : Γ(X,⊤)) : evalFunctions g s ∈ V := by
  let v : A →+* V := (algebraMap A K).codRestrict V hV
  let j := CommRingCat.ofHom (algebraMap V K)
  let S : ValuativeCommSq f :=
    { R := V, K := K, i₁ := g, i₂ := Spec.map (CommRingCat.ofHom v)
      commSq := ⟨by rw [w, ← Spec.map_comp]; rfl⟩ }
  have hf : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hf
  have : S.commSq.HasLift := hf.1 S
  have hl : (Spec.map j ≫ S.commSq.lift) = g := S.commSq.fac_left
  have e : (evalFunctions g) = (evalFunctions S.commSq.lift ≫ j) :=
    (congrArg evalFunctions hl.symm).trans (evalFunctions_map j S.commSq.lift)
  exact (ConcreteCategory.congr_hom e s) ▸ (evalFunctions S.commSq.lift s).property

include w in
theorem eval_integral (s : Γ(X,⊤)) : IsIntegral A (evalFunctions g s) := by
  let R := (algebraMap A K).range
  have hx : evalFunctions g s ∈ (integralClosure R K).toSubring := by
    have H := iInf_valuationSubring_superset (s := (R : Set K))
    rw [Subring.closure_eq] at H
    rw [← H, Subring.mem_iInf]
    intro V
    apply eval_mem_valuation f g w V.val _ s
    intro t
    exact V.property ⟨t, rfl⟩
  letI : Algebra A R := (algebraMap A K).rangeRestrict.toAlgebra
  have : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral A R := Algebra.isIntegral_of_surjective (algebraMap A K).rangeRestrict_surjective
  exact isIntegral_trans _ (show IsIntegral R (evalFunctions g s) from hx)

/-- The coefficient map given by an affine base. -/
def baseToGlobal {A : Type u} [CommRing A] {X : Scheme.{u}} (p : X ⟶ Spec (.of A)) : A →+* Γ(X,⊤) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop).hom

include w in
theorem eval_coefficients (t : A) : evalFunctions g (baseToGlobal f t) = algebraMap A K t := by
  have H := congrArg Scheme.Hom.appTop w
  rw [Scheme.Hom.comp_appTop] at H
  have E : (((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop) ≫ evalFunctions g) =
      CommRingCat.ofHom (algebraMap A K) := by
    unfold evalFunctions
    rw [Category.assoc, ← Category.assoc f.appTop, H, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom E t

include w in
theorem proper_global_bijective_of_generic [IsDomain A] [IsIntegrallyClosed A] [IsFractionRing A K]
    (hg : Function.Injective (evalFunctions g)) : Function.Bijective (baseToGlobal f) := by
  refine ⟨?_, ?_⟩
  · intro s t h
    apply IsFractionRing.injective A K
    rw [← eval_coefficients f g w s, ← eval_coefficients f g w t, h]
  · intro s
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp (eval_integral f g w s)
    exact ⟨t, hg ((eval_coefficients f g w t).trans ht)⟩

omit [Algebra A K] in
theorem dominant_eval_injective [IsIntegral X] [IsDominant g] : Function.Injective (evalFunctions g) := by
  have := preimage_nonempty g (⊤ : X.Opens)
  have he : Function.Injective g.appTop := by
    intro x y h
    apply X.germToFunctionField_injective ⊤
    apply (rationalPullback g).hom.injective
    have H := rationalPullback_germ g (⊤ : X.Opens)
    exact (ConcreteCategory.congr_hom H x).trans <|
      (congrArg ((Spec (.of K)).germToFunctionField _) h).trans (ConcreteCategory.congr_hom H y).symm
  exact (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective.comp he

end Resolution.Lipman
end LipmanProperFunctions

/- Global sections of a proper birational model over a normal affine base, and the cokernel
in Stacks 0AXK computed directly from the original base ring. -/
noncomputable section LipmanBirationalSections
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace Opposite
namespace Resolution.Lipman
universe u
variable {A : Type u} [CommRing A] [IsDomain A] {X : Scheme.{u}} [IsIntegral X]
variable (f : X ⟶ Spec (.of A)) (bir : Scheme.BirationalOver f (𝟙 _))

include bir in
theorem genericPoint_on_birationalModel (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] :
    ∃ g : Spec (.of K) ⟶ X, IsDominant g ∧ (g ≫ f) = Spec.map (CommRingCat.ofHom (algebraMap A K)) := by
  obtain ⟨e, he⟩ := bir
  let j := Spec.map (CommRingCat.ofHom (algebraMap A K))
  have : IsDominant j := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap A K))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective A K)]
    exact bot_le
  have H : Set.range j ⊆ Set.range e.target.ι := by
    rw [e.target.range_ι]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (genericPoint (Spec (.of K))), image_generic]
    exact ((genericPoint_spec _).mem_open_set_iff e.target.isOpen).mpr (by simpa using e.dense_target.nonempty)
  let k := IsOpenImmersion.lift e.target.ι j H
  have hk : (k ≫ e.target.ι) = j := IsOpenImmersion.lift_fac _ _ H
  have : IsDominant k := by
    constructor
    rw [denseRange_iff_closure_range, e.target.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
      ← Set.range_comp]
    change e.target.ι ⁻¹' closure (Set.range (k ≫ e.target.ι)) = Set.univ
    rw [hk, j.denseRange.closure_range, Set.preimage_univ]
  have := AlgebraicGeometry.Opens.isDominant_ι e.dense_source
  refine ⟨k ≫ e.iso.inv ≫ e.source.ι, inferInstance, ?_⟩
  have he' : (e.iso.hom ≫ e.target.ι) = (e.source.ι ≫ f) := by simpa [Scheme.PartialIso.IsOver] using he
  rw [Category.assoc, Category.assoc, ← he', Iso.inv_hom_id_assoc, hk]

include bir in
theorem birational_global_bijective [IsIntegrallyClosed A] [UniversallyClosed f] :
    Function.Bijective (baseToGlobal f) := by
  obtain ⟨g, hg, hw⟩ := genericPoint_on_birationalModel f bir (FractionRing A)
  exact proper_global_bijective_of_generic f g hw (dominant_eval_injective g)

include bir in
/-- The canonical ring map from the normal base to the global functions of a modification is
an isomorphism. -/
def birationalGlobalEquiv [IsIntegrallyClosed A] [UniversallyClosed f] : A ≃+* Γ(X,⊤) :=
  RingEquiv.ofBijective (baseToGlobal f) (birational_global_bijective f bir)

/-- The linear map from base scalars to global functions. -/
def scalarGlobalSections (X : Scheme.{u}) (a : A →+* Γ(X,⊤)) :
    A →ₗ[A] (structureModule X a).obj.obj (op (⊤ : X.Opens)) :=
  LinearMap.toSpanSingleton A _ (1 : Γ(X,⊤))

theorem scalarGlobalSections_apply (X : Scheme.{u}) (a : A →+* Γ(X,⊤)) (t : A) :
    scalarGlobalSections X a t = a t := by
  change restrictTop X ⊤ (a t) * 1 = a t
  rw [mul_one]
  exact ConcreteCategory.congr_hom (X.presheaf.map_id (op ⊤)) (a t)

def baseDivisorSections (r : A) : A →ₗ[A]
    (divisorModule X (baseToGlobal f) r).obj.obj (op (⊤ : X.Opens)) :=
  ((divisorRestriction X (baseToGlobal f) r).hom.app (op ⊤)).hom.comp
    (scalarGlobalSections X (baseToGlobal f))

attribute [local instance] HasExt.standard

include bir in
/-- Equation 54.8.2.1 of Stacks for every proper integral modification of an affine
normal domain. The cokernel here is explicitly the cokernel of A → Γ(Z,O_Z). -/
def modificationDivisorTorsion [IsIntegrallyClosed A] [UniversallyClosed f] (r : A) (hr : r ≠ 0) :
    ((divisorModule X (baseToGlobal f) r).obj.obj (op (⊤ : X.Opens)) ⧸
        LinearMap.range (baseDivisorSections f r)) ≃ₗ[A]
      Submodule.torsionBy A (firstCohomology X A (structureModule X (baseToGlobal f))) r := by
  have hb := birational_global_bijective f bir
  have ha : baseToGlobal f r ≠ 0 := fun h => hr (hb.1 (h.trans (map_zero _).symm))
  let p := ((divisorRestriction X (baseToGlobal f) r).hom.app (op ⊤)).hom
  have h : (baseDivisorSections f r).range = p.range := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨scalarGlobalSections X (baseToGlobal f) t, rfl⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨t, ht⟩ := hb.2 s
      exact ⟨t, congrArg p ((scalarGlobalSections_apply X (baseToGlobal f) t).trans ht)⟩
  exact (Submodule.quotEquivOfEq _ _ h).trans (principalDivisorTorsion X (baseToGlobal f) r ha)

end Resolution.Lipman
end LipmanBirationalSections

/- The torsion estimates for passage to the reduced divisor in Stacks 0AXJ. -/
noncomputable section LipmanTorsionLength
namespace Resolution.Lipman
variable {A : Type*} [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]
open Submodule

theorem torsionLength_mul_le (a b : A) :
    Module.length A (torsionBy A M (a*b)) ≤
      Module.length A (torsionBy A M a) + Module.length A (torsionBy A M b) := by
  let L := torsionBy A M (a*b)
  let N := torsionBy A M a
  let p : L →ₗ[A] N :=
    ((b • L.subtype).codRestrict N fun x => by
      change a • (b • (x : M)) = 0
      rw [← mul_smul]
      exact x.property)
  let j : N →ₗ[A] L := Submodule.inclusion (torsionBy_le_torsionBy_of_dvd a (a*b) (dvd_mul_right a b))
  have e : j.comp p = b • LinearMap.id := by ext x; rfl
  have H := length_le_of_scalar_factorization p j b e
  let inc : torsionBy A L b →ₗ[A] torsionBy A M b :=
    (L.subtype.comp (torsionBy A L b).subtype).codRestrict _ fun x => congrArg Subtype.val x.property
  have hinc : Function.Injective inc := fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : torsionBy A M b => (z : M)) h))
  exact H.trans ((add_le_add (Module.length_le_of_injective inc hinc) (le_refl (Module.length A N))).trans_eq (add_comm _ _))

theorem torsionLength_pow_le (c : A) (n : ℕ) :
    Module.length A (torsionBy A M (c^n)) ≤ n • Module.length A (torsionBy A M c) := by
  induction n with
  | zero => rw [pow_zero, torsionBy_one, zero_nsmul, Module.length_eq_zero]
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact (torsionLength_mul_le M _ _).trans (add_le_add ih le_rfl)

theorem torsionLength_le_of_dvd_pow {a c : A} {n : ℕ} (h : a ∣ c^n) :
    Module.length A (torsionBy A M a) ≤ n • Module.length A (torsionBy A M c) := by
  let j := Submodule.inclusion (torsionBy_le_torsionBy_of_dvd (R := A) (M := M) a (c^n) h)
  exact (Module.length_le_of_injective j (Submodule.inclusion_injective _)).trans (torsionLength_pow_le M c n)

end Resolution.Lipman
end LipmanTorsionLength

/- A bound on the number of components of a principal curve. Intersections of
incomparable primes form a strict chain even after reduction modulo a common
nonunit nonzerodivisor on their quotient rings, by Nakayama's lemma. -/
noncomputable section LipmanPrimeCount
namespace Resolution.Lipman
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
open Submodule IsLocalRing

private theorem quotient_map_lt {D I J : Ideal R} (hD : D ≤ J) {x : R} (hx : x ∈ maximalIdeal R)
    (hlt : J < I) (sat : ∀ t : R, x*t ∈ I → t ∈ I) :
    J.map (Ideal.Quotient.mk (D ⊔ Ideal.span {x})) < I.map (Ideal.Quotient.mk (D ⊔ Ideal.span {x})) := by
  let L := D ⊔ Ideal.span {x}
  refine lt_of_le_not_ge (Ideal.map_mono hlt.le) fun back => hlt.not_ge ?_
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian I)
    (((maximalIdeal R).span_singleton_le_iff_mem.mpr hx).trans (maximalIdeal_le_jacobson _))
  intro t ht
  have H := back (Ideal.mem_map_of_mem (Ideal.Quotient.mk L) ht)
  obtain ⟨s, hs, he⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp H
  have diff : t-s ∈ L := Ideal.Quotient.eq.mp he.symm
  obtain ⟨d, hd, v, hv, heq⟩ := Submodule.mem_sup.mp diff
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hv
  have hs' := J.add_mem hs (hD hd)
  have hz : t - (s + d) = x*z := by calc t - (s + d) = (t - s) - d := by abel
                                      _ = _ := by rw [← heq]; abel
  have hz' : z ∈ I := sat z (hz ▸ I.sub_mem ht (hlt.le hs'))
  exact Submodule.mem_sup.mpr ⟨s + d, hs', x*z, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hz',
    by rw [← hz]; abel⟩

private theorem inf_not_le {p : Ideal R} (hp : p.IsPrime) (s : Finset (Ideal R))
    (h : ∀ q ∈ s, ¬ q ≤ p) : ¬ s.inf id ≤ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp.ne_top
  | @insert q s hq ih =>
    rw [Finset.inf_insert, id_eq, hp.inf_le]
    exact not_or.mpr ⟨h q (Finset.mem_insert_self ..), ih (fun i hi => h i (Finset.mem_insert_of_mem hi))⟩

private theorem inf_saturated {x : R} (s : Finset (Ideal R))
    (hp : ∀ p ∈ s, p.IsPrime) (hx : ∀ p ∈ s, x ∉ p) (t : R) (ht : x*t ∈ s.inf id) :
    t ∈ s.inf id := by
  simp only [Finset.inf_eq_iInf, id_eq, Submodule.mem_iInf] at ht ⊢
  exact fun p h => ((hp p h).mem_or_mem (ht p h)).resolve_left (hx p h)

private theorem coheight_intersections {x : R} (hm : x ∈ maximalIdeal R)
    (D : Ideal R) (s : Finset (Ideal R)) (hD : ∀ p ∈ s, D ≤ p) (hp : ∀ p ∈ s, p.IsPrime) (hx : ∀ p ∈ s, x ∉ p)
    (inc : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ p ≤ q) :
    (s.card : ℕ∞) ≤ Order.coheight ((s.inf id).map (Ideal.Quotient.mk (D ⊔ Ideal.span {x}))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have ins (q) (hq : q ∈ s) : q ∈ insert p s := Finset.mem_insert_of_mem hq
    have mp := Finset.mem_insert_self p s
    have hi := ih (fun q hq => hD q (ins q hq)) (fun q hq => hp q (ins q hq)) (fun q hq => hx q (ins q hq))
      (fun q hq q' hq' => inc q (ins q hq) q' (ins q' hq'))
    have hn := inf_not_le (hp p mp) s fun q hq => inc q (ins q hq) p mp (fun h => hps (h ▸ hq))
    have hlt : p ⊓ s.inf id < s.inf id := lt_of_le_not_ge inf_le_right (fun h => hn (h.trans inf_le_left))
    have hD' : D ≤ p ⊓ s.inf id := le_inf (hD p mp) (Finset.le_inf fun q hq => hD q (ins q hq))
    have hlt' := quotient_map_lt hD' hm hlt (inf_saturated s (fun q h => hp q (ins q h)) (fun q h => hx q (ins q h)))
    rw [Finset.card_insert_of_notMem hps, Nat.cast_add, Nat.cast_one, Finset.inf_insert, id_eq]
    exact (add_le_add hi le_rfl).trans (Order.coheight_add_one_le hlt')

/-- For any finite family of pairwise incomparable primes avoiding x in the maximal
ideal, its cardinality is bounded by the colength of x (in any dimension). -/
theorem primeCount_le_colength {x : R} (hm : x ∈ maximalIdeal R) (D : Ideal R) (s : Finset (Ideal R))
    (hD : ∀ p ∈ s, D ≤ p)
    (hp : ∀ p ∈ s, p.IsPrime) (hx : ∀ p ∈ s, x ∉ p)
    (inc : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ p ≤ q) :
    (s.card : ℕ∞) ≤ Module.length R (R ⧸ (D ⊔ Ideal.span {x})) := by
  rw [Module.length_eq_of_surjective (R := R ⧸ (D ⊔ Ideal.span {x})) Ideal.Quotient.mk_surjective,
    Module.length_eq_coheight]
  exact (coheight_intersections hm D s hD hp hx inc).trans (Order.coheight_anti bot_le)

/-- The version for every component of V(D), computed directly over the ambient ring. -/
theorem minimalPrimeCount_le_colength_over (D : Ideal R) {x : R} (hm : x ∈ maximalIdeal R)
    (avoid : ∀ p ∈ D.minimalPrimes, x ∉ p) :
    (D.minimalPrimes.ncard : ℕ∞) ≤ Module.length R (R ⧸ (D ⊔ Ideal.span {x})) := by
  classical
  let h := D.finite_minimalPrimes_of_isNoetherianRing R
  rw [Set.ncard_eq_toFinset_card _ h]
  apply primeCount_le_colength hm
  · intro p hp; exact (h.mem_toFinset.mp hp).1.2
  · intro p hp; exact (h.mem_toFinset.mp hp).1.1
  · intro p hp; exact avoid p (h.mem_toFinset.mp hp)
  · intro p hp q hq hn hpq
    exact hn (le_antisymm hpq ((h.mem_toFinset.mp hq).2 (h.mem_toFinset.mp hp).1 hpq))

/-- Stacks 0BWT for the minimal primes of the local ring. -/
theorem minimalPrimeCount_le_colength {x : R} (hm : x ∈ maximalIdeal R)
    (avoid : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ((minimalPrimes R).ncard : ℕ∞) ≤ Module.length R (R ⧸ Ideal.span {x}) := by
  exact (minimalPrimeCount_le_colength_over ⊥ hm avoid).trans_eq
    (Submodule.quotEquivOfEq _ _ (bot_sup_eq (Ideal.span {x}))).length_eq

end Resolution.Lipman
end LipmanPrimeCount

/- Pairs of parameters and a finite uniform bound on the number of components under
perturbation in a two-dimensional local domain (Stacks 0BWV and 0AXH). -/
noncomputable section LipmanParameters
namespace Resolution.Lipman
open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

abbrev pairIdeal (f g : R) : Ideal R := Ideal.span {f} ⊔ Ideal.span {g}

theorem parameterPerturbation {f g : R} {n : ℕ} (H : maximalIdeal R ^ n ≤ pairIdeal f g)
    {h : R} (hh : h ∈ maximalIdeal R ^ (n + 1)) : pairIdeal (f+h) g = pairIdeal f g := by
  let m := maximalIdeal R
  let I := pairIdeal f g
  let J := pairIdeal (f+h) g
  have hh' : h ∈ m * I := (Ideal.mul_mono_right H) (by rwa [← pow_succ'] : h ∈ m * m^n)
  have fI : f ∈ I := Ideal.mem_sup_left (Ideal.mem_span_singleton_self f)
  have gI : g ∈ I := Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)
  have fhJ : f+h ∈ J := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have gJ : g ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)
  refine le_antisymm (sup_le (I.span_singleton_le_iff_mem.mpr (I.add_mem fI (Ideal.mul_le_right hh')))
    (I.span_singleton_le_iff_mem.mpr gI)) ?_
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian I) (maximalIdeal_le_jacobson (⊥ : Ideal R))
  refine sup_le ((J ⊔ m*I).span_singleton_le_iff_mem.mpr ?_)
    ((J ⊔ m*I).span_singleton_le_iff_mem.mpr (Ideal.mem_sup_left gJ))
  exact (add_sub_cancel_right f h) ▸ (J ⊔ m*I).sub_mem (Ideal.mem_sup_left fhJ) (Ideal.mem_sup_right hh')

variable [IsDomain R]

theorem exists_parameters (dim : (maximalIdeal R).height = 2) {f : R}
    (hf : f ≠ 0) (hfm : f ∈ maximalIdeal R) :
    ∃ g ∈ maximalIdeal R, (pairIdeal f g).radical = maximalIdeal R := by
  classical
  let m := maximalIdeal R
  let F := (Ideal.span {f}).minimalPrimes
  have hnot : m ∉ F := by
    intro h
    have H := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {f}) m h
    change (maximalIdeal R).height ≤ 1 at H
    rw [dim] at H
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) H
  have finite := (Ideal.span {f}).finite_minimalPrimes_of_isNoetherianRing R
  have ex := Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite (M := m) finite m m
    (fun p h _ _ => h.1.1) (maximalIdeal.isMaximal R).ne_top (maximalIdeal.isMaximal R).ne_top
  obtain ⟨g, hgm, havoid⟩ := Set.not_subset.mp (mt ex.mp hnot)
  have avoid (q : Ideal R) (hq : q ∈ F) : g ∉ q := fun H => havoid (Set.mem_iUnion₂.mpr ⟨q,hq,H⟩)
  refine ⟨g, hgm, le_antisymm ((maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr
    (sup_le (m.span_singleton_le_iff_mem.mpr hfm) (m.span_singleton_le_iff_mem.mpr hgm))) ?_⟩
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  intro p hp
  have hI : pairIdeal f g ≤ p := hp.1
  have : p.IsPrime := hp.2
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hI : Ideal.span {f} ≤ p)
  have : q.IsPrime := hq.1.1
  have q0 : (⊥ : Ideal R) < q := bot_lt_iff_ne_bot.mpr fun h =>
    hf (by simpa only [h, Ideal.mem_bot] using hq.1.2 (Ideal.mem_span_singleton_self f))
  have qp : q < p := lt_of_le_not_ge hqp fun h =>
    avoid q hq (h (hI (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g))))
  by_contra hmp
  have pm : p < m := lt_of_le_not_ge (le_maximalIdeal_of_isPrime p) hmp
  have h1 : (1 : ℕ∞) ≤ q.height := by simpa using Ideal.height_add_one_le_of_lt_of_isPrime q0
  have h2 : (2 : ℕ∞) ≤ p.height :=
    (add_le_add h1 (le_refl 1)).trans (Ideal.height_add_one_le_of_lt_of_isPrime qp)
  have h3 : (3 : ℕ∞) ≤ m.height :=
    (add_le_add h2 (le_refl 1)).trans (Ideal.height_add_one_le_of_lt_of_isPrime pm)
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) (h3.trans_eq dim)

/-- The number of minimal primes of f+h is bounded independently of h deep in the
maximal ideal. This is the finite bound used in the perturbation argument of Stacks 0AXH. -/
theorem bounded_branches_under_perturbation (dim : (maximalIdeal R).height = 2)
    {f : R} (hf : f ≠ 0) (hfm : f ∈ maximalIdeal R) :
    ∃ N M : ℕ, ∀ h ∈ maximalIdeal R ^ N, f + h ≠ 0 ∧
      (Ideal.span {f+h}).minimalPrimes.ncard ≤ M := by
  obtain ⟨g, hgm, hr⟩ := exists_parameters dim hf hfm
  let I := pairIdeal f g
  have Hrad : (maximalIdeal R) ≤ I.radical := hr.ge
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg Hrad (IsNoetherian.noetherian _)
  have hm : maximalIdeal R ∈ I.minimalPrimes :=
    ⟨⟨(maximalIdeal.isMaximal R).isPrime, I.le_radical.trans_eq hr⟩,
      fun q hq _ => Hrad.trans (hq.1.radical_le_iff.mpr hq.2)⟩
  have : IsArtinianRing (R ⧸ I) := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing I hm
  let l := Module.length R (R ⧸ I)
  have hl : l ≠ ⊤ := by
    change Module.length R (R ⧸ I) ≠ ⊤
    rw [Module.length_eq_of_surjective (R := R ⧸ I) Ideal.Quotient.mk_surjective]
    exact Module.length_ne_top
  refine ⟨n+1, l.toNat, fun h hh => ?_⟩
  have J := parameterPerturbation hn hh
  have H : (pairIdeal (f+h) g).radical = maximalIdeal R := J ▸ hr
  have max_not (v : R) : maximalIdeal R ∉ (Ideal.span {v}).minimalPrimes := by
    intro hm'
    have h' := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {v}) _ hm'
    rw [dim] at h'
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) h'
  have nz : f+h ≠ 0 := by
    intro he
    have H' : pairIdeal (f+h) g = Ideal.span {g} := by simp [pairIdeal, he]
    exact max_not g (H' ▸ J.symm ▸ hm)
  refine ⟨nz, ?_⟩
  have av (q) (hq : q ∈ (Ideal.span {f+h}).minimalPrimes) (hgq : g ∈ q) : False := by
    have le : pairIdeal (f+h) g ≤ q := sup_le hq.1.2 (q.span_singleton_le_iff_mem.mpr hgq)
    have eq : q = maximalIdeal R := le_antisymm (le_maximalIdeal hq.1.1.ne_top)
      (H.ge.trans (hq.1.1.radical_le_iff.mpr le))
    exact max_not (f+h) (eq ▸ hq)
  have hb := minimalPrimeCount_le_colength_over (Ideal.span {f+h}) hgm av
  have he : Module.length R (R ⧸ pairIdeal (f+h) g) = l :=
    (Submodule.quotEquivOfEq _ _ J).length_eq
  exact Nat.cast_le.mp ((hb.trans_eq he).trans_eq (ENat.natCast_toNat hl).symm)

end Resolution.Lipman
end LipmanParameters

/- A principal divisor on a two-dimensional normal local domain has no section
supported only at the closed point. -/
noncomputable section LipmanNormalDivisors
namespace Resolution.Lipman
open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
  [IsIntegrallyClosed R]

/-- If the maximal ideal kills the image of b in R/(a), then b is zero there.
This is the depth-two consequence of normality needed for principal divisors. -/
theorem principal_saturated_at_closedPoint (dim : (maximalIdeal R).height = 2) {a b : R}
    (ha : a ≠ 0) (ham : a ∈ maximalIdeal R)
    (H : ∀ t ∈ maximalIdeal R, a ∣ b*t) : a ∣ b := by
  classical
  let K := FractionRing R
  let j := algebraMap R K
  let z := j b / j a
  let m := maximalIdeal R
  let V := Submodule.map (Algebra.linearMap R K) m
  have ja : j a ≠ 0 := (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr ha
  have eq (t : R) (u : R) (h : b*t=a*u) : z * j t = j u := by
    change j b / j a * j t = j u
    rw [div_mul_eq_mul_div, div_eq_iff ja, ← map_mul, mul_comm (j u), ← map_mul, h]
  by_cases hz : ∀ y ∈ V, z*y ∈ V
  · have ne : V ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨j a, ⟨a, ham, rfl⟩, ja⟩
    have iz : _root_.IsIntegral R z := isIntegral_of_smul_mem_submodule V ne ((IsNoetherian.noetherian m).map (Algebra.linearMap R K)) z hz
    obtain ⟨u, hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral iz
    refine ⟨u, IsFractionRing.injective R K ?_⟩
    change j b = j (a*u)
    rw [map_mul, hu, mul_comm, div_mul_cancel₀ _ ja]
  · push Not at hz
    obtain ⟨_, ⟨y, hy, rfl⟩, hzy⟩ := hz
    obtain ⟨v, hv⟩ := H y hy
    have hvu : IsUnit v := by
      by_contra hv'
      apply hzy
      exact ⟨v, (mem_nonunits_iff.mpr hv'), (eq y v hv).symm⟩
    have hm : m = Ideal.span {y} := by
      refine le_antisymm ?_ (m.span_singleton_le_iff_mem.mpr hy)
      intro t ht
      obtain ⟨u, hu⟩ := H t ht
      have hh : v*t = u*y := mul_left_cancel₀ ha <| calc
        a*(v*t) = b*y*t := by rw [← mul_assoc, ← hv]
        _ = b*t*y := by ring
        _ = a*(u*y) := by rw [hu, mul_assoc]
      exact (Ideal.unit_mul_mem_iff_mem _ hvu).mp (hh ▸ Ideal.mem_span_singleton'.mpr ⟨u, rfl⟩)
    have hheight : m.height ≤ 1 := hm ▸ Ideal.height_span_singleton_le_one (show ¬ IsUnit y from hy)
    exact False.elim ((by decide : ¬ (2 : ℕ∞) ≤ 1) (dim ▸ hheight))

private theorem saturation_powers (dim : (maximalIdeal R).height = 2) {a : R}
    (ha : a ≠ 0) (ham : a ∈ maximalIdeal R) (n : ℕ) {b : R}
    (H : ∀ t ∈ maximalIdeal R ^ n, a ∣ b*t) : a ∣ b := by
  induction n generalizing b with
  | zero => simpa using H 1 (by simp)
  | succ n ih =>
    apply principal_saturated_at_closedPoint dim ha ham
    intro t ht
    apply ih
    intro v hv
    have H' := H (v*t) (pow_succ (maximalIdeal R) n ▸ Ideal.mul_mem_mul hv ht)
    simpa [mul_assoc, mul_comm, mul_left_comm] using H'

/-- Membership in a principal ideal can be tested at its minimal primes. The local
membership witnesses are written as denominators outside the prime. -/
theorem dvd_of_dvd_at_components (dim : (maximalIdeal R).height = 2) {a b : R}
    (ha : a ≠ 0) (ham : a ∈ maximalIdeal R)
    (H : ∀ p ∈ (Ideal.span {a}).minimalPrimes, ∃ t ∉ p, a ∣ b*t) : a ∣ b := by
  let m := maximalIdeal R
  let D : Ideal R := Submodule.comap (LinearMap.mulLeft R b) (Ideal.span {a})
  have memD (t : R) : t ∈ D ↔ a ∣ b*t := Ideal.mem_span_singleton
  have haD : Ideal.span {a} ≤ D := D.span_singleton_le_iff_mem.mpr ((memD a).mpr (dvd_mul_left _ _))
  have hmD : m ≤ D.radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro p hp
    have : p.IsPrime := hp.2
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (haD.trans hp.1)
    have : q.IsPrime := hq.1.1
    have q0 : (⊥ : Ideal R) < q := bot_lt_iff_ne_bot.mpr fun h =>
      ha (by simpa only [h, Ideal.mem_bot] using hq.1.2 (Ideal.mem_span_singleton_self a))
    obtain ⟨t, htn, htd⟩ := H q hq
    have qp : q < p := lt_of_le_not_ge hqp (fun h => htn (h (hp.1 ((memD t).mpr htd))))
    by_contra hmp
    have pm : p < m := lt_of_le_not_ge (le_maximalIdeal_of_isPrime p) hmp
    have h1 : (1 : ℕ∞) ≤ q.height := by simpa using Ideal.height_add_one_le_of_lt_of_isPrime q0
    have h2 : (2 : ℕ∞) ≤ p.height :=
      (add_le_add h1 (le_refl 1)).trans (Ideal.height_add_one_le_of_lt_of_isPrime qp)
    have h3 : (3 : ℕ∞) ≤ m.height :=
      (add_le_add h2 (le_refl 1)).trans (Ideal.height_add_one_le_of_lt_of_isPrime pm)
    exact (by decide : ¬ (3 : ℕ∞) ≤ 2) (h3.trans_eq dim)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hmD (IsNoetherian.noetherian _)
  exact saturation_powers dim ha ham n (fun t ht => (memD t).mp (hn ht))

/-- If the principal ideal is radical at all of its components, it is radical. -/
theorem principal_radical_of_generically_radical (dim : (maximalIdeal R).height = 2) {a : R}
    (ha : a ≠ 0) (ham : a ∈ maximalIdeal R)
    (H : ∀ p : Ideal R, ∀ h : p ∈ (Ideal.span {a}).minimalPrimes,
      letI := h.1.1
      ((Ideal.span {a}).map (algebraMap R (Localization.AtPrime p))).IsRadical) :
    (Ideal.span {a}).IsRadical := by
  intro b hb
  obtain ⟨n, hn⟩ := hb
  apply Ideal.mem_span_singleton.mpr (dvd_of_dvd_at_components dim ha ham ?_)
  intro p hp
  have := hp.1.1
  let j := algebraMap R (Localization.AtPrime p)
  have he : j b ∈ (Ideal.span {a}).map j := H p hp ⟨n, by rw [← map_pow]; exact Ideal.mem_map_of_mem j hn⟩
  obtain ⟨⟨⟨u, hu⟩, ⟨t, ht⟩⟩, hm⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl _).mp he
  have eq : b*t=u := IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
    ((map_mul j b t).trans hm)
  exact ⟨t, ht, Ideal.mem_span_singleton.mp (eq ▸ hu)⟩

end Resolution.Lipman
end LipmanNormalDivisors

/- Testing multiplicity one on a height-one component by its second symbolic power. -/
noncomputable section LipmanSimpleComponent
namespace Resolution.Lipman
open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable (p : Ideal R) [hp : p.IsPrime]

def secondSymbolic : Ideal R := (maximalIdeal (Localization.AtPrime p) ^ 2).comap
  (algebraMap R (Localization.AtPrime p))

theorem secondSymbolic_le : secondSymbolic p ≤ p := by
  apply le_trans (b := (maximalIdeal (Localization.AtPrime p)).under R)
  · exact Ideal.comap_mono (Ideal.pow_le_self (by decide : 2 ≠ 0))
  · exact (IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime p) p).le

theorem square_le_secondSymbolic : p^2 ≤ secondSymbolic p := by
  apply Ideal.map_le_iff_le_comap.mp
  rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal]

theorem secondSymbolic_lt (height : p.height = 1) : secondSymbolic p < p := by
  refine lt_of_le_not_ge (secondSymbolic_le p) fun back => ?_
  have h := Ideal.map_le_iff_le_comap.mpr back
  change p.map (algebraMap R (Localization.AtPrime p)) ≤ maximalIdeal _ ^ 2 at h
  rw [IsLocalization.AtPrime.map_eq_maximalIdeal] at h
  apply (maximalIdeal_sq_lt_of_ringKrullDim_ne_zero (R := Localization.AtPrime p) ?_).not_ge h
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), height]
  decide

theorem mul_notMem_secondSymbolic {s t : R} (hs : s ∉ p) (ht : t ∉ secondSymbolic p) :
    s*t ∉ secondSymbolic p := by
  let j := algebraMap R (Localization.AtPrime p)
  have hu : IsUnit (j s) := (IsLocalization.AtPrime.isUnit_to_map_iff _ p s).mpr hs
  change j (s*t) ∉ maximalIdeal _ ^ 2
  rw [map_mul, Ideal.unit_mul_mem_iff_mem _ hu]
  exact ht

theorem localized_principal_eq [IsIntegrallyClosed R] (height : p.height = 1) {f : R}
    (hfp : f ∈ p) (hf : f ∉ secondSymbolic p) :
    (Ideal.span {f}).map (algebraMap R (Localization.AtPrime p)) = maximalIdeal _ := by
  let S := Localization.AtPrime p
  let j := algebraMap R S
  have : Ring.KrullDimLE 1 S := Ring.krullDimLE_iff.mpr (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p S, height]; rfl)
  have : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization S p.primeCompl p.primeCompl_le_nonZeroDivisors
  have : Ring.DimensionLEOne S := ⟨fun {I} hI hp => (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹Ring.KrullDimLE 1 S›) I hI hp⟩
  have : IsDedekindRing S := {}
  obtain ⟨v, hv⟩ := (maximalIdeal_isPrincipal_of_isDedekindDomain (R := S)).principal
  have hfm : j f ∈ maximalIdeal S := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p S]
    exact Ideal.mem_map_of_mem j hfp
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (hv ▸ hfm)
  have ht' : IsUnit t := by
    by_contra hn
    apply hf
    change j f ∈ maximalIdeal S ^ 2
    rw [ht, pow_two]
    exact Ideal.mul_mem_mul (hv ▸ Ideal.mem_span_singleton_self v) (show t ∈ maximalIdeal S from hn)
  rw [Ideal.map_span, Set.image_singleton, hv]
  change Ideal.span {j f} = Ideal.span {v}
  rw [ht, Ideal.span_singleton_mul_right_unit ht' _]

end Resolution.Lipman
end LipmanSimpleComponent

/- Simultaneous perturbation to multiplicity one at finitely many height-one components. -/
noncomputable section LipmanComponentPerturbation
namespace Resolution.Lipman
open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
variable {ι : Type*} [Fintype ι] (P : ι → Ideal R) [hp : ∀ i, (P i).IsPrime]
  (height : ∀ i, (P i).height = 1) (inc : ∀ i j, i ≠ j → ¬ P i ≤ P j)
  (nm : ∀ i, ¬ maximalIdeal R ≤ P i)

private theorem inf_avoids (q : Ideal R) [hq : q.IsPrime] (B : ι → Ideal R) (s : Finset ι)
    (h : ∀ j ∈ s, ¬ B j ≤ q) : ¬ s.inf B ≤ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hq.ne_top
  | @insert j s hj ih =>
    rw [Finset.inf_insert, hq.inf_le]
    exact not_or.mpr ⟨h j (Finset.mem_insert_self ..), ih (fun i hi => h i (Finset.mem_insert_of_mem hi))⟩

include height inc nm in
private theorem isolated_correction (N : ℕ) (i : ι) :
    ∃ b ∈ maximalIdeal R ^ N, b ∈ P i ∧ b ∉ secondSymbolic (P i) ∧
      ∀ j, j ≠ i → b ∈ secondSymbolic (P j) := by
  classical
  let T := Finset.univ.erase i
  let L := maximalIdeal R ^ N ⊓ T.inf (fun j => P j ^ 2)
  have hn : ¬ L ≤ P i := by
    rw [(hp i).inf_le]
    refine not_or.mpr ⟨fun h => nm i (Ideal.IsPrime.le_of_pow_le h), ?_⟩
    exact inf_avoids (P i) _ T (fun j hj h => inc j i (Finset.ne_of_mem_erase hj)
      (Ideal.IsPrime.le_of_pow_le h))
  obtain ⟨t, ht, htn⟩ := SetLike.not_le_iff_exists.mp hn
  obtain ⟨a, ha, han⟩ := SetLike.not_le_iff_exists.mp (secondSymbolic_lt (P i) (height i)).not_ge
  refine ⟨t*a, (maximalIdeal R ^ N).mul_mem_right a ht.1, (P i).mul_mem_left t ha,
    mul_notMem_secondSymbolic (P i) htn han, ?_⟩
  intro j hj
  have H := Finset.inf_le (f := fun j => P j ^ 2) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  exact (secondSymbolic (P j)).mul_mem_right a (square_le_secondSymbolic _ (H ht.2))

include height inc nm in
theorem perturb_components (N : ℕ) (f : R) (hf : ∀ i, f ∈ P i) :
    ∃ h ∈ maximalIdeal R ^ N, (∀ i, h ∈ P i) ∧ ∀ i, f+h ∉ secondSymbolic (P i) := by
  classical
  choose b bm bp bs bo using isolated_correction P height inc nm N
  let v (i : ι) := if f ∈ secondSymbolic (P i) then b i else 0
  have oth (i j : ι) (hne : j ≠ i) : v j ∈ secondSymbolic (P i) := by
    dsimp [v]; split_ifs <;> first | exact bo _ _ hne.symm | exact Ideal.zero_mem _
  refine ⟨∑ j, v j, (maximalIdeal R ^ N).sum_mem fun j _ => ?_, fun i => (P i).sum_mem fun j _ => ?_, ?_⟩
  · dsimp [v]; split_ifs <;> first | exact bm _ | exact Ideal.zero_mem _
  · by_cases eq : j = i
    · subst j; dsimp [v]; split_ifs <;> first | exact bp _ | exact Ideal.zero_mem _
    · exact secondSymbolic_le _ (oth i j eq)
  · intro i
    let J := secondSymbolic (P i)
    have hrest : ∑ j ∈ Finset.univ.erase i, v j ∈ J := J.sum_mem fun j hj => oth i j (Finset.ne_of_mem_erase hj)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← add_assoc]
    by_cases H : f ∈ secondSymbolic (P i)
    · change f + _ + (if f ∈ secondSymbolic (P i) then b i else 0) ∉ J
      rw [if_pos H, J.add_mem_iff_right (J.add_mem H hrest)]
      exact bs i
    · change f + _ + (if f ∈ secondSymbolic (P i) then b i else 0) ∉ J
      rw [if_neg H, add_zero, J.add_mem_iff_left hrest]
      exact H

end Resolution.Lipman
end LipmanComponentPerturbation

/- A reduced principal divisor containing any given principal curve on
a normal two-dimensional local scheme (Stacks, Tag 0AXI). -/
noncomputable section LipmanReducedDivisor
namespace Resolution.Lipman
open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

private abbrev components (a : R) := (Ideal.span {a}).minimalPrimes

theorem height_of_principal_component {a : R} (ha : a ≠ 0) {q : Ideal R} (hq : q ∈ components a) :
    q.height = 1 := by
  have : q.IsPrime := hq.1.1
  have q0 : (⊥ : Ideal R) < q := bot_lt_iff_ne_bot.mpr fun h =>
    ha (by simpa only [h, Ideal.mem_bot] using hq.1.2 (Ideal.mem_span_singleton_self a))
  exact le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq)
    (by simpa using Ideal.height_add_one_le_of_lt_of_isPrime q0)

private theorem component_of_height_one {a : R} (ha : a ≠ 0) (q : Ideal R) [q.IsPrime]
    (height : q.height = 1) (haq : a ∈ q) : q ∈ components a := by
  refine ⟨⟨inferInstance, q.span_singleton_le_iff_mem.mpr haq⟩, fun p hp hpq => ?_⟩
  have : p.IsPrime := hp.1
  have p0 : (⊥ : Ideal R) < p := bot_lt_iff_ne_bot.mpr fun h =>
    ha (by simpa only [h, Ideal.mem_bot] using hp.2 (Ideal.mem_span_singleton_self a))
  by_contra hn
  have h1 : (1 : ℕ∞) ≤ p.height := by simpa using Ideal.height_add_one_le_of_lt_of_isPrime p0
  have h2 : (2 : ℕ∞) ≤ q.height := (add_le_add h1 (le_refl 1)).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge hpq hn))
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (h2.trans_eq height)

private theorem preserve_components {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (mem : ∀ q ∈ components a, b ∈ q) : components a ⊆ components b := by
  intro q hq
  have := hq.1.1
  exact component_of_height_one hb q (height_of_principal_component ha hq) (mem q hq)

variable [IsLocalRing R] [IsIntegrallyClosed R]

/-- Every nonzero nonunit divides a power of an element defining a reduced curve. -/
theorem exists_reduced_multiple (dim : (maximalIdeal R).height = 2) {a : R}
    (ha : a ≠ 0) (ham : a ∈ maximalIdeal R) :
    ∃ c : R, c ≠ 0 ∧ c ∈ maximalIdeal R ∧ IsReduced (R ⧸ Ideal.span {c}) ∧ ∃ n : ℕ, a ∣ c^n := by
  classical
  obtain ⟨N, B, bound⟩ := bounded_branches_under_perturbation dim ha ham
  let Good (h : R) := h ∈ maximalIdeal R ^ N ∧ ∀ q ∈ components a, h ∈ q
  let P (k : ℕ) := ∃ h, Good h ∧ (components (a+h)).ncard = k
  have zero_good : Good 0 := ⟨Ideal.zero_mem _, fun q _ => q.zero_mem⟩
  obtain ⟨h, hg, hk⟩ : P (Nat.findGreatest P B) :=
    Nat.findGreatest_spec (P := P) (bound 0 zero_good.1).2 ⟨0, zero_good, rfl⟩
  let d := a+h
  have dn : d ≠ 0 := (bound h hg.1).1
  have maxcount (v : R) (hv : Good v) : (components (a+v)).ncard ≤ (components d).ncard :=
    hk ▸ Nat.le_findGreatest (P := P) (bound v hv.1).2 ⟨v, hv, rfl⟩
  have ad : components a ⊆ components d := preserve_components ha dn fun q hq =>
    q.add_mem (hq.1.2 (Ideal.mem_span_singleton_self _)) (hg.2 q hq)
  let S := components d
  letI : Fintype S := ((Ideal.span {d}).finite_minimalPrimes_of_isNoetherianRing R).fintype
  let Q (i : S) : Ideal R := i.val
  letI (i : S) : (Q i).IsPrime := i.property.1.1
  have height (i : S) : (Q i).height = 1 := height_of_principal_component dn i.property
  have inc (i j : S) (ne : i ≠ j) (ij : Q i ≤ Q j) : False :=
    ne (Subtype.ext (le_antisymm ij (j.property.2 i.property.1 ij)))
  have nm (i : S) (t : maximalIdeal R ≤ Q i) : False := by
    have eq := le_antisymm (le_maximalIdeal_of_isPrime (Q i)) t
    exact (by decide : (2 : ℕ∞) ≠ 1) (dim.symm.trans ((congrArg Ideal.height eq).symm.trans (height i)))
  obtain ⟨t, tm, tp, simple⟩ := perturb_components Q height inc nm N d
    (fun i => i.property.1.2 (Ideal.mem_span_singleton_self _))
  have good : Good (h+t) := ⟨(maximalIdeal R ^ N).add_mem hg.1 tm,
    fun q hq => q.add_mem (hg.2 q hq) (tp ⟨q, ad hq⟩)⟩
  let c := d+t
  have cn : c ≠ 0 := by simpa [c, d, add_assoc] using (bound _ good.1).1
  have mem (q) (hq : q ∈ components d) : c ∈ q :=
    q.add_mem (hq.1.2 (Ideal.mem_span_singleton_self _)) (tp ⟨q,hq⟩)
  have incl := preserve_components dn cn mem
  have eq : components d = components c := Set.eq_of_subset_of_ncard_le incl
    (by simpa [c,d,add_assoc] using maxcount _ good)
    ((Ideal.span {c}).finite_minimalPrimes_of_isNoetherianRing R)
  obtain ⟨q, hq, qm⟩ := Ideal.exists_minimalPrimes_le ((maximalIdeal R).span_singleton_le_iff_mem.mpr ham)
  have cm := qm (mem q (ad hq))
  have rad : (Ideal.span {c}).IsRadical := by
    apply principal_radical_of_generically_radical dim cn cm
    intro p hp
    have : p.IsPrime := hp.1.1
    have pd : p ∈ components d := eq.symm ▸ hp
    rw [localized_principal_eq p (height ⟨p,pd⟩) (hp.1.2 (Ideal.mem_span_singleton_self _)) (simple ⟨p,pd⟩)]
    exact (maximalIdeal.isMaximal _).isPrime.isRadical
  have ca : c ∈ (Ideal.span {a}).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    exact Submodule.mem_sInf.mpr fun q hq => mem q (ad hq)
  obtain ⟨n, hn⟩ := ca
  exact ⟨c, cn, cm, (Ideal.isRadical_iff_quotient_reduced _).mp rad, n, Ideal.mem_span_singleton.mp hn⟩

end Resolution.Lipman
end LipmanReducedDivisor

/- The reduction to reduced curves in the uniform cohomological torsion estimate. -/
noncomputable section LipmanReducedBound
namespace Resolution.Lipman
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry IsLocalRing Opposite
universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [IsLocalRing R] [IsIntegrallyClosed R]

/-- Stacks 0AXH. The curve can be chosen to pass through the closed point even if
the prescribed set of components is empty. -/
theorem exists_reduced_curve_through (dim : (maximalIdeal R).height = 2)
    (S : Finset (Ideal R)) (prime : ∀ p ∈ S, p.IsPrime) (height : ∀ p ∈ S, p.height = 1) :
    ∃ c : R, c ≠ 0 ∧ c ∈ maximalIdeal R ∧ IsReduced (R ⧸ Ideal.span {c}) ∧ ∀ p ∈ S, c ∈ p := by
  classical
  have pm (p : Ideal R) (hp : p ∈ S) : ∃ t ∈ p, t ≠ (0 : R) := by
    rw [← Submodule.ne_bot_iff]
    intro eq
    simpa [eq] using height p hp
  have mm : ∃ x ∈ maximalIdeal R, x ≠ (0 : R) := by
    rw [← Submodule.ne_bot_iff]
    intro eq
    simpa [eq] using dim
  obtain ⟨x, xm, xn⟩ := mm
  choose v vm vn using pm
  let a := x * ∏ p ∈ S.attach, v p p.property
  have an : a ≠ 0 := mul_ne_zero xn (Finset.prod_ne_zero_iff.mpr fun p _ => vn _ p.property)
  have am : a ∈ maximalIdeal R := (maximalIdeal R).mul_mem_right _ xm
  obtain ⟨c, cn, cm, red, n, dv⟩ := exists_reduced_multiple dim an am
  refine ⟨c, cn, cm, red, fun p hp => ?_⟩
  have ap : a ∈ p := p.mul_mem_left _ (p.prod_mem (S.mem_attach ⟨p,hp⟩) (vm p hp))
  exact (prime p hp).mem_of_pow_mem n (p.mem_of_dvd dv ap)

attribute [local instance] HasExt.standard

abbrev divisorCokernel {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (a : R) :=
  (divisorModule X (baseToGlobal f) a).obj.obj (op (⊤ : X.Opens)) ⧸
    LinearMap.range (baseDivisorSections f a)

/-- The single reduced curve and exponent depend only on the base element. For every
integral modification, its divisor cokernel bounds the cokernel for the original element. -/
theorem exists_reduced_cokernel_bound (dim : (maximalIdeal R).height = 2) {a : R}
    (an : a ≠ 0) (am : a ∈ maximalIdeal R) :
    ∃ (c : R) (n : ℕ), c ≠ 0 ∧ c ∈ maximalIdeal R ∧ IsReduced (R ⧸ Ideal.span {c}) ∧
      ∀ (X : Scheme.{u}) [IsIntegral X] (f : X ⟶ Spec (.of R)) [UniversallyClosed f],
        Scheme.BirationalOver f (𝟙 _) →
        Module.length R (divisorCokernel f a) ≤ n • Module.length R (divisorCokernel f c) := by
  obtain ⟨c, cn, cm, red, n, dv⟩ := exists_reduced_multiple dim an am
  refine ⟨c, n, cn, cm, red, fun X _ f _ bir => ?_⟩
  rw [(modificationDivisorTorsion f bir a an).length_eq, (modificationDivisorTorsion f bir c cn).length_eq]
  exact torsionLength_le_of_dvd_pow _ dv

end Resolution.Lipman
end LipmanReducedBound

/- Finite length of the normalization quotient for a curve.
The argument applies more generally to any finite subalgebra of its total fraction ring. -/
noncomputable section LipmanCurveNormalization
namespace Resolution.Lipman
open scoped nonZeroDivisors

variable {R : Type*} [CommRing R]

theorem quotient_dim_le_of_regular {n : ℕ} (dim : ringKrullDim R ≤ (n : WithBot ℕ∞) + 1)
    {r : R} (reg : r ∈ R⁰) : ringKrullDim (R ⧸ Ideal.span {r}) ≤ n := by
  have H := (ringKrullDim_quotient_succ_le_of_nonZeroDivisor reg).trans dim
  generalize he : ringKrullDim (R ⧸ Ideal.span {r}) = k at H ⊢
  cases k with
  | bot => exact bot_le
  | coe k =>
    change (↑(k+1) : WithBot ℕ∞) ≤ ↑((n : ℕ∞)+1) at H
    exact WithBot.coe_le_coe.mpr ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (WithBot.coe_le_coe.mp H))

variable (K : Type*) [CommRing K] [Algebra R K] [IsLocalization R⁰ K]

/-- A common denominator annihilates the finite birational extension modulo scalars. -/
theorem finite_overring_denominator (B : Subalgebra R K) [Module.Finite R B] :
    ∃ r ∈ R⁰, Module.IsTorsionBy R (B ⧸ (Algebra.linearMap R B).range) r := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := B)
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ (fun i => (v i : K))
  refine ⟨r, r.property, (Module.isTorsionBy_quotient_iff _ _).mpr ?_⟩
  let L := (Algebra.linearMap R B).range.comap ((r : R) • LinearMap.id)
  have incl : Submodule.span R (Set.range v) ≤ L := Submodule.span_le.mpr <| by
    rintro _ ⟨i,rfl⟩
    obtain ⟨a, ha⟩ := hr i
    exact ⟨a, Subtype.ext ha⟩
  exact fun b => incl (hv ▸ Submodule.mem_top) 

variable [IsNoetherianRing R]

/-- For any finite overring in the total fraction ring of a Noetherian ring of dimension
at most one, the quotient by the original ring has finite length. -/
theorem finite_overring_quotient_length (B : Subalgebra R K) [Module.Finite R B]
    (dim : ringKrullDim R ≤ 1) : Module.length R (B ⧸ (Algebra.linearMap R B).range) ≠ ⊤ := by
  let C := B ⧸ (Algebra.linearMap R B).range
  obtain ⟨r, reg, tor⟩ := finite_overring_denominator K B
  let I := Ideal.span {r}
  let tor' : Module.IsTorsionBySet R C I := (Module.isTorsionBySet_span_singleton_iff r).mpr tor
  letI := tor'.module
  have : Ring.KrullDimLE 0 (R ⧸ I) := Ring.krullDimLE_iff.mpr
    (quotient_dim_le_of_regular (n := 0) (by simpa using dim) reg)
  have : IsArtinianRing (R ⧸ I) := isArtinianRing_iff_krullDimLE_zero.mpr inferInstance
  have : Module.Finite (R ⧸ I) C := Module.Finite.of_restrictScalars_finite R _ _
  change Module.length R C ≠ ⊤
  rw [Module.length_eq_of_surjective (R := R ⧸ I) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

end Resolution.Lipman
end LipmanCurveNormalization

/- The normalization gives the uniform bound as soon as evaluation of divisor
sections in the total fraction ring of the base curve is injective. -/
noncomputable section LipmanDivisorNormalization
namespace Resolution.Lipman
open CategoryTheory AlgebraicGeometry IsLocalRing Opposite
open scoped nonZeroDivisors
universe u

variable {A : Type u} [CommRing A]

/-- Passing to the quotient by two compatible images preserves injectivity. -/
theorem length_coker_le_of_compatible {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (p : A →ₗ[A] M) (q : A →ₗ[A] N) (i : M →ₗ[A] N)
    (hi : Function.Injective i) (h : ∀ a, i (p a) = q a) :
    Module.length A (M ⧸ p.range) ≤ Module.length A (N ⧸ q.range) := by
  have eq : q.range.comap i = p.range := by
    ext x
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, hi ((h a).trans ha)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, (h a).symm⟩
  let f := p.range.mapQ q.range i eq.ge
  apply Module.length_le_of_injective f
  rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, eq]
  apply le_antisymm _ bot_le
  rintro _ ⟨x, hx, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

theorem integral_baseToGlobal {X : Scheme.{u}} (p : X ⟶ Spec (.of A)) [UniversallyClosed p] :
    (baseToGlobal p).IsIntegral := by
  apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
  exact isIntegral_appTop_of_universallyClosed p

/-- Injective evaluation of sections on a proper scheme over a curve bounds the
cokernel of its scalars by the single module given by the normalization. -/
theorem cokernel_length_le_normalization {X : Scheme.{u}} (p : X ⟶ Spec (.of A)) [UniversallyClosed p]
    (K : Type u) [CommRing K] [Algebra A K] (ev : Γ(X,⊤) →+* K) (inj : Function.Injective ev)
    (comm : ∀ a, ev (baseToGlobal p a) = algebraMap A K a) :
    letI := (baseToGlobal p).toAlgebra
    Module.length A (Γ(X,⊤) ⧸ (Algebra.linearMap A Γ(X,⊤)).range) ≤
      Module.length A (integralClosure A K ⧸ (Algebra.linearMap A (integralClosure A K)).range) := by
  letI := (baseToGlobal p).toAlgebra
  let e : Γ(X,⊤) →ₐ[A] K := ⟨ev,comm⟩
  let E : Γ(X,⊤) →ₐ[A] integralClosure A K := e.codRestrict _ fun x =>
    (show _root_.IsIntegral A x from integral_baseToGlobal p x).map e
  exact length_coker_le_of_compatible _ _ E.toLinearMap
    (fun _ _ h => inj (congrArg Subtype.val h)) E.commutes

/-- A natural-number bound shared by all proper curves whose sections inject into
the total fraction ring compatibly with the base. -/
theorem normalization_bounds_proper_curves (K : Type u) [CommRing K] [Algebra A K]
    [IsLocalization A⁰ K] [IsNoetherianRing A] [Module.Finite A (integralClosure A K)]
    (dim : ringKrullDim A ≤ 1) :
    ∃ B : ℕ, ∀ {X : Scheme.{u}} (p : X ⟶ Spec (.of A)) [UniversallyClosed p]
      (ev : Γ(X,⊤) →+* K), Function.Injective ev →
      (∀ a, ev (baseToGlobal p a) = algebraMap A K a) →
      letI := (baseToGlobal p).toAlgebra
      Module.length A (Γ(X,⊤) ⧸ (Algebra.linearMap A Γ(X,⊤)).range) ≤ B := by
  let d := Module.length A (integralClosure A K ⧸ (Algebra.linearMap A (integralClosure A K)).range)
  have dn : d ≠ ⊤ := finite_overring_quotient_length K _ dim
  exact ⟨d.toNat, fun p _ ev i c => (cokernel_length_le_normalization p K ev i c).trans_eq
    (ENat.natCast_toNat dn).symm⟩

end Resolution.Lipman
end LipmanDivisorNormalization

/- The finite normalization bound for the actual divisor on a modification. -/
noncomputable section LipmanNormalizationBound
namespace Resolution.Lipman
open CategoryTheory AlgebraicGeometry IsLocalRing Opposite
open scoped nonZeroDivisors
universe u
variable {A : Type u} [CommRing A]

/-- The two scalar cokernels have the same length across a surjective change of base. -/
theorem length_scalars_of_surjection (C B : Type u) [CommRing C] [CommRing B]
    [Algebra A C] [Algebra C B] [Algebra A B] [IsScalarTower A C B]
    (surj : Function.Surjective (algebraMap A C)) :
    Module.length A (B ⧸ (Algebra.linearMap A B).range) =
      Module.length C (B ⧸ (Algebra.linearMap C B).range) := by
  let L := (Algebra.linearMap C B).range
  have eq : (Algebra.linearMap A B).range = L.restrictScalars A := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨algebraMap A C a, (IsScalarTower.algebraMap_apply A C B a).symm⟩
    · rintro ⟨c,rfl⟩
      obtain ⟨a, rfl⟩ := surj c
      exact ⟨a, IsScalarTower.algebraMap_apply A C B a⟩
  exact ((Submodule.quotEquivOfEq _ _ eq).trans (Submodule.Quotient.restrictScalarsEquiv A L)).length_eq.trans
    (Module.length_eq_of_surjective surj)

variable [IsDomain A] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of A)) (a : A)
abbrev divisorScheme := (divisorIdeal X (baseToGlobal f) a).subscheme

theorem divisorScalars_eq (t : A) :
    baseDivisorSections f a t = baseToGlobal (divisorMap X (baseToGlobal f) a ≫ f) t := by
  change (divisorMap X (baseToGlobal f) a).appTop (scalarGlobalSections X (baseToGlobal f) t) = _
  rw [scalarGlobalSections_apply]
  unfold baseToGlobal
  rw [Scheme.Hom.comp_appTop]
  rfl

theorem normalization_bounds_divisor (K : Type u) [CommRing K]
    [Algebra (A ⧸ Ideal.span {a}) K] [Algebra A K] [IsScalarTower A (A ⧸ Ideal.span {a}) K]
    [UniversallyClosed f] (ev : Γ(divisorScheme f a,⊤) →+* K) (inj : Function.Injective ev)
    (comm : ∀ t, ev (baseDivisorSections f a t) = algebraMap A K t) :
    Module.length A (divisorCokernel f a) ≤ Module.length (A ⧸ Ideal.span {a})
      (integralClosure (A ⧸ Ideal.span {a}) K ⧸
        (Algebra.linearMap (A ⧸ Ideal.span {a}) (integralClosure (A ⧸ Ideal.span {a}) K)).range) := by
  let C := A ⧸ Ideal.span {a}
  let B := integralClosure C K
  let g := divisorMap X (baseToGlobal f) a ≫ f
  let coeff : A →+* Γ(divisorScheme f a,⊤) :=
    ((pushCoeff (divisorMap X (baseToGlobal f) a) (globalCoefficient X (baseToGlobal f))).app (op ⊤)).hom
  have coeff_eq (t : A) : coeff t = baseToGlobal g t := by
    change (divisorMap X (baseToGlobal f) a).appTop (restrictTop X ⊤ (baseToGlobal f t)) = _
    rw [← divisorScalars_eq f a t]
    change _ = (divisorMap X (baseToGlobal f) a).appTop (scalarGlobalSections X (baseToGlobal f) t)
    rw [scalarGlobalSections_apply]
    exact congrArg _ (ConcreteCategory.congr_hom (X.presheaf.map_id (op ⊤)) (baseToGlobal f t))
  letI : Algebra A Γ(divisorScheme f a,⊤) := coeff.toAlgebra
  have integ : coeff.IsIntegral := (RingHom.ext coeff_eq) ▸ integral_baseToGlobal g
  let E : Γ(divisorScheme f a,⊤) →ₐ[A] K := ⟨ev, fun t => by
    change ev (coeff t) = _
    rw [coeff_eq, ← divisorScalars_eq f a t, comm]⟩
  have im (x : Γ(divisorScheme f a,⊤)) : E x ∈ B :=
    ((show _root_.IsIntegral A x from integ x).map E).tower_top
  let i : Γ(divisorScheme f a,⊤) →ₗ[A] B :=
    { toFun := fun x => ⟨E x, im x⟩
      map_add' := fun x y => Subtype.ext (map_add E x y)
      map_smul' := fun t x => Subtype.ext (E.toLinearMap.map_smul t x) }
  exact (length_coker_le_of_compatible (baseDivisorSections f a) (Algebra.linearMap A B) i
    (fun _ _ h => inj (congrArg Subtype.val h)) (fun t => Subtype.ext (comm t))).trans_eq
    (length_scalars_of_surjection C B Ideal.Quotient.mk_surjective)

end Resolution.Lipman
end LipmanNormalizationBound

/- Reduction of Stacks 0AXJ to injectivity of evaluation at the generic points
of a reduced divisor and finiteness of its normalization. -/
noncomputable section LipmanUniformReduction
namespace Resolution.Lipman
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry IsLocalRing
open scoped nonZeroDivisors
universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsIntegrallyClosed A]

abbrev curveRing (c : A) := A ⧸ Ideal.span {c}
abbrev curveFractions (c : A) := FractionRing (curveRing c)

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
/-- The remaining geometric input on a modification for a reduced base curve. -/
def HasDivisorEvaluation (c : A) : Prop :=
  ∃ ev : Γ(divisorScheme f c,⊤) →+* curveFractions c, Function.Injective ev ∧
    ∀ t, ev (baseDivisorSections f c t) = algebraMap A (curveFractions c) t

attribute [local instance] HasExt.standard

/-- Under the normalization and evaluation hypotheses for reduced principal curves, the
divisor cokernels have uniformly bounded length on all normal modifications (Stacks 0AXJ). -/
theorem uniform_cokernel_bound_of_divisor_evaluation
    (dim : (maximalIdeal A).height = 2)
    (norm : ∀ c ∈ maximalIdeal A, c ≠ 0 → IsReduced (curveRing c) →
      Module.Finite (curveRing c) (integralClosure (curveRing c) (curveFractions c)))
    (eval : ∀ c ∈ maximalIdeal A, c ≠ 0 → IsReduced (curveRing c) →
      ∀ {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ Spec (.of A)) [UniversallyClosed p],
        Scheme.BirationalOver p (𝟙 _) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
          HasDivisorEvaluation p c) (a : A) (an : a ≠ 0) :
    ∃ B : ℕ, ∀ {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ Spec (.of A)) [UniversallyClosed p],
      Scheme.BirationalOver p (𝟙 _) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
        Module.length A (divisorCokernel p a) ≤ B := by
  by_cases am : a ∈ maximalIdeal A
  · obtain ⟨c,n,cn,cm,red,reduce⟩ := exists_reduced_cokernel_bound dim an am
    have := norm c cm cn red
    have cd : ringKrullDim (curveRing c) ≤ 1 := quotient_dim_le_of_regular (n := 1) (by
      rw [← maximalIdeal_height_eq_ringKrullDim, dim]; rfl) (mem_nonZeroDivisors_of_ne_zero cn)
    let L := Module.length (curveRing c) (integralClosure (curveRing c) (curveFractions c) ⧸
      (Algebra.linearMap (curveRing c) (integralClosure (curveRing c) (curveFractions c))).range)
    have fin : L ≠ ⊤ := finite_overring_quotient_length (curveFractions c) _ cd
    refine ⟨n * L.toNat, fun {Y} _ p _ bir normal => ?_⟩
    obtain ⟨ev, inj, w⟩ := eval c cm cn red p bir normal
    have le : Module.length A (divisorCokernel p c) ≤ L := normalization_bounds_divisor p c _ ev inj w
    have le' := (reduce Y p bir).trans (nsmul_le_nsmul_right le n)
    simpa [nsmul_eq_mul, Nat.cast_mul, ENat.natCast_toNat fin] using le'
  · refine ⟨0, fun {Y} _ p _ bir _ => ?_⟩
    rw [(modificationDivisorTorsion p bir a an).length_eq]
    have hu : IsUnit a := not_not.mp am
    have hz : Submodule.torsionBy A (firstCohomology Y A (structureModule Y (baseToGlobal p))) a = ⊥ := by
      apply le_antisymm _ bot_le
      exact (Submodule.torsionBy_le_torsionBy_of_dvd a 1 hu.dvd).trans_eq Submodule.torsionBy_one
    rw [hz, Module.length_bot, Nat.cast_zero]

end Resolution.Lipman
end LipmanUniformReduction

/- Finiteness of the normalization of a reduced ring follows from the
corresponding finiteness on its finitely many components. -/
noncomputable section LipmanComponentNormalization
namespace Resolution.Lipman
open scoped nonZeroDivisors
variable (R : Type*) [CommRing R] [IsReduced R]
abbrev MinComponent := minimalPrimes R
abbrev componentRing (p : MinComponent R) := R ⧸ p.val
instance (p : MinComponent R) : IsDomain (componentRing R p) :=
  have : p.val.IsPrime := p.property.1.1
  Ideal.Quotient.isDomain _
abbrev componentField (p : MinComponent R) := FractionRing (componentRing R p)
abbrev componentClosure (p : MinComponent R) := integralClosure (componentRing R p) (componentField R p)

def componentScalars : R →+* ∀ p : MinComponent R, componentField R p :=
  RingHom.pi fun p => algebraMap R (componentField R p)

theorem componentScalars_injective : Function.Injective (componentScalars R) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro r hr
  have int : r ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr fun p hp => by
    let i : MinComponent R := ⟨p,hp⟩
    have H := congrFun hr i
    change algebraMap (componentRing R i) (componentField R i) (Ideal.Quotient.mk p r) = 0 at H
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((IsFractionRing.to_map_eq_zero_iff).mp H)
  change r ∈ sInf (⊥ : Ideal R).minimalPrimes at int
  rw [Ideal.sInf_minimalPrimes] at int
  change r ∈ nilradical R at int
  rw [nilradical_eq_zero] at int
  exact int

def componentFractions (K : Type*) [CommRing K] [Algebra R K] [IsLocalization R⁰ K] :
    K →ₐ[R] ∀ p : MinComponent R, componentField R p := by
  have units (b : R⁰) : IsUnit (componentScalars R b) := Pi.isUnit_iff.mpr fun p => by
    apply isUnit_iff_ne_zero.mpr
    change algebraMap (componentRing R p) (componentField R p) (Ideal.Quotient.mk p.val b) ≠ 0
    exact fun h => notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
      (Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.to_map_eq_zero_iff.mp h)) p.property b.property
  exact ⟨IsLocalization.lift units, fun r => IsLocalization.lift_eq _ _⟩

theorem componentFractions_injective (K : Type*) [CommRing K] [Algebra R K] [IsLocalization R⁰ K] :
    Function.Injective (componentFractions R K) := by
  change Function.Injective (componentFractions R K).toRingHom
  rw [IsLocalization.injective_iff_map_algebraMap_eq R⁰ (componentFractions R K).toRingHom]
  intro x y
  change algebraMap R K x = algebraMap R K y ↔
    componentFractions R K (algebraMap R K x) = componentFractions R K (algebraMap R K y)
  rw [AlgHom.commutes, AlgHom.commutes, (IsLocalization.injective K (le_refl R⁰)).eq_iff]
  exact (componentScalars_injective R).eq_iff.symm

theorem finite_normalization_of_components [IsNoetherianRing R]
    (K : Type*) [CommRing K] [Algebra R K] [IsLocalization R⁰ K]
    (fin : ∀ p : MinComponent R, Module.Finite (componentRing R p) (componentClosure R p)) :
    Module.Finite R (integralClosure R K) := by
  letI : Finite (MinComponent R) := (minimalPrimes.finite_of_isNoetherianRing (R := R)).to_subtype
  have (p : MinComponent R) : Module.Finite R (componentClosure R p) :=
    Module.Finite.trans (componentRing R p) _
  let f := componentFractions R K
  let g (p : MinComponent R) := (Pi.evalAlgHom R (fun p => componentField R p) p).comp f
  let F : integralClosure R K →ₗ[R] ∀ p : MinComponent R, componentClosure R p :=
    LinearMap.pi fun p =>
      { toFun := fun x => ⟨g p x, (x.property.map (g p)).tower_top⟩
        map_add' := fun x y => Subtype.ext (map_add (g p) _ _)
        map_smul' := fun r x => Subtype.ext ((g p).toLinearMap.map_smul r _) }
  apply Module.Finite.of_injective F
  intro x y h
  apply Subtype.ext
  apply componentFractions_injective R K
  exact funext fun p => congrArg Subtype.val (congrFun h p)

end Resolution.Lipman
end LipmanComponentNormalization

/- Localization preserves module-finiteness of integral closure. -/
noncomputable section LipmanLocalizedNormalization
namespace Resolution.Lipman
open scoped nonZeroDivisors

variable {D : Type*} [CommRing D] (R K : Type*) [CommRing R] [CommRing K] [Algebra D R]
    [Algebra D K] [Algebra R K] [IsScalarTower D R K]

theorem finite_normalization_localization (M : Submonoid D) [IsLocalization M R]
    [Module.Finite D (integralClosure D K)] : Module.Finite R (integralClosure R K) := by
  let j : integralClosure D K →ₗ[D] integralClosure R K :=
    { toFun := fun x => ⟨x, x.property.tower_top⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := D) (M := integralClosure D K)
  let W := Submodule.span R (Set.range (j ∘ v))
  have base : ∀ t, j t ∈ W := by
    have le : Submodule.span D (Set.range v) ≤ (W.restrictScalars D).comap j :=
      Submodule.span_le.mpr <| by
        rintro _ ⟨i,rfl⟩
        exact Submodule.subset_span (Set.mem_range_self i)
    exact fun t => le (hv ▸ Submodule.mem_top)
  apply Module.Finite.of_fg_top
  suffices eq : W = ⊤ from eq ▸ Submodule.fg_span (Set.finite_range (j ∘ v))
  apply top_unique
  intro x _
  obtain ⟨s, hs⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M (x : K) x.property
  have H := base ⟨s • (x : K),hs⟩
  apply (W.smul_mem_iff_of_isUnit (r := algebraMap D R s) (IsLocalization.map_units R s)).mp
  convert H using 1
  apply Subtype.ext
  exact (algebraMap_smul R (s : D) (x : K))

end Resolution.Lipman
end LipmanLocalizedNormalization

/- Finiteness of normalization for reduced schemes essentially of finite type over a
field, applied to the reduced-curve step in Lipman's uniform boundedness lemma. -/
noncomputable section LipmanVarietyCurves
namespace Resolution.Lipman
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped nonZeroDivisors
universe u

variable (k R : Type u) [Field k] [CommRing R] [Algebra k R] [ess : Algebra.EssFiniteType k R]

private theorem finite_normalization_localized_domain {D T : Type u} [CommRing D] [IsDomain D]
    [CommRing T] [IsDomain T] [Algebra D T] (M : Submonoid D) [IsLocalization M T]
    [Module.Finite D (integralClosure D (FractionRing D))] :
    Module.Finite T (integralClosure T (FractionRing T)) := by
  let K := FractionRing D
  have reg : M ≤ D⁰ := by
    intro m hm
    apply mem_nonZeroDivisors_of_ne_zero
    intro hz
    have H := IsLocalization.map_units T (⟨m,hm⟩ : M)
    simpa [hz] using H
  let e := Localization.mapToFractionRing K M T reg
  letI : Algebra T K := e.toRingHom.toAlgebra
  have : IsScalarTower D T K := IsScalarTower.of_algebraMap_eq fun t => (e.commutes t).symm
  have : IsFractionRing T K := IsFractionRing.isFractionRing_of_isLocalization M T K reg
  have := finite_normalization_localization T K M
  exact Module.Finite.equiv (IsLocalization.algEquiv T⁰ K (FractionRing T)).mapIntegralClosure.toLinearEquiv

include ess

theorem finite_normalization_essential_domain [IsDomain R] :
    Module.Finite R (integralClosure R (FractionRing R)) := by
  obtain ⟨D,M,hD,loc⟩ := (Algebra.essFiniteType_iff_exists_subalgebra k R).mp ess
  have := Singularity.Algebra.finite_integralClosure k D
  exact finite_normalization_localized_domain M

theorem finite_normalization_essential_reduced [IsReduced R] :
    Module.Finite R (integralClosure R (FractionRing R)) := by
  have := Algebra.EssFiniteType.isNoetherianRing k R
  apply finite_normalization_of_components R
  intro p
  have : Algebra.EssFiniteType k (componentRing R p) := Algebra.EssFiniteType.comp k R _
  exact finite_normalization_essential_domain k (componentRing R p)

variable [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
/-- For local rings essentially of finite type over a field, generic evaluation on the
reduced divisor is the remaining hypothesis in the uniform cokernel bound of Stacks 0AXJ. -/
theorem uniform_cokernel_bound_for_variety
    (dim : (maximalIdeal R).height = 2)
    (eval : ∀ c ∈ maximalIdeal R, c ≠ 0 → IsReduced (curveRing c) →
      ∀ {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ Spec (.of R)) [UniversallyClosed p],
        Scheme.BirationalOver p (𝟙 _) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
          HasDivisorEvaluation p c) (a : R) (an : a ≠ 0) :
    ∃ B : ℕ, ∀ {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ Spec (.of R)) [UniversallyClosed p],
      Scheme.BirationalOver p (𝟙 _) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
        Module.length R (divisorCokernel p a) ≤ B := by
  have := Algebra.EssFiniteType.isNoetherianRing k R
  apply uniform_cokernel_bound_of_divisor_evaluation dim _ eval a an
  intro c _ _ red
  have : Algebra.EssFiniteType k (curveRing c) := Algebra.EssFiniteType.comp k R _
  exact finite_normalization_essential_reduced k (curveRing c)

end Resolution.Lipman
end LipmanVarietyCurves

/- Factoring a valued point through a principal divisor and extending a birational
generic point over a height-one localization of the base. -/
noncomputable section LipmanDivisorPoint
namespace Resolution.Lipman
open CategoryTheory AlgebraicGeometry Opposite
universe u

variable {X Y : Scheme.{u}}
theorem factor_principal_divisor (g : Y ⟶ X) (s : Γ(X,⊤)) (zero : g.appTop s = 0) :
    ∃ k : Y ⟶ (Scheme.IdealSheafData.ofIdealTop (X := X) (Ideal.span {s})).subscheme,
      (k ≫ (Scheme.IdealSheafData.ofIdealTop (X := X) (Ideal.span {s})).subschemeι) = g := by
  let I := Scheme.IdealSheafData.ofIdealTop (X := X) (Ideal.span {s})
  have H : I ≤ g.ker := by
    apply Scheme.IdealSheafData.le_ofIdeals_iff.mpr
    intro U
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]
    change g.app U.val (restrictTop X U.val s) = 0
    have H := ConcreteCategory.congr_hom (g.naturality (homOfLE (show U.val ≤ ⊤ from le_top)).op) s
    change g.app U.val (restrictTop X U.val s) = _ at H
    exact H.trans (by rw [CommRingCat.comp_apply,show g.app ⊤ s = 0 from zero]; exact map_zero _)
  exact ⟨g.toImage ≫ Scheme.IdealSheafData.inclusion H, by simp [Category.assoc]⟩

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
variable [IsIntegral X] (f : X ⟶ Spec (.of A)) [UniversallyClosed f] (bir : Scheme.BirationalOver f (𝟙 _))
variable (p : Ideal A) [hp : p.IsPrime] (height : p.height = 1)

include height in
theorem valuationRing_at_height_one : ValuationRing (Localization.AtPrime p) := by
  let S := Localization.AtPrime p
  have : Ring.KrullDimLE 1 S := Ring.krullDimLE_iff.mpr (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p S,height]; rfl)
  have : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization S p.primeCompl p.primeCompl_le_nonZeroDivisors
  have : Ring.DimensionLEOne S := ⟨fun {I} hI hp => (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹Ring.KrullDimLE 1 S›) I hI hp⟩
  have : IsDedekindRing S := {}
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain S).out 2 1).mp (inferInstance : IsDedekindDomain S)

include bir height in
theorem height_one_point_on_model :
    ∃ v : Spec (.of (Localization.AtPrime p)) ⟶ X,
      (v ≫ f) = Spec.map (CommRingCat.ofHom (algebraMap A (Localization.AtPrime p))) := by
  let V := Localization.AtPrime p
  let K := FractionRing A
  have : ValuationRing V := valuationRing_at_height_one p height
  obtain ⟨g,_,w⟩ := genericPoint_on_birationalModel f bir K
  let S : ValuativeCommSq f :=
    { R := V, K := K, i₁ := g, i₂ := Spec.map (CommRingCat.ofHom (algebraMap A V))
      commSq := ⟨by
        rw [w, ← Spec.map_comp]
        congr 1
        exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq A V K)⟩ }
  have closed : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at closed
  have : S.commSq.HasLift := closed.1 S
  exact ⟨S.commSq.lift,S.commSq.fac_right⟩

end Resolution.Lipman
end LipmanDivisorPoint

/- The total fraction ring of a reduced Noetherian ring as the product of the
fraction fields of its components, with the canonical scalar map. -/
noncomputable section LipmanComponentFractions
namespace Resolution.Lipman
open scoped nonZeroDivisors
variable (R : Type*) [CommRing R] [IsReduced R] [IsNoetherianRing R]

private theorem component_separator [Fintype (MinComponent R)] (i : MinComponent R) :
    ∃ t : R, t ∉ i.val ∧ ∀ j : MinComponent R, j ≠ i → t ∈ j.val := by
  classical
  have one (j : MinComponent R) (ne : j ≠ i) : ∃ t ∈ j.val, t ∉ i.val :=
    SetLike.not_le_iff_exists.mp <| fun ji => ne (Subtype.ext (le_antisymm ji (i.property.2 j.property.1 ji)))
  let v (j : MinComponent R) := if H : j ≠ i then (one j H).choose else 1
  refine ⟨∏ j, v j, ?_, ?_⟩
  · intro H
    obtain ⟨j,_,hj⟩ := i.property.1.1.prod_mem_iff.mp H
    by_cases h : j ≠ i
    · exact (one j h).choose_spec.2 (by simpa [v,h] using hj)
    · exact i.property.1.1.one_notMem (by simpa [v,not_ne_iff.mp h] using hj)
  · intro j h
    exact j.val.prod_mem (Finset.mem_univ j) (by simpa [v,h] using (one j h).choose_spec.1)

theorem componentFractions_surjective (K : Type*) [CommRing K] [Algebra R K] [IsLocalization R⁰ K] :
    Function.Surjective (componentFractions R K) := by
  classical
  letI : Fintype (MinComponent R) := (minimalPrimes.finite_of_isNoetherianRing (R := R)).fintype
  let j (p : MinComponent R) := algebraMap R (componentField R p)
  have zero_iff (p : MinComponent R) (x : R) : j p x = 0 ↔ x ∈ p.val :=
    (IsFractionRing.to_map_eq_zero_iff (R := componentRing R p) (K := componentField R p) (x := Ideal.Quotient.mk p.val x)).trans Ideal.Quotient.eq_zero_iff_mem
  intro y
  have rep (p : MinComponent R) : ∃ a b : R, b ∉ p.val ∧ y p * j p b = j p a := by
    obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (nonZeroDivisors (componentRing R p)) (y p)
    obtain ⟨v,hv⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective (Ideal.Quotient.mk p.val)) a
    obtain ⟨w,hw⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective (Ideal.Quotient.mk p.val)) (b : componentRing R p)
    refine ⟨v,w,fun H => mem_nonZeroDivisors_iff_ne_zero.mp b.property (hw.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr H)), ?_⟩
    change y p * algebraMap (componentRing R p) _ (Ideal.Quotient.mk _ w) =
      algebraMap (componentRing R p) _ (Ideal.Quotient.mk _ v)
    rwa [hw,hv]
  choose a b bn he using rep
  choose t tn vanishes using component_separator R
  let total (w : MinComponent R → R) := ∑ p, t p * w p
  have diag (p : MinComponent R) (w : MinComponent R → R) : j p (total w) = j p (t p) * j p (w p) := by
    dsimp [total]
    rw [map_sum, Finset.sum_eq_single p, map_mul]
    · intro q _ ne
      rw [map_mul, (zero_iff p _).mpr (vanishes q p ne.symm), zero_mul]
    · simp
  have reg : total b ∈ R⁰ := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro x hx
    apply componentScalars_injective R
    ext p
    have H := congrArg (j p) hx
    rw [map_mul,map_zero] at H
    have nz : j p (total b) ≠ 0 := diag p b ▸ mul_ne_zero ((zero_iff p _).not.mpr (tn p)) ((zero_iff p _).not.mpr (bn p))
    exact (mul_eq_zero.mp H).resolve_right nz |>.trans (map_zero (j p)).symm
  let s : R⁰ := ⟨total b,reg⟩
  let z := IsLocalization.mk' K (total a) s
  refine ⟨z, ?_⟩
  have H := congrArg (componentFractions R K) (IsLocalization.mk'_spec K (total a) s)
  rw [map_mul, AlgHom.commutes, AlgHom.commutes] at H
  funext p
  have Hp := congrFun H p
  change componentFractions R K z p * j p (total b) = j p (total a) at Hp
  rw [diag, diag] at Hp
  apply mul_right_cancel₀ (mul_ne_zero ((zero_iff p _).not.mpr (tn p)) ((zero_iff p _).not.mpr (bn p)))
  rw [Hp, mul_left_comm, he]

def componentFractionsEquiv (K : Type*) [CommRing K] [Algebra R K] [IsLocalization R⁰ K] :
    K ≃ₐ[R] ∀ p : MinComponent R, componentField R p :=
  AlgEquiv.ofBijective (componentFractions R K) ⟨componentFractions_injective R K, componentFractions_surjective R K⟩

end Resolution.Lipman
end LipmanComponentFractions

/- On every proper birational model, divisorial valuation rings lift the generic
points of a reduced base curve to the scheme-theoretic divisor on the model. -/
noncomputable section LipmanGenericEvaluation
namespace Resolution.Lipman
open CategoryTheory AlgebraicGeometry
universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
variable {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of A)) [UniversallyClosed f]
  (bir : Scheme.BirationalOver f (𝟙 _)) (a : A) (an : a ≠ 0) [IsReduced (curveRing a)]

include an bir in
theorem component_point_on_divisor (p : MinComponent (curveRing a)) :
    ∃ z : Spec (.of (componentField (curveRing a) p)) ⟶ divisorScheme f a,
      (z ≫ divisorMap X (baseToGlobal f) a ≫ f) =
        Spec.map (CommRingCat.ofHom (algebraMap A (componentField (curveRing a) p))) := by
  let C := curveRing a
  let L := componentField C p
  let q := p.val.comap (Ideal.Quotient.mk (Ideal.span {a}))
  have hq : q ∈ (Ideal.span {a}).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨p.val,p.property,rfl⟩
  have := hq.1.1
  have vanish (t : A) : algebraMap A L t = 0 ↔ t ∈ q :=
    (IsFractionRing.to_map_eq_zero_iff (R := componentRing C p) (K := L)
      (x := Ideal.Quotient.mk p.val (Ideal.Quotient.mk _ t))).trans Ideal.Quotient.eq_zero_iff_mem
  let V := Localization.AtPrime q
  obtain ⟨v,hv⟩ := height_one_point_on_model f bir q (height_of_principal_component an hq)
  let u : V →+* L := IsLocalization.lift (fun t : q.primeCompl =>
    isUnit_iff_ne_zero.mpr ((vanish t).not.mpr t.property))
  let g := Spec.map (CommRingCat.ofHom u) ≫ v
  have hg : (g ≫ f) = Spec.map (CommRingCat.ofHom (algebraMap A L)) := by
    change ((Spec.map _ ≫ v) ≫ f) = _
    rw [Category.assoc,hv,← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext x
    exact IsLocalization.lift_eq _ _
  have hz : g.appTop (baseToGlobal f a) = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L)).hom).1
    exact (eval_coefficients f g hg a).trans ((vanish a).mpr
      (hq.1.2 (Ideal.mem_span_singleton_self _)) |>.trans (map_zero _).symm)
  obtain ⟨k,hk⟩ := factor_principal_divisor g (baseToGlobal f a) hz
  exact ⟨k,by rw [← Category.assoc,hk,hg]⟩

include an bir in
/-- A scalar-compatible evaluation into the total fraction ring exists without any
hypothesis on normality of X. The local cohomological issue is its injectivity. -/
theorem exists_divisor_evaluation :
    ∃ ev : Γ(divisorScheme f a,⊤) →+* curveFractions a,
      ∀ t, ev (baseDivisorSections f a t) = algebraMap A (curveFractions a) t := by
  classical
  let C := curveRing a
  let K := curveFractions a
  choose z hz using component_point_on_divisor f bir a an
  let e := componentFractionsEquiv C K
  let F : Γ(divisorScheme f a,⊤) →+* ∀ p : MinComponent C, componentField C p :=
    RingHom.pi fun i => (evalFunctions (z i)).hom
  refine ⟨e.symm.toRingHom.comp F, fun t => e.injective ?_⟩
  change e (e.symm (F (baseDivisorSections f a t))) = e (algebraMap A K t)
  rw [e.apply_symm_apply, IsScalarTower.algebraMap_apply A C K, AlgEquiv.commutes]
  funext p
  rw [divisorScalars_eq]
  exact eval_coefficients (divisorMap X (baseToGlobal f) a ≫ f) (z p) (hz p) t

end Resolution.Lipman
end LipmanGenericEvaluation

/- Clearing exceptional poles and comparing different lifts of a divisor section. -/
noncomputable section LipmanExceptionalPoles
namespace Resolution.Lipman
open IsDiscreteValuationRing IsLocalRing
variable {ι : Type*} [Fintype ι]

/-- Choose a component of maximal pole order divided by the order of the auxiliary
base function. All poles are cleared and equality holds on the chosen component. -/
theorem maximal_pole_ratio (d e : ι → ℕ) (ed : ∀ i, 0 < e i) (hd : ∃ i, 0 < d i) :
    ∃ i, 0 < d i ∧ ∀ j, d j * e i ≤ d i * e j := by
  classical
  obtain ⟨j,hj⟩ := hd
  let r (i : ι) := (d i : ℚ) / e i
  obtain ⟨i,_,H⟩ := Finset.univ.exists_max_image r ⟨j,Finset.mem_univ _⟩
  have cmp (t) : d t * e i ≤ d i * e t := by
    have hh := (div_le_div_iff₀ (by exact_mod_cast ed t) (by exact_mod_cast ed i)).mp (H t (Finset.mem_univ _))
    exact_mod_cast hh
  refine ⟨i,?_,cmp⟩
  by_contra! h
  have hj' := cmp j
  rw [Nat.le_zero.mp h,zero_mul, Nat.le_zero] at hj'
  exact (Nat.mul_pos hj (ed i)).ne' hj'

variable {V : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

/-- Multiplication by the given power of the auxiliary function clears the pole. -/
theorem clears_pole {a s b : V} {m n : ℕ}
    (h : m • addVal V a ≤ m • addVal V s + n • addVal V b) :
    a^m ∣ s^m*b^n := by
  simpa only [← addVal_pow, ← addVal_mul, addVal_le_iff_dvd] using h

/-- At equality the regular quotient is a unit. -/
theorem principal_part_isUnit {a s b z : V} {m n : ℕ} (a0 : a ≠ 0)
    (hz : s^m*b^n = a^m*z)
    (h : m • addVal V a = m • addVal V s + n • addVal V b) : IsUnit z := by
  have assoc : Associated (a^m) (a^m*z) := (addVal_eq_iff_associated _ _).mp (by
    rw [← hz,addVal_mul,addVal_pow,addVal_pow,addVal_pow,h])
  obtain ⟨u,hu⟩ := assoc
  exact (mul_left_cancel₀ (pow_ne_zero _ a0) hu) ▸ u.isUnit

/-- If a lift has a pole, changing it by a multiple of the divisor equation does
not change the residue of its cleared principal part at this component. -/
theorem principal_part_independent {a s s' b z z' : V} {m n : ℕ} (a0 : a ≠ 0)
    (pole : addVal V s < addVal V a) (lifts : a ∣ s'-s)
    (hz : s^m*b^n=a^m*z) (hz' : s'^m*b^n=a^m*z') :
    residue V z = residue V z' := by
  obtain ⟨t,ht⟩ := addVal_le_iff_dvd.mp pole.le
  have tm : t ∈ IsLocalRing.maximalIdeal V := by
    intro tu
    exact pole.ne ((addVal_eq_iff_associated _ _).mpr ⟨tu.unit, by simpa using ht.symm⟩)
  obtain ⟨w, hw⟩ := lifts
  have hs : s' = s * (1+t*w) := by
    rw [mul_add,mul_one,← mul_assoc,← ht,← hw]; abel
  have eq : z' = z*(1+t*w)^m := mul_left_cancel₀ (pow_ne_zero _ a0) <| calc
    a^m*z' = s'^m*b^n := hz'.symm
    _ = (s^m*b^n)*(1+t*w)^m := by rw [hs,mul_pow]; ring
    _ = a^m*(z*(1+t*w)^m) := by rw [hz,mul_assoc]
  have zero := ((residue_eq_zero_iff t).mpr tm)
  rw [eq,map_mul,map_pow,map_add,map_mul,zero,map_one,zero_mul,add_zero,one_pow,mul_one]

end Resolution.Lipman
end LipmanExceptionalPoles

/- A common choice of powers clears the poles at all exceptional components,
and gives a nonzero leading residue at one of them. -/
noncomputable section LipmanExceptionalBalance
namespace Resolution.Lipman
open IsDiscreteValuationRing IsLocalRing
variable {ι : Type*} [Fintype ι] (V : ι → Type*) [∀ i, CommRing (V i)]
  [∀ i, IsDomain (V i)] [∀ i, IsDiscreteValuationRing (V i)]

/-- Use a nonzero representative of each residue class whose order is at most that of
a. The zero class may use a itself. A,B,S are the finite orders of a,b,s. -/
theorem clear_exceptional_poles (a b s : ∀ i, V i) (A B S : ι → ℕ)
    (va : ∀ i, addVal (V i) (a i) = A i) (vb : ∀ i, addVal (V i) (b i) = B i)
    (vs : ∀ i, addVal (V i) (s i) = S i) (le : ∀ i, S i ≤ A i)
    (bp : ∀ i, 0 < B i) (pole : ∃ i, S i < A i) :
    ∃ (i : ι) (m n : ℕ), 0 < m ∧ 0 < n ∧ S i < A i ∧
      (∀ j, a j ^ m ∣ s j ^ m * b j ^ n) ∧
      (∀ z, s i ^ m * b i ^ n = a i ^ m*z → IsUnit z) := by
  let d (i : ι) := A i - S i
  have pos : ∃ i, 0 < d i := pole.imp fun _ h => Nat.sub_pos_of_lt h
  obtain ⟨i,hi,cmp⟩ := maximal_pole_ratio d B bp pos
  have spl (j) : S j + d j = A j := Nat.add_sub_of_le (le j)
  have rearr (j) : B i * A j = B i * S j + d j * B i := by
    conv_lhs => rw [← spl j,Nat.mul_add,Nat.mul_comm (B i) (d j)]
  refine ⟨i,B i,d i,bp i,hi,Nat.sub_pos_iff_lt.mp hi,fun j => clears_pole ?_,fun z hz => ?_⟩
  · rw [va,vs,vb]
    simp only [nsmul_eq_mul,← Nat.cast_mul,← Nat.cast_add,Nat.cast_le]
    rw [rearr]
    exact Nat.add_le_add_left (cmp j) _
  · refine principal_part_isUnit ?_ hz ?_
    · intro h
      have hh := va i
      rw [h,addVal_zero] at hh
      exact ENat.natCast_ne_top _ hh.symm
    · rw [va,vs,vb]
      simp only [nsmul_eq_mul,← Nat.cast_mul,← Nat.cast_add]
      exact congrArg Nat.cast (rearr i)

variable {T : Type*} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]

/-- Every lift of a residue class with a pole has the same order. -/
theorem order_of_congruent_lift {a s t : T} (p : addVal T s < addVal T a) (lifts : a ∣ t-s) :
    addVal T t = addVal T s := by
  have h := addVal_le_iff_dvd.mpr lifts
  have eq := (addVal T).map_add_eq_of_lt_left (p.trans_le h)
  simpa only [add_sub_cancel] using eq

end Resolution.Lipman
end LipmanExceptionalBalance

/- Regularity of a fraction can be checked in height one on a normal local
surface. The cases of dimension zero and one are included for application at
every scheme-theoretic point. -/
noncomputable section LipmanSurfaceRegularity
namespace Resolution.Lipman
open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
  [IsIntegrallyClosed R]

theorem surface_dvd_of_height_one (dim : (maximalIdeal R).height ≤ 2) {a b : R} (an : a ≠ 0)
    (test : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → a ∈ p →
      algebraMap R (Localization.AtPrime p) a ∣ algebraMap R (Localization.AtPrime p) b) : a ∣ b := by
  by_cases am : a ∈ maximalIdeal R
  · have den (p : Ideal R) (hp : p ∈ (Ideal.span {a}).minimalPrimes) :
        ∃ t ∉ p, a ∣ b*t := by
      have := hp.1.1
      let j := algebraMap R (Localization.AtPrime p)
      have hd := test p (height_of_principal_component an hp) (hp.1.2 (Ideal.mem_span_singleton_self _))
      have h : j b ∈ (Ideal.span {a}).map j := by
        rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
        exact hd
      obtain ⟨⟨⟨u,hu⟩,⟨t,ht⟩⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl _).mp h
      have eq : b*t=u := IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors ((map_mul j b t).trans he)
      exact ⟨t,ht,Ideal.mem_span_singleton.mp (eq ▸ hu)⟩
    by_cases dim2 : (maximalIdeal R).height = 2
    · exact dvd_of_dvd_at_components dim2 an am den
    · obtain ⟨q,hq,qm⟩ := Ideal.exists_minimalPrimes_le ((maximalIdeal R).span_singleton_le_iff_mem.mpr am)
      have := hq.1.1
      have eq : q = maximalIdeal R := by
        apply le_antisymm qm
        by_contra hn
        have h := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge qm hn)
        rw [height_of_principal_component an hq] at h
        exact dim2 (le_antisymm dim h)
      obtain ⟨t,ht,w,hw⟩ := den q hq
      have ht' : t ∉ maximalIdeal R := eq ▸ ht
      have tu : IsUnit t := not_not.mp ht'
      exact (Ideal.mem_span_singleton.mp <| (Ideal.mul_unit_mem_iff_mem _ tu).mp
        (Ideal.mem_span_singleton.mpr (show a ∣ b*t from ⟨w,hw⟩)))
  · exact (show IsUnit a from not_not.mp am).dvd

end Resolution.Lipman
end LipmanSurfaceRegularity

/- A rational function regular at every point of a proper integral curve and
vanishing at one point is zero. This supplies the final obstruction on an
exceptional component without any computation of intersection numbers. -/
noncomputable section LipmanExceptionalCurve
namespace Resolution.Lipman
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
attribute [local instance] nonemptyTop
variable (E : Scheme.{u}) [IsIntegral E]

/-- Recover global sections as rational functions that belong to every local ring. -/
theorem global_of_regular_at_stalks (z : E.functionField)
    (reg : ∀ x : E, ∃ t : E.presheaf.stalk x, algebraMap _ E.functionField t = z) :
    ∃ b : Γ(E,⊤), E.germToFunctionField ⊤ b = z := by
  classical
  choose t ht using reg
  choose U hu s hs using fun x => E.presheaf.exists_germ_eq (t x)
  have inh (i : E) : Nonempty (U i) := ⟨⟨i,hu i⟩⟩
  have gen (i : E) : genericPoint E ∈ U i :=
    ((genericPoint_spec E).mem_open_set_iff (U i).isOpen).mpr (by simpa using inh i)
  have val (i : E) : E.germToFunctionField (U i) (s i) = z := by
    rw [← E.algebraMap_germ_eq_germToFunctionField (hu i), hs, ht]
  have cmp : TopCat.Presheaf.IsCompatible E.presheaf U s := by
    intro i j
    have : Nonempty (U i ⊓ U j : E.Opens) := ⟨⟨genericPoint E,gen i,gen j⟩⟩
    apply E.germToFunctionField_injective _
    calc
      _ = E.germToFunctionField (U i) (s i) := ConcreteCategory.congr_hom (E.presheaf.germ_res _ _ _) _
      _ = E.germToFunctionField (U j) (s j) := (val i).trans (val j).symm
      _ = _ := (ConcreteCategory.congr_hom (E.presheaf.germ_res _ _ _) _).symm
  obtain ⟨b,hb,_⟩ := E.sheaf.existsUnique_gluing' U ⊤ (fun i => homOfLE le_top)
    (fun i _ => Opens.mem_iSup.mpr ⟨i,hu i⟩) s cmp
  let i := genericPoint E
  exact ⟨b,(germ_restrictTop E (U i) b).symm.trans ((congrArg (E.germToFunctionField (U i)) (hb i)).trans (val i))⟩

/-- This holds in every dimension and over a non-algebraically-closed residue field. -/
theorem zero_of_regular_everywhere_and_zero_at {k : Type u} [Field k]
    (p : E ⟶ Spec (.of k)) [UniversallyClosed p] (z : E.functionField)
    (reg : ∀ x : E, ∃ t : E.presheaf.stalk x, algebraMap _ E.functionField t = z)
    (x : E) (t : E.presheaf.stalk x) (tx : t ∈ IsLocalRing.maximalIdeal _)
    (tz : algebraMap _ E.functionField t = z) : z = 0 := by
  obtain ⟨b,hb⟩ := global_of_regular_at_stalks E z reg
  have eg : E.presheaf.germ ⊤ x trivial b = t := IsFractionRing.injective _ E.functionField
    ((E.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial b).trans (hb.trans tz.symm))
  have bz : ¬ IsUnit b := fun u => tx (eg ▸ u.map (E.presheaf.germ ⊤ x trivial).hom)
  have field := isField_of_universallyClosed k p
  have b0 : b = 0 := by
    by_contra bn
    obtain ⟨v,hv⟩ := field.mul_inv_cancel bn
    exact bz (isUnit_iff_exists_inv.mpr ⟨v,hv⟩)
  rw [← hb,b0,map_zero]

end Resolution.Lipman
end LipmanExceptionalCurve

/- The simultaneous numerator in Stacks 0AX9. At a selected point of each
exceptional curve, the chosen base function has a nonunit factor whose restriction
to that curve is nonzero. -/
noncomputable section LipmanTransverseFunction
namespace Resolution.Lipman
open IsLocalRing
variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
variable (T : ι → Type*) [∀ i, CommRing (T i)] [∀ i, IsLocalRing (T i)]
  [∀ i, Algebra A (T i)] [∀ i, Algebra (T i) K] [∀ i, IsScalarTower A (T i) K]
  (inj : ∀ i, Function.Injective (algebraMap (T i) K))
  (P : ∀ i, Ideal (T i)) (small : ∀ i, ¬ maximalIdeal (T i) ≤ P i)

include inj small in
theorem exists_transverse_base_function :
    ∃ b ∈ maximalIdeal A, b ≠ 0 ∧ ∀ i, ∃ g ∈ maximalIdeal (T i),
      g ∉ P i ∧ g ∣ algebraMap A (T i) b := by
  classical
  choose g gm gp using fun i => SetLike.not_le_iff_exists.mp (small i)
  have ex (i) : ∃ t : A, t ≠ 0 ∧ t ∈ maximalIdeal A ∧ g i ∣ algebraMap A (T i) t := by
    obtain ⟨⟨t,s⟩,h⟩ := IsLocalization.surj (nonZeroDivisors A) (algebraMap (T i) K (g i))
    have eq : g i * algebraMap A (T i) (s : A) = algebraMap A (T i) t := inj i <| by
      rw [map_mul,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]; exact h
    have gn : g i ≠ 0 := fun h => gp i (h ▸ (P i).zero_mem)
    have sn : algebraMap A K (s : A) ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
    have tn : t ≠ 0 := fun H => (mul_ne_zero ((map_ne_zero_iff _ (inj i)).mpr gn) sn)
      (h.trans (H ▸ map_zero _))
    exact ⟨t,tn,fun unit => gm i ((IsUnit.mul_iff.mp (eq ▸ unit.map (algebraMap A (T i)))).1),_,eq.symm⟩
  choose t tn tm td using ex
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨∏ i, t i, (maximalIdeal A).prod_mem (Finset.mem_univ i₀) (tm i₀),
    Finset.prod_ne_zero_iff.mpr (fun i _ => tn i), fun i => ⟨g i,gm i,gp i,?_⟩⟩
  rw [map_prod]
  exact (td i).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

end Resolution.Lipman
end LipmanTransverseFunction

/- The shared function field on a birational model and the simultaneous transverse
base function at a prescribed collection of stalks. -/
noncomputable section LipmanBirationalField
namespace Resolution.Lipman
open CategoryTheory AlgebraicGeometry
universe u
attribute [local instance] nonemptyTop
variable {A : Type u} [CommRing A] [IsDomain A] {X : Scheme.{u}} [IsIntegral X]
variable (f : X ⟶ Spec (.of A)) [UniversallyClosed f] (bir : Scheme.BirationalOver f (𝟙 _))

def scalarFunctionField : A →+* X.functionField := (X.germToFunctionField ⊤).hom.comp (baseToGlobal f)

include bir in
theorem birational_functionField : letI := (scalarFunctionField f).toAlgebra
    IsFractionRing A X.functionField := by
  letI := (scalarFunctionField f).toAlgebra
  let K := FractionRing A
  let L : Type u := (Spec (.of K)).functionField
  let Y := Spec (.of K)
  let e := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  letI : Algebra K L := ((Y.germToFunctionField ⊤).hom.comp e.toRingHom).toAlgebra
  have : IsFractionRing Γ(Y,⊤) L := functionField_isFractionRing_of_isAffineOpen Y ⊤ (isAffineOpen_top _)
  have : IsFractionRing K L := IsFractionRing.of_ringEquiv_left e (fun _ => rfl)
  letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsFractionRing A L := IsFractionRing.trans A K L
  obtain ⟨g,hg,w⟩ := genericPoint_on_birationalModel f bir K
  have := preimage_nonempty g (⊤ : X.Opens)
  let h := (rationalPullback g).hom
  have compat (t : A) : h (scalarFunctionField f t) = algebraMap A L t := by
    have H := ConcreteCategory.congr_hom (rationalPullback_germ g (⊤ : X.Opens)) (baseToGlobal f t)
    change h (scalarFunctionField f t) = (Spec (.of K)).germToFunctionField ⊤ (g.appTop (baseToGlobal f t)) at H
    rw [H]
    let s := g.appTop (baseToGlobal f t)
    have E : (Scheme.ΓSpecIso (.of K)).hom s = algebraMap A K t := eval_coefficients f g w t
    have eq : s = (Scheme.ΓSpecIso (.of K)).inv (algebraMap A K t) := by
      rw [← E]; exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).hom_inv_id s).symm
    rw [show g.appTop (baseToGlobal f t) = _ from eq]
    rfl
  exact IsFractionRing.of_algHom (show X.functionField →ₐ[A] L from ⟨h,compat⟩)

include bir in
theorem transverse_function_at_stalks [IsLocalRing A] {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → X) (P : ∀ i, Ideal (X.presheaf.stalk (x i)))
    (small : ∀ i, ¬ IsLocalRing.maximalIdeal _ ≤ P i) :
    ∃ b ∈ IsLocalRing.maximalIdeal A, b ≠ 0 ∧ ∀ i, ∃ g ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (x i)),
      g ∉ P i ∧ g ∣ X.presheaf.germ ⊤ (x i) trivial (baseToGlobal f b) := by
  letI := (scalarFunctionField f).toAlgebra
  have := birational_functionField f bir
  let T (i : ι) : Type u := X.presheaf.stalk (x i)
  letI (i : ι) : Algebra A (T i) := ((X.presheaf.germ ⊤ (x i) trivial).hom.comp (baseToGlobal f)).toAlgebra
  have (i : ι) : IsScalarTower A (T i) X.functionField := IsScalarTower.of_algebraMap_eq fun t =>
    (X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x i) trivial (baseToGlobal f t)).symm
  exact exists_transverse_base_function (A := A) (ι := ι) X.functionField T
    (fun i => IsFractionRing.injective (T i) X.functionField) P small

end Resolution.Lipman
end LipmanBirationalField

/- The transverse-function construction of Stacks 0AX9 for finite families of
distinct integral positive-dimensional closed components of the closed fibre. -/
noncomputable section LipmanExceptionalComponents
namespace Resolution.Lipman
open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
universe u

theorem stalk_not_field_at_closed_point (E : Scheme.{u}) [IsIntegral E] [Nontrivial E]
    (x : E) (closed : IsClosed ({x} : Set E)) : ¬ IsField (E.presheaf.stalk x) := by
  intro field
  have : Subsingleton (Spec (E.presheaf.stalk x)) := (PrimeSpectrum.subsingleton_iff_isField_of_isReduced (R := E.presheaf.stalk x)).mpr field
  have H : genericPoint E ∈ Set.range (E.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_spec E).specializes trivial
  obtain ⟨z,hz⟩ := H
  have eq : genericPoint E = x := hz.symm.trans <| (congrArg (E.fromSpecStalk x)
    (Subsingleton.elim z (closedPoint (E.presheaf.stalk x)))).trans Scheme.fromSpecStalk_closedPoint
  obtain ⟨y,hy⟩ := exists_ne x
  exact hy (((genericPoint_spec E).mem_closed_set_iff closed).mp
    (by simpa using eq) (Set.mem_univ y))

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
  {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of A)) [UniversallyClosed f]
  (bir : Scheme.BirationalOver f (𝟙 _))
  {ι : Type*} [Fintype ι] [Nonempty ι]
  (E : ι → Scheme.{u}) [∀ i, IsIntegral (E i)] [∀ i, Nontrivial (E i)] [∀ i, JacobsonSpace (E i)]
  (e : ∀ i, E i ⟶ X) [∀ i, IsClosedImmersion (e i)]
  (inc : ∀ i j, i ≠ j → ¬ Set.range (e i) ⊆ Set.range (e j))

include bir inc in
theorem exists_transverse_at_components :
    ∃ b ∈ maximalIdeal A, b ≠ 0 ∧ ∀ i, ∃ x : E i, IsClosed ({x} : Set (E i)) ∧
      (∀ j, j ≠ i → e i x ∉ Set.range (e j)) ∧
      ∃ g ∈ maximalIdeal (X.presheaf.stalk (e i x)), (e i).stalkMap x g ≠ 0 ∧
        g ∣ X.presheaf.germ ⊤ (e i x) trivial (baseToGlobal f b) := by
  classical
  have pt (i) : ∃ x : E i, IsClosed ({x} : Set (E i)) ∧ ∀ j, j ≠ i → e i x ∉ Set.range (e j) := by
    let U : Set (E i) := ⋂ j ∈ Finset.univ.erase i, ((e i) ⁻¹' Set.range (e j))ᶜ
    have cl (j) : IsClosed ((e i) ⁻¹' Set.range (e j)) :=
      (e j).isClosedEmbedding.isClosed_range.preimage (e i).continuous
    have op : IsOpen U := isOpen_biInter_finset fun j _ => (cl j).isOpen_compl
    have gen : genericPoint (E i) ∈ U := by
      refine Set.mem_iInter₂.mpr fun j hj h => inc i j (Finset.ne_of_mem_erase hj).symm ?_
      rintro _ ⟨x,rfl⟩
      exact ((genericPoint_spec (E i)).mem_closed_set_iff (cl j)).mp h (Set.mem_univ x)
    obtain ⟨x,hx,hxc⟩ := nonempty_inter_closedPoints ⟨_,gen⟩ op.isLocallyClosed
    exact ⟨x,hxc,fun j h => Set.mem_iInter₂.mp hx j (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)⟩
  choose x closed avoid using pt
  let P (i) := RingHom.ker ((e i).stalkMap (x i)).hom
  have small (i) : ¬ maximalIdeal (X.presheaf.stalk (e i (x i))) ≤ P i := by
    intro h
    apply stalk_not_field_at_closed_point (E i) (x i) (closed i)
    apply isField_iff_maximalIdeal_eq.mpr
    apply le_antisymm _ bot_le
    intro s hs
    obtain ⟨g,rfl⟩ := (e i).stalkMap_surjective (x i) s
    exact h (show g ∈ maximalIdeal _ from fun hu => hs (hu.map ((e i).stalkMap (x i)).hom))
  obtain ⟨b,bm,bn,fac⟩ := transverse_function_at_stalks f bir (fun i => e i (x i)) P small
  exact ⟨b,bm,bn,fun i => ⟨x i,closed i,avoid i,fac i⟩⟩

end Resolution.Lipman
end LipmanExceptionalComponents

/- Any local overring of a valuation ring in the same fraction field equals it.
This is the local identification needed at the generic points of horizontal curves. -/
noncomputable section LipmanHorizontalLocal
namespace Resolution.Lipman
variable {V S K : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
  [CommRing S] [Field K] [Algebra V K] [IsFractionRing V K]
  [Algebra V S] [Algebra S K] [IsScalarTower V S K] [IsLocalHom (algebraMap V S)]

theorem local_valuation_overring_bijective (inj : Function.Injective (algebraMap S K)) :
    Function.Bijective (algebraMap V S) := by
  let j := algebraMap V S
  let k := algebraMap S K
  let v := algebraMap V K
  have tower (a : V) : k (j a) = v a := (IsScalarTower.algebraMap_apply V S K a).symm
  refine ⟨fun x y h => (IsFractionRing.injective V K) ((tower x).symm.trans ((congrArg k h).trans (tower y))),?_⟩
  intro s
  by_cases sz : k s = 0
  · exact ⟨0, (map_zero j).trans (inj (sz.trans (map_zero k).symm)).symm⟩
  obtain (⟨a,ha⟩ | ⟨a,ha⟩) := ValuationRing.isInteger_or_isInteger V (k s)
  · exact ⟨a,inj ((tower a).trans ha)⟩
  · have eq : j a * s = 1 := inj <| by rw [map_mul,tower,ha,inv_mul_cancel₀ sz,map_one]
    obtain ⟨w,hw⟩ := isUnit_of_map_unit j a (isUnit_iff_exists_inv.mpr ⟨s,eq⟩)
    refine ⟨↑w⁻¹,?_⟩
    rw [← hw] at eq
    calc
      j (↑w⁻¹ : V) = j (↑w⁻¹ : V) * (j (↑w : V) * s) := by rw [eq,mul_one]
      _ = s := by rw [← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

end Resolution.Lipman
end LipmanHorizontalLocal

/- A stalk on a birational model over a height-one point is the base DVR. -/
noncomputable section LipmanHorizontalStalk
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
variable {T K : Type u} [CommRing T] [IsLocalRing T] [Field K] [Algebra A T] [Algebra A K]
  [Algebra T K] [IsScalarTower A T K] [IsFractionRing A K]

theorem local_equiv_at_height_one (q : Ideal A) [q.IsPrime] (height : q.height = 1)
    (center : q = (maximalIdeal T).comap (algebraMap A T)) (inj : Function.Injective (algebraMap T K)) :
    ∃ e : Localization.AtPrime q ≃+* T, ∀ t, e (algebraMap A _ t) = algebraMap A T t := by
  let V := Localization.AtPrime q
  have units (s : q.primeCompl) : IsUnit (algebraMap A T (s : A)) := by
    by_contra hn
    exact s.property (center ▸ hn)
  let f : V →+* T := IsLocalization.lift units
  have comp (t : A) : f (algebraMap A V t) = algebraMap A T t := IsLocalization.lift_eq _ _
  letI : Algebra V T := f.toAlgebra
  letI : Algebra V K := ((algebraMap T K).comp f).toAlgebra
  have : IsScalarTower A V K := IsScalarTower.of_algebraMap_eq fun t => by
    change algebraMap A K t = algebraMap T K (f (algebraMap A V t))
    rw [comp,← IsScalarTower.algebraMap_apply]
  have : IsScalarTower V T K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsFractionRing V K := IsFractionRing.isFractionRing_of_isLocalization q.primeCompl V K
    q.primeCompl_le_nonZeroDivisors
  have : ValuationRing V := valuationRing_at_height_one q height
  have : IsLocalHom f := by
    constructor
    intro z hz
    obtain ⟨x,y,rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z
    apply (IsLocalization.AtPrime.isUnit_mk'_iff V q x y).mpr
    intro hq
    have non : x ∈ (maximalIdeal T).comap (algebraMap A T) := center ▸ hq
    have eq := congrArg f (IsLocalization.mk'_spec V x y)
    rw [map_mul, comp, comp] at eq
    exact non (eq ▸ hz.mul (units y))
  have : IsLocalHom (algebraMap V T) := ‹IsLocalHom f›
  exact ⟨RingEquiv.ofBijective f (local_valuation_overring_bijective (V := V) inj),comp⟩

attribute [local instance] nonemptyTop
variable {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of A)) [UniversallyClosed f]
  (bir : Scheme.BirationalOver f (𝟙 _))
def scalarStalk (x : X) := (X.presheaf.germ ⊤ x trivial).hom.comp (baseToGlobal f)

include bir in
theorem horizontal_stalk_equiv (x : X) (q : Ideal A) [q.IsPrime] (height : q.height = 1)
    (center : q = (maximalIdeal (X.presheaf.stalk x)).comap (scalarStalk f x)) :
    ∃ e : Localization.AtPrime q ≃+* X.presheaf.stalk x,
      ∀ t, e (algebraMap A _ t) = scalarStalk f x t := by
  letI := (scalarFunctionField f).toAlgebra
  have := birational_functionField f bir
  letI := (scalarStalk f x).toAlgebra
  have : IsScalarTower A (X.presheaf.stalk x) X.functionField := IsScalarTower.of_algebraMap_eq fun t =>
    (X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial (baseToGlobal f t)).symm
  exact local_equiv_at_height_one q height center (IsFractionRing.injective _ X.functionField)

include bir in
/-- The canonical homomorphism on stalks of a birational modification is an
isomorphism above every point of height one, in arbitrary dimension. -/
theorem stalkMap_bijective_over_height_one (x : X) (height : (f x).asIdeal.height = 1) :
    Function.Bijective (f.stalkMap x) := by
  let q : Ideal A := (f x).asIdeal
  have : q.IsPrime := (f x).isPrime
  let V := Localization.AtPrime q
  let E := Spec.stalkIso (.of A) (f x)
  let v := (E.inv ≫ f.stalkMap x).hom
  have comp (t : A) : v (algebraMap A V t) = scalarStalk f x t := by
    have H := ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A)
      (show PrimeSpectrum (CommRingCat.of A) from f x)) t
    exact (congrArg (f.stalkMap x) H).trans (ConcreteCategory.congr_hom (f.germ_stalkMap ⊤ x trivial)
      ((Scheme.ΓSpecIso (.of A)).inv t))
  have : IsLocalHom E.inv.hom := ⟨fun t ht => isUnit_of_map_unit E.symm.commRingCatIsoToRingEquiv t ht⟩
  have : IsLocalHom v := RingHom.isLocalHom_comp (f.stalkMap x).hom E.inv.hom
  have center : q = (maximalIdeal (X.presheaf.stalk x)).comap (scalarStalk f x) := by
    ext a
    change a ∈ q ↔ ¬ IsUnit (scalarStalk f x a)
    rw [← comp, isUnit_map_iff v, IsLocalization.AtPrime.isUnit_to_map_iff V q]
    exact not_not.symm
  obtain ⟨e,he⟩ := horizontal_stalk_equiv f bir x q height center
  have eq : v = e.toRingHom := IsLocalization.ringHom_ext q.primeCompl <|
    RingHom.ext fun t => (comp t).trans (he t).symm
  have vb : Function.Bijective v := eq ▸ e.bijective
  have Eb : Function.Bijective E.inv := ConcreteCategory.bijective_of_isIso E.inv
  exact (Function.Bijective.of_comp_iff (f.stalkMap x) Eb).mp vb

end Resolution.Lipman
end LipmanHorizontalStalk

/- A separated birational morphism from a reduced scheme restricts to an
isomorphism over a dense open in the base. This gives uniqueness of its lifts
from integral schemes dominating the base, and of its height-one points. -/
noncomputable section LipmanBirationalUnique
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [IsReduced X]
  (bir : Scheme.BirationalOver f (𝟙 _))

include bir in
theorem exists_dense_isIso_restriction :
    ∃ V : S.Opens, Dense (V : Set S) ∧ IsIso (f ∣_ V) := by
  obtain ⟨e,he⟩ := bir
  have hw : (e.iso.hom ≫ e.target.ι) = (e.source.ι ≫ f) := by
    simpa [Scheme.PartialIso.IsOver] using he
  let W := f ⁻¹ᵁ e.target
  have inc : e.source ≤ W := by
    intro x hx
    let y : e.source := ⟨x,hx⟩
    change f x ∈ e.target
    exact (show e.target.ι (e.iso.hom y) = f x from congrArg (fun (t : e.source.toScheme ⟶ S) => t y) hw) ▸
      (e.iso.hom y).property
  let j := X.homOfLE inc
  have hj : (j ≫ W.ι) = e.source.ι := X.homOfLE_ι inc
  have hjr : (j ≫ f ∣_ e.target) = e.iso.hom := by
    rw [← cancel_mono e.target.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hj, hw]
  let g := e.iso.inv ≫ j
  have right : (g ≫ f ∣_ e.target) = 𝟙 _ := by
    rw [show g = e.iso.inv ≫ j from rfl, Category.assoc, hjr, Iso.inv_hom_id]
  have : IsDominant j := Opens.isDominant_homOfLE e.dense_source inc
  have left : ((f ∣_ e.target) ≫ g) = 𝟙 _ := by
    apply (cancel_mono W.ι).mp
    refine ext_of_isDominant_of_isSeparated f ?_ j ?_
    · have hW : (W.ι ≫ f) = ((f ∣_ e.target) ≫ e.target.ι) := (morphismRestrict_ι f e.target).symm
      simp only [Category.assoc, Category.id_comp, hW]
      rw [← Category.assoc g, right, Category.id_comp]
    · have Hj : (j ≫ (f ∣_ e.target) ≫ g) = j := by
        rw [← Category.assoc, hjr]
        exact Iso.hom_inv_id_assoc e.iso j
      simp only [Category.id_comp, ← Category.assoc]
      exact congrArg (· ≫ W.ι) (by simpa only [Category.assoc] using Hj)
  exact ⟨e.target,e.dense_target,⟨g,left,right⟩⟩

include bir in
/-- A lift through a separated birational morphism is unique for any integral
source whose map to the base is dominant. -/
theorem eq_of_dominant_birational_lifts {T : Scheme.{u}} [IsIntegral T] [Nonempty S]
    (p : T ⟶ S) [IsDominant p] (g h : T ⟶ X) (hg : (g ≫ f) = p) (hh : (h ≫ f) = p) : g = h := by
  obtain ⟨V,hV,hiso⟩ := exists_dense_isIso_restriction f bir
  let U := p ⁻¹ᵁ V
  have hn : (U : Set T).Nonempty := by
    obtain ⟨x,hx⟩ := p.denseRange.exists_mem_open V.isOpen hV.nonempty
    exact ⟨x,hx⟩
  have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense hn)
  have restrict_lift (t : T ⟶ X) (ht : (t ≫ f) = p) :
      ∃ s : U.toScheme ⟶ (f ⁻¹ᵁ V).toScheme, (s ≫ (f ⁻¹ᵁ V).ι) = (U.ι ≫ t) := by
    have H : Set.range (U.ι ≫ t) ⊆ Set.range (f ⁻¹ᵁ V).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x,rfl⟩
      change f (t x.val) ∈ V
      exact (congrArg (fun (t : T ⟶ S) => t x.val) ht).symm ▸ x.property
    exact ⟨IsOpenImmersion.lift _ _ H, IsOpenImmersion.lift_fac _ _ H⟩
  obtain ⟨g',h₁⟩ := restrict_lift g hg
  obtain ⟨h',h₂⟩ := restrict_lift h hh
  have eq : g' = h' := by
    rw [← cancel_mono (f ∣_ V), ← cancel_mono V.ι]
    simp only [Category.assoc, morphismRestrict_ι, ← Category.assoc _ (f ⁻¹ᵁ V).ι, h₁, h₂]
    rw [hg, hh]
  exact ext_of_isDominant_of_isSeparated f (hg.trans hh.symm) U.ι
    (h₁.symm.trans ((congrArg (· ≫ (f ⁻¹ᵁ V).ι) eq).trans h₂))

/-- The stalk spectrum of an integral scheme dominates the scheme at every
point, since its image contains the generic point. -/
theorem dominant_fromSpecStalk (S : Scheme.{u}) [IsIntegral S] (y : S) :
    IsDominant (S.fromSpecStalk y) := by
  constructor
  rw [denseRange_iff_closure_range, ← Set.univ_subset_iff, ← (genericPoint_spec S).def]
  apply closure_mono
  rw [Set.singleton_subset_iff, Scheme.range_fromSpecStalk]
  exact genericPoint_specializes y

/-- An isomorphism on stalks lifts the spectrum of the base stalk, with specified
closed point. -/
theorem exists_stalk_lift (t : X ⟶ S) (y : S) (x : X) (hx : t x = y)
    (hi : IsIso (t.stalkMap x)) :
    ∃ l : Spec (S.presheaf.stalk y) ⟶ X, (l ≫ t) = S.fromSpecStalk y ∧
        l (closedPoint (S.presheaf.stalk y)) = x := by
  subst y
  let v := inv (t.stalkMap x)
  have : IsLocalHom v.hom := ⟨fun z hz =>
    isUnit_of_map_unit (asIso (t.stalkMap x)).symm.commRingCatIsoToRingEquiv z hz⟩
  refine ⟨Spec.map v ≫ X.fromSpecStalk x, ?_, ?_⟩
  · rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk t, ← Spec.map_comp_assoc]
    simp [v]
  · change X.fromSpecStalk x (Spec.map v (closedPoint _)) = x
    exact (congrArg (X.fromSpecStalk x) (Spec_closedPoint (f := v))).trans X.fromSpecStalk_closedPoint

include bir in
theorem fiber_subsingleton_of_stalk_iso [IsIntegral S] (y : S)
    (hi : ∀ x : X, f x = y → IsIso (f.stalkMap x)) :
    (Set.preimage f {y}).Subsingleton := by
  intro x hx z hz
  obtain ⟨l,hl,lx⟩ := exists_stalk_lift f y x hx (hi x hx)
  obtain ⟨k,hk,kz⟩ := exists_stalk_lift f y z hz (hi z hz)
  have := dominant_fromSpecStalk S y
  have eq := eq_of_dominant_birational_lifts f bir _ l k hl hk
  exact lx.symm.trans ((congrArg (fun (t : Spec (S.presheaf.stalk y) ⟶ X) =>
    t (closedPoint (S.presheaf.stalk y))) eq).trans kz)

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
variable {Y : Scheme.{u}} [IsIntegral Y] (t : Y ⟶ Spec (.of A))
  [IsSeparated t] [UniversallyClosed t] (bt : Scheme.BirationalOver t (𝟙 _))

include bt in
/-- There is at most one point of a separated modification over a prime of height one. -/
theorem height_one_fiber_subsingleton (y : PrimeSpectrum A) (hy : y.asIdeal.height = 1) :
    (Set.preimage t {y}).Subsingleton := by
  apply fiber_subsingleton_of_stalk_iso t bt y
  intro x hx
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (stalkMap_bijective_over_height_one t bt x (hx.symm ▸ hy))

end Resolution.Lipman
end LipmanBirationalUnique

/- A reduced base divisor pulls back with a field as its stalk above its
generic points. Evaluation detects the germ of any section at such a point. -/
noncomputable section LipmanHorizontalDivisor
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Opposite
universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
variable {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of A))
  [UniversallyClosed f] (bir : Scheme.BirationalOver f (𝟙 _))
  (a : A) (ha : a ≠ 0) [IsReduced (curveRing a)]

include bir ha in
theorem horizontal_maximalIdeal (x : X) (hq : (f x).asIdeal ∈ (Ideal.span {a}).minimalPrimes) :
    maximalIdeal (X.presheaf.stalk x) = Ideal.span {scalarStalk f x a} := by
  let q := (f x).asIdeal
  have : q.IsPrime := (f x).isPrime
  let V := Localization.AtPrime q
  let I := Ideal.span {a}
  let j := algebraMap A V
  have rad : I.IsRadical := (Ideal.isRadical_iff_quotient_reduced I).mpr ‹IsReduced (curveRing a)›
  have m : (maximalIdeal V) = Ideal.span {j a} := by
    have H := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes V q I hq
    rw [← IsLocalization.map_radical q.primeCompl, rad.radical, IsLocalization.AtPrime.map_eq_maximalIdeal q V] at H
    simpa [I,j,Ideal.map_span] using H.symm
  let E := Spec.stalkIso (.of A) (f x)
  let v := (E.inv ≫ f.stalkMap x).hom
  have vb : Function.Surjective v := (stalkMap_bijective_over_height_one f bir x
    (height_of_principal_component ha hq)).2.comp (ConcreteCategory.bijective_of_isIso E.inv).2
  have eq : v (j a) = scalarStalk f x a := by
    have H := ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A)
      (show PrimeSpectrum (CommRingCat.of A) from f x)) a
    exact (congrArg (f.stalkMap x) H).trans (ConcreteCategory.congr_hom (f.germ_stalkMap ⊤ x trivial)
      ((Scheme.ΓSpecIso (.of A)).inv a))
  rw [← map_maximalIdeal_of_surjective v vb,m,Ideal.map_span,Set.image_singleton,eq]

theorem divisor_stalk_scalar_zero (y : divisorScheme f a) :
    let i := divisorMap X (baseToGlobal f) a
    i.stalkMap y (scalarStalk f (i y) a) = 0 := by
  let i := divisorMap X (baseToGlobal f) a
  obtain ⟨U,⟨V,hV,rfl⟩,hx,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (i y)) isOpen_univ
  let s := restrictTop X V (baseToGlobal f a)
  have hz : i.app V s = 0 := by
    change s ∈ RingHom.ker (i.app V).hom
    rw [(divisorIdeal X (baseToGlobal f) a).ker_subschemeι_app ⟨V,hV⟩,
      Scheme.IdealSheafData.ofIdealTop_ideal,Ideal.map_span,Set.image_singleton]
    exact Ideal.mem_span_singleton_self _
  have ea := ConcreteCategory.congr_hom (i.germ_stalkMap V y hx) s
  change i.stalkMap y (X.presheaf.germ ⊤ (i y) trivial (baseToGlobal f a)) = 0
  rw [← X.presheaf.germ_res_apply (homOfLE (show V ≤ ⊤ from le_top)) (i y) hx]
  exact ea.trans (by rw [CommRingCat.comp_apply,hz]; exact map_zero _)

include bir ha in
theorem horizontal_divisor_stalk_field (y : divisorScheme f a)
    (hq : (f (divisorMap X (baseToGlobal f) a y)).asIdeal ∈ (Ideal.span {a}).minimalPrimes) :
    IsField ((divisorScheme f a).presheaf.stalk y) := by
  let i := divisorMap X (baseToGlobal f) a
  have m := horizontal_maximalIdeal f bir a ha (i y) hq
  rw [isField_iff_maximalIdeal_eq, ← map_maximalIdeal_of_surjective (i.stalkMap y).hom (i.stalkMap_surjective y),
    m,Ideal.map_span,Set.image_singleton,show (i.stalkMap y).hom (scalarStalk f (i y) a) = 0 from
      divisor_stalk_scalar_zero f a y, Ideal.span_singleton_zero]

omit [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [UniversallyClosed f]
  [IsIntegral X] [IsReduced (curveRing a)] in
theorem field_germ_zero_of_eval_zero {Z : Scheme.{u}} {K : Type u} [Field K]
    (z : Spec (.of K) ⟶ Z) (s : Γ(Z,⊤)) (zero : evalFunctions z s = 0)
    (field : IsField (Z.presheaf.stalk (z (closedPoint K)))) :
    Z.presheaf.germ ⊤ (z (closedPoint K)) trivial s = 0 := by
  let x := z (closedPoint K)
  have hz : z.appTop s = 0 := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).1
    (zero.trans (map_zero _).symm)
  have h : (z.stalkMap (closedPoint K)) (Z.presheaf.germ ⊤ x trivial s) = 0 :=
    (ConcreteCategory.congr_hom (z.germ_stalkMap ⊤ (closedPoint K) trivial) s).trans
      (by rw [CommRingCat.comp_apply, show z.app ⊤ s = 0 from hz]; exact map_zero _)
  have non : Z.presheaf.germ ⊤ x trivial s ∈ maximalIdeal (Z.presheaf.stalk x) :=
    fun hu => (hu.map (Z.stalkClosedPointTo z).hom).ne_zero
      ((congrArg (AlgebraicGeometry.stalkClosedPointIso (.of K)).hom h).trans (map_zero _))
  rwa [isField_iff_maximalIdeal_eq.mp field,Ideal.mem_bot] at non

variable [IsSeparated f]

/-- The composite field-valued point lands at the prime corresponding to its component. -/
theorem component_center (p : MinComponent (curveRing a))
    (v : Spec (.of (componentField (curveRing a) p)) ⟶ X)
    (hv : (v ≫ f) = Spec.map (CommRingCat.ofHom (algebraMap A (componentField (curveRing a) p)))) :
    (f (v (closedPoint (componentField (curveRing a) p)))).asIdeal =
      p.val.comap (Ideal.Quotient.mk (Ideal.span {a})) := by
  let L := componentField (curveRing a) p
  have H := congrArg (fun (t : Spec (.of L) ⟶ Spec (.of A)) => t (closedPoint L)) hv
  rw [show f (v (closedPoint L)) = _ from H]
  ext t
  change algebraMap A L t ∈ maximalIdeal L ↔ Ideal.Quotient.mk _ t ∈ p.val
  rw [maximalIdeal_eq_bot,Ideal.mem_bot]
  exact (IsFractionRing.to_map_eq_zero_iff (R := componentRing (curveRing a) p) (K := L)
    (x := Ideal.Quotient.mk p.val (Ideal.Quotient.mk _ t))).trans Ideal.Quotient.eq_zero_iff_mem

set_option maxHeartbeats 600000 in
include bir ha in
/-- If all chosen component field evaluations of a divisor section vanish, its
germ vanishes at every point lying above a generic point of the base divisor. -/
theorem horizontal_germ_zero
    (z : ∀ p : MinComponent (curveRing a), Spec (.of (componentField (curveRing a) p)) ⟶ divisorScheme f a)
    (hz : ∀ p, (z p ≫ divisorMap X (baseToGlobal f) a ≫ f) =
      Spec.map (CommRingCat.ofHom (algebraMap A (componentField (curveRing a) p))))
    (s : Γ(divisorScheme f a,⊤)) (zero : ∀ p, evalFunctions (z p) s = 0)
    (y : divisorScheme f a)
    (hq : (f (divisorMap X (baseToGlobal f) a y)).asIdeal ∈ (Ideal.span {a}).minimalPrimes) :
    (divisorScheme f a).presheaf.germ ⊤ y trivial s = 0 := by
  let i := divisorMap X (baseToGlobal f) a
  let q := f (i y)
  have height := height_of_principal_component ha hq
  have H := hq
  rw [Ideal.minimalPrimes_eq_comap] at H
  obtain ⟨p,hp,he⟩ := H
  let c : MinComponent (curveRing a) := ⟨p,hp⟩
  let L := componentField (curveRing a) c
  have : IsDomain (componentRing (curveRing a) c) := by
    have : p.IsPrime := hp.1.1
    exact Ideal.Quotient.isDomain p
  let cp := closedPoint (componentField (curveRing a) c)
  let v : divisorScheme f a := z c cp
  have sameBase : f (i v) = q := PrimeSpectrum.ext ((component_center f a c (z c ≫ i)
    ((Category.assoc _ _ _).trans (hz c))).trans he)
  have sameX := height_one_fiber_subsingleton f bir q height
    (show i v ∈ Set.preimage f {q} from sameBase) (show i y ∈ Set.preimage f {q} from rfl)
  have eq : v = y := i.isClosedEmbedding.injective sameX
  have hf : IsField ((divisorScheme f a).presheaf.stalk v) := eq.symm ▸ horizontal_divisor_stalk_field f bir a ha y hq
  exact eq ▸ field_germ_zero_of_eval_zero (z c) s (zero c) hf

end Resolution.Lipman
end LipmanHorizontalDivisor

/- The kernel of component evaluation consists precisely of the sections
supported over the closed point of a local surface. -/
noncomputable section LipmanVerticalSupport
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Opposite
universe u

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

theorem scalarStalk_center (x : X) :
    (f x).asIdeal = (maximalIdeal (X.presheaf.stalk x)).comap (scalarStalk f x) := by
  let q := (f x).asIdeal
  have : q.IsPrime := (f x).isPrime
  let V := Localization.AtPrime q
  let E := Spec.stalkIso (.of A) (f x)
  let v := (E.inv ≫ f.stalkMap x).hom
  have : IsLocalHom E.inv.hom := ⟨fun t ht => isUnit_of_map_unit E.symm.commRingCatIsoToRingEquiv t ht⟩
  have : IsLocalHom v := RingHom.isLocalHom_comp (f.stalkMap x).hom E.inv.hom
  ext a
  change a ∈ q ↔ ¬ IsUnit (scalarStalk f x a)
  have comp : v (algebraMap A V a) = scalarStalk f x a := by
    have H := ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A)
      (show PrimeSpectrum (CommRingCat.of A) from f x)) a
    exact (congrArg (f.stalkMap x) H).trans (ConcreteCategory.congr_hom (f.germ_stalkMap ⊤ x trivial)
      ((Scheme.ΓSpecIso (.of A)).inv a))
  rw [← comp,isUnit_map_iff v,IsLocalization.AtPrime.isUnit_to_map_iff V q]
  exact not_not.symm

variable [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
  (dim : (maximalIdeal A).height = 2) (a : A) (ha : a ≠ 0)

include dim ha in
theorem component_off_closed_point (q : Ideal A) [q.IsPrime] (hm : q ≠ maximalIdeal A)
    (hq : a ∈ q) : q ∈ (Ideal.span {a}).minimalPrimes := by
  obtain ⟨p,hp,pq⟩ := Ideal.exists_minimalPrimes_le (q.span_singleton_le_iff_mem.mpr hq)
  have : p.IsPrime := hp.1.1
  suffices q = p by rwa [this]
  by_contra hn
  have h := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne pq (Ne.symm hn))
  rw [height_of_principal_component ha hp] at h
  have h' := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne (le_maximalIdeal ‹q.IsPrime›.ne_top) hm)
  rw [dim] at h'
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) ((add_le_add h (le_refl 1)).trans h')

variable [IsIntegral X] [IsIntegrallyClosed A] [UniversallyClosed f] [IsSeparated f]
  (bir : Scheme.BirationalOver f (𝟙 _)) [IsReduced (curveRing a)]

include dim ha bir in
theorem component_eval_zero_iff_supported_on_closed_fiber
    (z : ∀ p : MinComponent (curveRing a), Spec (.of (componentField (curveRing a) p)) ⟶ divisorScheme f a)
    (hz : ∀ p, (z p ≫ divisorMap X (baseToGlobal f) a ≫ f) =
      Spec.map (CommRingCat.ofHom (algebraMap A (componentField (curveRing a) p))))
    (s : Γ(divisorScheme f a,⊤)) :
    (∀ p, evalFunctions (z p) s = 0) ↔
      ∀ y : divisorScheme f a, (f (divisorMap X (baseToGlobal f) a y)).asIdeal ≠ maximalIdeal A →
        (divisorScheme f a).presheaf.germ ⊤ y trivial s = 0 := by
  let i := divisorMap X (baseToGlobal f) a
  constructor
  · intro zero y hy
    apply horizontal_germ_zero f bir a ha z hz s zero
    have mem : a ∈ (f (i y)).asIdeal := by
      rw [scalarStalk_center f (i y)]
      exact fun hu => (hu.map (i.stalkMap y).hom).ne_zero (divisor_stalk_scalar_zero f a y)
    have : (f (divisorMap X (baseToGlobal f) a y)).asIdeal.IsPrime := (f (i y)).isPrime
    exact component_off_closed_point dim a ha _ hy mem
  · intro van p
    let L := componentField (curveRing a) p
    let q := p.val.comap (Ideal.Quotient.mk (Ideal.span {a}))
    have hq : q ∈ (Ideal.span {a}).minimalPrimes := by
      rw [Ideal.minimalPrimes_eq_comap]
      exact ⟨p.val,p.property,rfl⟩
    have center := component_center f a p (z p ≫ i) ((Category.assoc _ _ _).trans (hz p))
    have non : q ≠ maximalIdeal A := fun he =>
      (by decide : (1 : ℕ∞) ≠ 2) ((height_of_principal_component ha hq).symm.trans ((congrArg Ideal.height he).trans dim))
    have hg := van (z p (closedPoint L)) (center ▸ non)
    let x : Spec (.of L) := closedPoint L
    have H := ConcreteCategory.congr_hom ((z p).germ_stalkMap ⊤ x trivial) s
    have gz : (Spec (.of L)).presheaf.germ ⊤ x trivial ((z p).appTop s) = 0 := by
      change ((z p).stalkMap x) ((divisorScheme f a).presheaf.germ ⊤ (z p x) trivial s) = _ at H
      exact H.symm.trans ((congrArg ((z p).stalkMap x) hg).trans (map_zero _))
    have top0 := (germ_injective_of_isIntegral (Spec (.of L)) x (show x ∈ (⊤ : (Spec (.of L)).Opens) from trivial))
      (gz.trans (map_zero _).symm)
    change (Scheme.ΓSpecIso (.of L)).hom ((z p).appTop s) = 0
    rw [top0,map_zero]

include dim ha bir in
/-- Injectivity of evaluation at the generic points follows from vanishing of
sections supported on the closed fibre. -/
theorem hasDivisorEvaluation_of_closed_fiber_vanishing
    (van : ∀ s : Γ(divisorScheme f a,⊤),
      (∀ y : divisorScheme f a, (f (divisorMap X (baseToGlobal f) a y)).asIdeal ≠ maximalIdeal A →
        (divisorScheme f a).presheaf.germ ⊤ y trivial s = 0) → s = 0) :
    HasDivisorEvaluation f a := by
  classical
  let C := curveRing a
  let K := curveFractions a
  choose z hz using component_point_on_divisor f bir a ha
  let e := componentFractionsEquiv C K
  let F : Γ(divisorScheme f a,⊤) →+* ∀ p : MinComponent C, componentField C p :=
    RingHom.pi fun i => (evalFunctions (z i)).hom
  have inj : Function.Injective F := (injective_iff_map_eq_zero _).mpr fun s h => van s
    ((component_eval_zero_iff_supported_on_closed_fiber f dim a ha bir z hz s).mp fun p => congrFun h p)
  refine ⟨e.symm.toRingHom.comp F,e.symm.injective.comp inj,fun t => e.injective ?_⟩
  change e (e.symm (F (baseDivisorSections f a t))) = e (algebraMap A K t)
  rw [e.apply_symm_apply, IsScalarTower.algebraMap_apply A C K, AlgEquiv.commutes]
  funext p
  rw [divisorScalars_eq]
  exact eval_coefficients (divisorMap X (baseToGlobal f) a ≫ f) (z p) (hz p) t

end Resolution.Lipman
end LipmanVerticalSupport

/- Stacks 0AXJ for normal proper modifications of an algebraic local surface,
conditional only on the absence of sections on the divisor supported on the
closed fibre. The bounding integer is independent of the modification. -/
noncomputable section LipmanVerticalBound
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian IsLocalRing
open scoped nonZeroDivisors
universe u
attribute [local instance] HasExt.standard

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsIntegrallyClosed A] [Algebra k A] [Algebra.EssFiniteType k A]

include k in
theorem uniform_cokernel_bound_of_vertical_vanishing (dim : (maximalIdeal A).height = 2)
    (van : ∀ c ∈ maximalIdeal A, c ≠ 0 → IsReduced (curveRing c) →
      ∀ {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ Spec (.of A)) [IsProper p],
        Scheme.BirationalOver p (𝟙 _) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
          ∀ s : Γ(divisorScheme p c,⊤),
            (∀ y : divisorScheme p c, (p (divisorMap Y (baseToGlobal p) c y)).asIdeal ≠ maximalIdeal A →
              (divisorScheme p c).presheaf.germ ⊤ y trivial s = 0) → s = 0)
    (a : A) (ha : a ≠ 0) :
    ∃ B : ℕ, ∀ {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ Spec (.of A)) [IsProper p],
      Scheme.BirationalOver p (𝟙 _) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
        Module.length A (divisorCokernel p a) ≤ B := by
  have := Algebra.EssFiniteType.isNoetherianRing k A
  by_cases am : a ∈ maximalIdeal A
  · obtain ⟨c,n,cn,cm,red,reduce⟩ := exists_reduced_cokernel_bound dim ha am
    have : Algebra.EssFiniteType k (curveRing c) := Algebra.EssFiniteType.comp k A _
    have := finite_normalization_essential_reduced k (curveRing c)
    have cd : ringKrullDim (curveRing c) ≤ 1 := quotient_dim_le_of_regular (n := 1) (by
      rw [← maximalIdeal_height_eq_ringKrullDim, dim]; rfl) (mem_nonZeroDivisors_of_ne_zero cn)
    let L := Module.length (curveRing c) (integralClosure (curveRing c) (curveFractions c) ⧸
      (Algebra.linearMap (curveRing c) (integralClosure (curveRing c) (curveFractions c))).range)
    have fin : L ≠ ⊤ := finite_overring_quotient_length (curveFractions c) _ cd
    refine ⟨n * L.toNat, fun {Y} _ p _ bir normal => ?_⟩
    obtain ⟨ev, inj, w⟩ := hasDivisorEvaluation_of_closed_fiber_vanishing p dim c cn bir (van c cm cn red p bir normal)
    have le : Module.length A (divisorCokernel p c) ≤ L := normalization_bounds_divisor p c _ ev inj w
    have h := (reduce Y p bir).trans (nsmul_le_nsmul_right le n)
    simpa [nsmul_eq_mul, Nat.cast_mul, ENat.natCast_toNat fin] using h
  · refine ⟨0, fun {Y} _ p _ bir _ => ?_⟩
    rw [(modificationDivisorTorsion p bir a ha).length_eq]
    have hu : IsUnit a := not_not.mp am
    have hz : Submodule.torsionBy A (firstCohomology Y A (structureModule Y (baseToGlobal p))) a = ⊥ := by
      apply le_antisymm _ bot_le
      exact (Submodule.torsionBy_le_torsionBy_of_dvd a 1 hu.dvd).trans_eq Submodule.torsionBy_one
    rw [hz, Module.length_bot, Nat.cast_zero]

end Resolution.Lipman
end LipmanVerticalBound

/- A principal ideal in a normal Noetherian domain can be tested at primes
of height one. No dimension bound on the model or its local rings is needed. -/
noncomputable section LipmanNormalHeightOne
namespace Resolution.Lipman
variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

private theorem colon_quotient_span {a b t : R} :
    t ∈ (⊥ : Submodule R (R ⧸ Ideal.span {a})).colon {Ideal.Quotient.mk _ b} ↔ a ∣ b*t := by
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton,mul_comm]

/-- Every associated prime of a nonzero principal divisor has height one. -/
theorem height_one_of_associated_principal {a : R} (ha : a ≠ 0) {p : Ideal R}
    (assoc : IsAssociatedPrime p (R ⧸ Ideal.span {a})) : p.height = 1 := by
  classical
  obtain ⟨hp,b,hp'⟩ := isAssociatedPrime_iff.mp assoc
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  have mem (t : R) : t ∈ p ↔ a ∣ b*t := by rw [hp']; exact colon_quotient_span
  have ap : a ∈ p := (mem a).mpr (dvd_mul_left _ _)
  let K := FractionRing R
  let j := algebraMap R K
  let z := j b / j a
  let V := Submodule.map (Algebra.linearMap R K) p
  have ja : j a ≠ 0 := (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr ha
  have eq (t u : R) (h : b*t=a*u) : z * j t = j u := by
    change j b / j a * j t = j u
    rw [div_mul_eq_mul_div, div_eq_iff ja, ← map_mul, mul_comm (j u), ← map_mul, h]
  have nz : ¬ ∀ y ∈ V, z*y ∈ V := by
    intro hz
    have ne : V ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨j a,⟨a,ap,rfl⟩,ja⟩
    have iz : IsIntegral R z := isIntegral_of_smul_mem_submodule V ne
      ((IsNoetherian.noetherian p).map (Algebra.linearMap R K)) z hz
    obtain ⟨u,hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral iz
    apply hp.ne_top
    apply Ideal.eq_top_of_isUnit_mem _ ((mem 1).mpr ?_) isUnit_one
    rw [mul_one]
    refine ⟨u,IsFractionRing.injective R K ?_⟩
    change j b = j (a*u)
    rw [map_mul,hu,mul_comm,div_mul_cancel₀ _ ja]
  push Not at nz
  obtain ⟨_,⟨y,hy,rfl⟩,bad⟩ := nz
  obtain ⟨v,hv⟩ := (mem y).mp hy
  have vn : v ∉ p := fun h => bad ⟨v,h,(eq y v hv).symm⟩
  have ymin : p ∈ (Ideal.span {y}).minimalPrimes := by
    refine ⟨⟨hp,p.span_singleton_le_iff_mem.mpr hy⟩,fun q hq qp t ht => ?_⟩
    obtain ⟨u,hu⟩ := (mem t).mp ht
    have hh : v*t = u*y := mul_left_cancel₀ ha <| calc
      a*(v*t) = b*y*t := by rw [← mul_assoc, ← hv]
      _ = b*t*y := by ring
      _ = a*(u*y) := by rw [hu,mul_assoc]
    have h : v*t ∈ q := hh ▸ q.mul_mem_left u (hq.2 (Ideal.mem_span_singleton_self _))
    exact (hq.1.mem_or_mem h).resolve_left (fun h => vn (qp h))
  have yn : y ≠ 0 := by
    rintro rfl
    have az : a*v = 0 := hv.symm.trans (mul_zero _)
    exact vn ((mul_eq_zero.mp az).resolve_left ha ▸ p.zero_mem)
  exact height_of_principal_component yn ymin

/-- Membership in a principal ideal is detected by the localizations at height one. -/
theorem normal_dvd_of_height_one {a b : R} (ha : a ≠ 0)
    (test : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → a ∈ p →
      algebraMap R (Localization.AtPrime p) a ∣ algebraMap R (Localization.AtPrime p) b) : a ∣ b := by
  by_contra hn
  let I := Ideal.span {a}
  let x := Ideal.Quotient.mk I b
  have xn : x ≠ 0 := fun h => hn (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨p,hp,le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R x xn
  have := hp.isPrime
  have ap : a ∈ p := le (colon_quotient_span.mpr (dvd_mul_left _ _))
  let j := algebraMap R (Localization.AtPrime p)
  have h : j b ∈ I.map j := by
    rw [show I = Ideal.span {a} from rfl,Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
    exact test p (height_one_of_associated_principal ha hp) ap
  obtain ⟨⟨⟨u,hu⟩,⟨t,ht⟩⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl _).mp h
  have eq : b*t = u := IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors ((map_mul j b t).trans he)
  exact ht (le (colon_quotient_span.mpr (Ideal.mem_span_singleton.mp (eq ▸ hu))))

end Resolution.Lipman
end LipmanNormalHeightOne

/- Regularity of a rational function on a normal affine open can be tested
at the codimension-one points of the ambient scheme. -/
noncomputable section LipmanAffineHeightOne
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory
universe u

variable {X : Scheme.{u}} [IsIntegral X] (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]

include normal hU in
theorem affine_sections_integrallyClosed : IsIntegrallyClosed Γ(X,U) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hpm
  let q : PrimeSpectrum Γ(X,U) := ⟨p,hpm.isPrime⟩
  let x := hU.fromSpec q
  have hx : x ∈ U := (hU.isoSpec.inv q).property
  let := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p := hU.isLocalization_stalk' q hx
  have := normal x
  exact IsIntegrallyClosed.of_equiv (IsLocalization.algEquiv p.primeCompl
    (X.presheaf.stalk x) (Localization.AtPrime p)).toRingEquiv

include normal hU in
theorem affine_dvd_of_codimension_one [IsLocallyNoetherian X] {a b : Γ(X,U)} (ha : a ≠ 0)
    (test : ∀ (x : X) (hx : x ∈ U), Order.coheight x = 1 →
      X.presheaf.germ U x hx a ∣ X.presheaf.germ U x hx b) : a ∣ b := by
  have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  have := affine_sections_integrallyClosed normal hU
  apply normal_dvd_of_height_one ha
  intro p hp hheight _
  let q : Spec Γ(X,U) := ⟨p,hp⟩
  let x := hU.fromSpec q
  have hx : x ∈ U := (hU.isoSpec.inv q).property
  have coheight : Order.coheight x = 1 :=
    (coheight_eq_of_isOpenImmersion hU.fromSpec).trans ((idealHeight_eq_coheight _ q).symm.trans hheight)
  let := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p := hU.isLocalization_stalk' q hx
  let e := IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk x) (Localization.AtPrime p)
  have H : algebraMap Γ(X,U) (X.presheaf.stalk x) a ∣ algebraMap Γ(X,U) (X.presheaf.stalk x) b :=
    test x hx coheight
  simpa only [e.commutes] using map_dvd e H

end Resolution.Lipman
end LipmanAffineHeightOne

/- The quasi-finite locus of a proper birational model of a normal affine
scheme is an open immersion. In particular a codimension-one point above a
height-two point is never isolated in the fibre. -/
noncomputable section LipmanQuasiFiniteModel
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory
universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of A))
    [IsProper f] (bir : Scheme.BirationalOver f (𝟙 _))

include bir in
theorem isIso_relative_normalization_of_modification : IsIso f.fromNormalization := by
  let S := Spec (.of A)
  let N := f.fromNormalization
  have B : Function.Bijective f.appTop := (Function.Bijective.of_comp_iff _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv)).mp (birational_global_bijective f bir)
  have HI : IsIso (N ∣_ (⊤ : S.Opens)) := by
    rw [isIso_morphismRestrict_iff_isIso_app _ (isAffineOpen_top S),Scheme.Hom.fromNormalization_app _ (isAffineOpen_top S)]
    let := (f.app (⊤ : S.Opens)).hom.toAlgebra
    suffices IsIso (CommRingCat.ofHom (algebraMap Γ(S,⊤)
        (integralClosure Γ(S,⊤) Γ(X, f ⁻¹ᵁ (⊤ : S.Opens))))) from inferInstance
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact ⟨fun _ _ h => B.1 (congrArg Subtype.val h),fun z => by
      obtain ⟨r,hr⟩ := B.2 z.val
      exact ⟨r,Subtype.ext hr⟩⟩
  have : IsIso (⊤ : S.Opens).ι := S.topIso.isIso_hom
  have : IsIso ((N ∣_ (⊤ : S.Opens)) ≫ (⊤ : S.Opens).ι) := inferInstance
  rw [morphismRestrict_ι] at this
  have : IsIso ((N ⁻¹ᵁ (⊤ : S.Opens)).ι) := f.normalization.topIso.isIso_hom
  exact IsIso.of_isIso_comp_left (N ⁻¹ᵁ (⊤ : S.Opens)).ι N

include bir in
theorem openImmersion_quasiFiniteLocus : IsOpenImmersion (f.quasiFiniteLocus.ι ≫ f) := by
  have := isIso_relative_normalization_of_modification f bir
  have H : IsOpenImmersion ((f.quasiFiniteLocus.ι ≫ f.toNormalization) ≫ f.fromNormalization) := inferInstance
  simpa only [Category.assoc,f.toNormalization_fromNormalization] using H

include bir in
theorem coheight_at_quasiFinite_point (x : X) (h : f.QuasiFiniteAt x) :
    Order.coheight x = (f x).asIdeal.height := by
  have := openImmersion_quasiFiniteLocus f bir
  let z : f.quasiFiniteLocus := ⟨x,h⟩
  exact (coheight_eq_of_isOpenImmersion (x := z) f.quasiFiniteLocus.ι).trans <|
    (coheight_eq_of_isOpenImmersion (x := z) (f.quasiFiniteLocus.ι ≫ f)).symm.trans
      (idealHeight_eq_coheight (.of A) (f x)).symm

end Resolution.Lipman
end LipmanQuasiFiniteModel

/- The vertical points of codimension one on a surface modification are the
generic points of components of the closed fibre, and none is an isolated
component. -/
noncomputable section LipmanExceptionalPoints
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
universe u

variable {X T : Scheme.{u}} [IsIntegral X] (g : T ⟶ X)

theorem generic_of_coheight_one_in_image (inj : Function.Injective g)
    (miss : genericPoint X ∉ Set.range g) (z : T) (codim : Order.coheight (g z) = 1) :
    z ∈ genericPoints T := by
  let c : irreducibleComponents T := ⟨irreducibleComponent z,irreducibleComponent_mem_irreducibleComponents z⟩
  let w := genericPoints.ofComponent c
  have spec : w.val ⤳ z := (genericPoints.isGenericPoint_ofComponent c).specializes mem_irreducibleComponent
  have eq : z = w.val := by
    by_contra hn
    have H : g z < g w.val := lt_of_le_not_ge (show g z ≤ g w.val from spec.map g.continuous)
      (fun h => hn (inj ((show g z ⤳ g w.val from h).antisymm (spec.map g.continuous)).eq))
    have topne : g w.val ≠ ⊤ := fun he => miss ⟨w.val,he⟩
    have topgt : g w.val < ⊤ := lt_of_le_not_ge (show g w.val ≤ ⊤ from le_top) fun h =>
      topne (((show g w.val ⤳ genericPoint X from h).antisymm (genericPoint_specializes _)).eq)
    have B := Order.coheight_add_one_le topgt
    have C := Order.coheight_add_one_le H
    rw [Order.coheight_top,zero_add] at B
    rw [codim] at C
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) ((add_le_add B (le_refl 1)).trans C)
  exact eq ▸ w.property

theorem finite_coheight_one_in_image [NoetherianSpace T] (inj : Function.Injective g)
    (miss : genericPoint X ∉ Set.range g) :
    {x : X | x ∈ Set.range g ∧ Order.coheight x = 1}.Finite := by
  apply ((genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (α := T))).image g).subset
  rintro _ ⟨⟨z,rfl⟩,hc⟩
  exact ⟨z,generic_of_coheight_one_in_image g inj miss z hc,rfl⟩

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
  [IsNoetherianRing A] (dim : (maximalIdeal A).height = 2)
  (f : X ⟶ Spec (.of A)) [IsProper f] (bir : Scheme.BirationalOver f (𝟙 _))

include bir dim in
theorem nontrivial_closure_in_exceptional_fiber (x : X) (vertical : (f x).asIdeal = maximalIdeal A)
    (codim : Order.coheight x = 1) (generic : f.asFiber x ∈ genericPoints (f.fiber (f x))) :
    ∃ z ∈ closure ({f.asFiber x} : Set (f.fiber (f x))), z ≠ f.asFiber x := by
  by_contra! contra
  have eq : closure ({f.asFiber x} : Set (f.fiber (f x))) = {f.asFiber x} :=
    Set.Subset.antisymm (fun y hy => contra y hy) subset_closure
  have comp : {f.asFiber x} ∈ irreducibleComponents (f.fiber (f x)) := eq ▸ generic
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have : NoetherianSpace (f.fiber (f x)) := (f.fiberι _).isEmbedding.isInducing.noetherianSpace
  obtain ⟨u,hu,un,us⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ comp
  have openPt : IsOpen ({f.asFiber x} : Set (f.fiber (f x))) := (un.subset_singleton_iff.mp us) ▸ hu
  have H := coheight_at_quasiFinite_point f bir x (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr openPt)
  rw [codim,vertical,dim] at H
  exact (by decide : (1 : ℕ∞) ≠ 2) H

end Resolution.Lipman
end LipmanExceptionalPoints

/- The scheme-theoretic image of the residue-field point is the integral
closed subscheme whose underlying space is the closure of the point. -/
noncomputable section LipmanPointClosure
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u

variable {X Y : Scheme.{u}}

theorem image_reduced_of_reduced_source (g : X ⟶ Y) [QuasiCompact g] [IsReduced X] :
    AlgebraicGeometry.IsReduced g.image := by
  let C := g.ker.subschemeCover
  have reduced (U : Y.affineOpens) : _root_.IsReduced (Γ(Y,U) ⧸ g.ker.ideal U) := by
    rw [g.ker_apply U]
    exact isReduced_of_injective _ (RingHom.kerLift_injective (g.app U).hom)
  refine @AlgebraicGeometry.IsReduced.of_openCover g.image C.openCover ?_
  change ∀ U : Y.affineOpens, AlgebraicGeometry.IsReduced (Spec (.of (Γ(Y,U) ⧸ g.ker.ideal U)))
  intro U
  exact (affine_isReduced_iff _).mpr (reduced U)

theorem image_integral_of_integral_source (g : X ⟶ Y) [QuasiCompact g] [IsIntegral X] :
    IsIntegral g.image := by
  have := image_reduced_of_reduced_source g
  have : IrreducibleSpace g.image := by
    apply (irreducibleSpace_def _).mpr
    have H := ((IrreducibleSpace.isIrreducible_univ X).image g.toImage g.toImage.continuous.continuousOn).closure
    simpa [g.toImage.denseRange.closure_range] using H
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable (T : Scheme.{u}) (z : T)
abbrev pointClosure := (T.fromSpecResidueField z).image
abbrev pointClosureι : pointClosure T z ⟶ T := (T.fromSpecResidueField z).imageι

theorem integral_pointClosure : IsIntegral (pointClosure T z) :=
  image_integral_of_integral_source (T.fromSpecResidueField z)

theorem range_pointClosure : Set.range (pointClosureι T z) = closure {z} := by
  rw [pointClosureι, Scheme.Hom.imageι,Scheme.IdealSheafData.range_subschemeι,
    Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField]

theorem nontrivial_pointClosure (h : ∃ t ∈ closure ({z} : Set T), t ≠ z) :
    Nontrivial (pointClosure T z) := by
  obtain ⟨t,ht,hn⟩ := h
  obtain ⟨v,hv⟩ := (range_pointClosure T z).symm ▸ ht
  have hz : z ∈ Set.range (pointClosureι T z) := (range_pointClosure T z).symm ▸ subset_closure (Set.mem_singleton _)
  obtain ⟨w,hw⟩ := hz
  exact ⟨⟨v,w,fun eq => hn (hv.symm.trans ((congrArg (pointClosureι T z) eq).trans hw))⟩⟩

end Resolution.Lipman
end LipmanPointClosure

/- The vertical prime divisors on a modification of a normal local surface
have canonical integral scheme structures and are proper over the residue field. -/
noncomputable section LipmanVerticalCurves
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
  {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of A)) [IsProper f]
  (bir : Scheme.BirationalOver f (𝟙 _))

abbrev baseClosedPoint (A : Type u) [CommRing A] [IsLocalRing A] : Spec (.of A) := closedPoint A

abbrev verticalPrimes := {x : X // (f x).asIdeal = maximalIdeal A ∧ Order.coheight x = 1}
abbrev exceptionalCurve (x : X) := pointClosure (f.fiber (f x)) (f.asFiber x)
abbrev exceptionalCurveι (x : X) : exceptionalCurve f x ⟶ X :=
  pointClosureι (f.fiber (f x)) (f.asFiber x) ≫ f.fiberι (f x)
abbrev exceptionalCurveToField (x : X) :
    exceptionalCurve f x ⟶ Spec ((Spec (.of A)).residueField (f x)) :=
  pointClosureι (f.fiber (f x)) (f.asFiber x) ≫ f.fiberToSpecResidueField (f x)

theorem proper_exceptionalCurveToField (x : X) : IsProper (exceptionalCurveToField f x) := by
  have : IsProper (f.fiberToSpecResidueField (f x)) := inferInstanceAs (IsProper (CategoryTheory.Limits.pullback.snd f ((Spec (.of A)).fromSpecResidueField (f x))))
  exact inferInstanceAs (IsProper (pointClosureι _ _ ≫ f.fiberToSpecResidueField (f x)))

theorem closedImmersion_exceptionalFiberι (x : X) (hv : (f x).asIdeal = maximalIdeal A) :
    IsClosedImmersion (f.fiberι (f x)) := by
  have hc : IsClosed ({f x} : Set (Spec (.of A))) := (f x).isClosed_singleton_iff_isMaximal.mpr
    (hv.symm ▸ (maximalIdeal.isMaximal A))
  exact IsClosedImmersion.of_isPreimmersion _ (by rw [f.range_fiberι]; exact hc.preimage f.continuous)

theorem range_exceptionalCurve (x : X) (hv : (f x).asIdeal = maximalIdeal A) :
    Set.range (exceptionalCurveι f x) = closure {x} := by
  have := closedImmersion_exceptionalFiberι f x hv
  change Set.range (f.fiberι (f x) ∘ pointClosureι _ _) = _
  rw [Set.range_comp,range_pointClosure,← (f.fiberι (f x)).isClosedEmbedding.closure_image_eq,
    Set.image_singleton,f.fiberι_asFiber]

variable [IsNoetherianRing A] (dim : (maximalIdeal A).height = 2)

include bir dim in
theorem generic_misses_exceptional_fiber :
    genericPoint X ∉ Set.range (f.fiberι (baseClosedPoint A)) := by
  have : Surjective f := ⟨Scheme.surjective_of_birationalOver_id f bir⟩
  rw [f.range_fiberι (baseClosedPoint A)]
  change f (genericPoint X) ≠ baseClosedPoint A
  rw [image_generic, genericPoint_eq_bot_of_affine]
  intro eq
  have he : (⊥ : Ideal A) = maximalIdeal A := congrArg PrimeSpectrum.asIdeal eq
  have H := dim
  rw [← he,Ideal.height_bot] at H
  exact (by decide : (0 : ℕ∞) ≠ 2) H

include bir dim in
theorem finite_verticalPrimes : Finite (verticalPrimes f) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  let g := f.fiberι (baseClosedPoint A)
  have : NoetherianSpace (f.fiber (baseClosedPoint A)) := g.isEmbedding.isInducing.noetherianSpace
  have H := finite_coheight_one_in_image g g.isEmbedding.injective (generic_misses_exceptional_fiber f bir dim)
  apply (H.subset (t := {x : X | (f x).asIdeal = maximalIdeal A ∧ Order.coheight x = 1}) ?_).to_subtype
  intro x hx
  refine ⟨?_,hx.2⟩
  change x ∈ Set.range (f.fiberι (baseClosedPoint A))
  rw [f.range_fiberι]
  exact PrimeSpectrum.ext hx.1

include bir dim in
theorem nontrivial_exceptionalCurve (x : verticalPrimes f) : Nontrivial (exceptionalCurve f x.val) := by
  have center : f x.val = baseClosedPoint A := PrimeSpectrum.ext x.property.1
  have miss : genericPoint X ∉ Set.range (f.fiberι (f x.val)) := center.symm ▸ generic_misses_exceptional_fiber f bir dim
  have generic := generic_of_coheight_one_in_image (f.fiberι (f x.val)) (f.fiberι _).isEmbedding.injective
    miss (f.asFiber x.val) (by rw [f.fiberι_asFiber]; exact x.property.2)
  exact nontrivial_pointClosure _ _ (nontrivial_closure_in_exceptional_fiber dim f bir x.val x.property.1 x.property.2 generic)

include dim bir in
/-- The transverse function and the points of Stacks 0AX9 for the actual
vertical prime divisors, without a separate family of curves as input. -/
theorem transverse_on_vertical_primes [Nonempty (verticalPrimes f)] :
    ∃ b ∈ maximalIdeal A, b ≠ 0 ∧ ∀ i : verticalPrimes f,
      ∃ x : exceptionalCurve f i.val, IsClosed ({x} : Set (exceptionalCurve f i.val)) ∧
        (∀ j : verticalPrimes f, j ≠ i → exceptionalCurveι f i.val x ∉ Set.range (exceptionalCurveι f j.val)) ∧
        ∃ g ∈ maximalIdeal (X.presheaf.stalk (exceptionalCurveι f i.val x)),
          (exceptionalCurveι f i.val).stalkMap x g ≠ 0 ∧
            g ∣ scalarStalk f (exceptionalCurveι f i.val x) b := by
  classical
  have := finite_verticalPrimes f bir dim
  letI : Fintype (verticalPrimes f) := Fintype.ofFinite _
  let E (i : verticalPrimes f) := exceptionalCurve f i.val
  let e (i : verticalPrimes f) := exceptionalCurveι f i.val
  have (i : verticalPrimes f) : IsIntegral (E i) := integral_pointClosure _ _
  have (i : verticalPrimes f) : Nontrivial (E i) := nontrivial_exceptionalCurve f bir dim i
  have (i : verticalPrimes f) : JacobsonSpace (E i) := by
    have := proper_exceptionalCurveToField f i.val
    exact LocallyOfFiniteType.jacobsonSpace (exceptionalCurveToField f i.val)
  have (i : verticalPrimes f) : IsClosedImmersion (e i) := by
    have := closedImmersion_exceptionalFiberι f i.val i.property.1
    exact inferInstanceAs (IsClosedImmersion (pointClosureι _ _ ≫ f.fiberι _))
  apply exists_transverse_at_components f bir E e
  intro i j ne inc
  have h : i.val ∈ Set.range (e j) := inc ((range_exceptionalCurve f i.val i.property.1).symm ▸
    subset_closure (Set.mem_singleton _))
  have sp : j.val ⤳ i.val := specializes_iff_mem_closure.mpr ((range_exceptionalCurve f j.val j.property.1) ▸ h)
  have lt : i.val < j.val := lt_of_le_not_ge (show i.val ≤ j.val from sp) fun h =>
    ne (Subtype.ext (((show i.val ⤳ j.val from h).antisymm sp).eq))
  have H := Order.coheight_add_one_le lt
  rw [i.property.2,j.property.2] at H
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) H

end Resolution.Lipman
end LipmanVerticalCurves

/- A section on a principal divisor of a normal locally Noetherian integral
scheme is determined by its germs at the codimension-one points of the
ambient scheme. This includes nonreduced principal divisors. -/
noncomputable section LipmanDivisorGerms
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
universe u

variable {X : Scheme.{u}} (s : Γ(X,⊤))
abbrev principalSubscheme := (Scheme.IdealSheafData.ofIdealTop (X := X) (Ideal.span {s})).subscheme
abbrev principalInclusion : principalSubscheme s ⟶ X :=
  (Scheme.IdealSheafData.ofIdealTop (X := X) (Ideal.span {s})).subschemeι

theorem affine_principal_ker (U : X.affineOpens) :
    RingHom.ker ((principalInclusion s).app U).hom = Ideal.span {restrictTop X U s} := by
  rw [(Scheme.IdealSheafData.ofIdealTop (X := X) (Ideal.span {s})).ker_subschemeι_app U,
    Scheme.IdealSheafData.ofIdealTop_ideal,Ideal.map_span,Set.image_singleton]
  rfl

theorem principal_stalk_ker_mem_dvd (y : principalSubscheme s) (t : X.presheaf.stalk (principalInclusion s y))
    (ht : (principalInclusion s).stalkMap y t = 0) : X.presheaf.germ ⊤ (principalInclusion s y) trivial s ∣ t := by
  let i := principalInclusion s
  let Z := principalSubscheme s
  let G := i.base _* Z.presheaf
  let x := i y
  obtain ⟨U,hu,b,hb⟩ := X.presheaf.exists_germ_eq t
  have iso := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing CommRingCat
    (f := i.base) i.isEmbedding.isInducing Z.presheaf y
  have hz : G.germ U x hu (i.app U b) = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (Z.presheaf.stalkPushforward _ i.base y)).1
    rw [map_zero]
    have H := ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ CommRingCat i.base Z.presheaf U y hu) (i.app U b)
    exact H.trans ((ConcreteCategory.congr_hom (i.germ_stalkMap U y hu) b).symm.trans ((congrArg (i.stalkMap y) hb).trans ht))
  have basis : Opens.IsBasis (Set.range (Subtype.val : X.affineOpens → X.Opens)) := by
    simpa only [Subtype.range_coe] using X.isBasis_affineOpens
  obtain ⟨W,hw,⟨V,rfl⟩,le,le2,he⟩ := TopCat.Presheaf.germ_eq_of_isBasis basis G x hu hu
    (hz.trans (map_zero (G.germ U x hu).hom).symm)
  let d := X.presheaf.map (homOfLE le).op b
  have zero : i.app V d = 0 := by
    have H := ConcreteCategory.congr_hom (i.naturality (homOfLE le).op) b
    exact H.trans (he.trans (map_zero (G.map (homOfLE le2).op).hom))
  have dvd : restrictTop X V s ∣ d := Ideal.mem_span_singleton.mp ((affine_principal_ker s V) ▸
    (show d ∈ RingHom.ker (i.app V).hom from zero))
  have H := map_dvd (X.presheaf.germ V x hw).hom dvd
  exact (X.presheaf.germ_res_apply (homOfLE (show V.val ≤ ⊤ from le_top)) x hw s) ▸
    ((X.presheaf.germ_res_apply (homOfLE le) x hw b).trans hb) ▸ H

theorem principal_range : Set.range (principalInclusion s) = (X.basicOpen s : Set X)ᶜ := by
  rw [principalInclusion,Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_ofIdealTop,
    Scheme.zeroLocus_span,Scheme.zeroLocus_singleton]

theorem principal_section_zero_of_codimension_one [IsIntegral X] [IsLocallyNoetherian X]
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (sn : s ≠ 0)
    (t : Γ(principalSubscheme s,⊤)) (van : ∀ y : principalSubscheme s, Order.coheight (principalInclusion s y) = 1 →
      (principalSubscheme s).presheaf.germ ⊤ y trivial t = 0) : t = 0 := by
  let i := principalInclusion s
  let Z := principalSubscheme s
  apply TopCat.Presheaf.section_ext Z.sheaf ⊤
  intro y _
  obtain ⟨_,⟨U,hU,rfl⟩,hy,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (i y)) isOpen_univ
  have : Nonempty U := ⟨⟨i y,hy⟩⟩
  let d := restrictTop X U s
  have dn : d ≠ 0 := fun h => sn ((map_injective_of_isIntegral X (homOfLE (show U ≤ ⊤ from le_top)))
    (h.trans (map_zero _).symm))
  let v := restrictTop Z (i ⁻¹ᵁ U) t
  obtain ⟨b,hb⟩ := (Scheme.IdealSheafData.ofIdealTop (X := X) (Ideal.span {s})).subschemeι_app_surjective ⟨U,hU⟩ v
  have dvd : d ∣ b := by
    apply affine_dvd_of_codimension_one normal hU dn
    intro x hx hc
    have H := X.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) x hx s
    by_cases inZ : x ∈ Set.range i
    · obtain ⟨w,rfl⟩ := inZ
      have zero : i.stalkMap w (X.presheaf.germ U (i w) hx b) = 0 :=
        (ConcreteCategory.congr_hom (i.germ_stalkMap U w hx) b).trans <|
          (congrArg (Z.presheaf.germ (i ⁻¹ᵁ U) w hx) hb).trans <|
            (Z.presheaf.germ_res_apply (homOfLE (show i ⁻¹ᵁ U ≤ ⊤ from le_top)) w hx t).trans (van w hc)
      exact H.symm ▸ principal_stalk_ker_mem_dvd s w _ zero
    · have unit : IsUnit (X.presheaf.germ ⊤ x trivial s) := (X.mem_basicOpen_top s x).mp
        (not_not.mp (fun h => inZ ((principal_range s).symm ▸ h)))
      exact H.symm ▸ unit.dvd
  have zero : i.app U b = 0 := ((affine_principal_ker s ⟨U,hU⟩).symm ▸ Ideal.mem_span_singleton.mpr dvd :
    b ∈ RingHom.ker (i.app U).hom)
  change Z.presheaf.germ ⊤ y trivial t = Z.presheaf.germ ⊤ y trivial 0
  rw [map_zero,← Z.presheaf.germ_res_apply (homOfLE (show i ⁻¹ᵁ U ≤ ⊤ from le_top)) y hy]
  exact (congrArg (Z.presheaf.germ (i ⁻¹ᵁ U) y hy) (hb.symm.trans zero)).trans (map_zero _)

end Resolution.Lipman
end LipmanDivisorGerms

/- On a normal modification a nonzero section in the kernel of generic
evaluation survives at the generic point of an exceptional component. -/
noncomputable section LipmanVerticalDetection
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
  [IsIntegrallyClosed A] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of A))
  [IsProper f] (bir : Scheme.BirationalOver f (𝟙 _))
  (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (a : A) (ha : a ≠ 0)

include bir normal ha in
theorem exists_nonzero_vertical_germ (s : Γ(divisorScheme f a,⊤)) (sn : s ≠ 0)
    (away : ∀ y : divisorScheme f a, (f (divisorMap X (baseToGlobal f) a y)).asIdeal ≠ maximalIdeal A →
        (divisorScheme f a).presheaf.germ ⊤ y trivial s = 0) :
    ∃ (i : verticalPrimes f) (y : divisorScheme f a), divisorMap X (baseToGlobal f) a y = i.val ∧
      (divisorScheme f a).presheaf.germ ⊤ y trivial s ≠ 0 := by
  classical
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have an : baseToGlobal f a ≠ 0 := fun h => ha ((birational_global_bijective f bir).1 (h.trans (map_zero _).symm))
  by_contra hn
  apply sn
  apply principal_section_zero_of_codimension_one (baseToGlobal f a) normal an
  intro y hc
  by_cases hv : (f (divisorMap X (baseToGlobal f) a y)).asIdeal = maximalIdeal A
  · exact not_not.mp fun nz => hn ⟨⟨divisorMap X (baseToGlobal f) a y,hv,hc⟩,y,rfl,nz⟩
  · exact away y hv

include bir ha in
theorem verticalPoint_on_divisor (am : a ∈ maximalIdeal A) (i : verticalPrimes f) :
    ∃! y : divisorScheme f a, divisorMap X (baseToGlobal f) a y = i.val := by
  let d := divisorMap X (baseToGlobal f) a
  have non : ¬ IsUnit (scalarStalk f i.val a) := by
    have H : a ∈ (f i.val).asIdeal := i.property.1.symm ▸ am
    rw [scalarStalk_center] at H
    exact H
  have mem : i.val ∈ Set.range d := (principal_range (baseToGlobal f a)).symm ▸
    (show i.val ∉ X.basicOpen (baseToGlobal f a) from fun h => non ((X.mem_basicOpen_top _ i.val).mp h))
  obtain ⟨y,hy⟩ := mem
  exact ⟨y,hy,fun z hz => d.isClosedEmbedding.injective (hz.trans hy.symm)⟩

include bir normal ha in
theorem hasDivisorEvaluation_of_no_vertical_prime (dim : (maximalIdeal A).height = 2)
    [IsReduced (curveRing a)] [IsEmpty (verticalPrimes f)] :
    HasDivisorEvaluation f a := by
  apply hasDivisorEvaluation_of_closed_fiber_vanishing f dim a ha bir
  intro t away
  by_contra nz
  obtain ⟨i,-⟩ := exists_nonzero_vertical_germ f bir normal a ha t nz away
  exact isEmptyElim i

end Resolution.Lipman
end LipmanVerticalDetection

/- Clear the poles of all representatives of finitely many local divisor
classes at once, with a fixed nonzero leading residue on one component. -/
noncomputable section LipmanUniformPoles
namespace Resolution.Lipman
open IsDiscreteValuationRing IsLocalRing
variable {ι : Type*} [Fintype ι] (V : ι → Type*) [∀ i, CommRing (V i)]
  [∀ i, IsDomain (V i)] [∀ i, IsDiscreteValuationRing (V i)]

theorem clear_congruent_exceptional_poles (a b r : ∀ i, V i)
    (an : ∀ i, a i ≠ 0) (bn : ∀ i, b i ≠ 0) (bm : ∀ i, b i ∈ IsLocalRing.maximalIdeal (V i))
    (pole : ∃ i, ¬ a i ∣ r i) :
    ∃ (i : ι) (m n : ℕ) (u : V i), 0 < m ∧ 0 < n ∧ IsUnit u ∧
      (∀ j (t : V j), a j ∣ t-r j → a j^m ∣ t^m*b j^n) ∧
      (∀ t z : V i, a i ∣ t-r i → t^m*b i^n = a i^m*z →
        residue (V i) z = residue (V i) u) := by
  classical
  let s (i) := if a i ∣ r i then a i else r i
  have cmp (i) : a i ∣ r i-s i := by
    dsimp [s]; split_ifs with h
    · exact dvd_sub h dvd_rfl
    · simp
  have sn (i) : s i ≠ 0 := by
    dsimp [s]; split_ifs with h
    · exact an i
    · exact fun hz => h (hz ▸ dvd_zero _)
  have ss (i) : addVal (V i) (s i) ≤ addVal (V i) (a i) := by
    dsimp [s]; split_ifs with h
    · rfl
    · exact le_of_lt (lt_of_not_ge (fun hh => h (addVal_le_iff_dvd.mp hh)))
  let A (i) := (addVal (V i) (a i)).toNat
  let B (i) := (addVal (V i) (b i)).toNat
  let S (i) := (addVal (V i) (s i)).toNat
  have ha (i) : addVal (V i) (a i) = A i := (ENat.natCast_toNat (addVal_eq_top_iff.not.mpr (an i))).symm
  have hb (i) : addVal (V i) (b i) = B i := (ENat.natCast_toNat (addVal_eq_top_iff.not.mpr (bn i))).symm
  have hs (i) : addVal (V i) (s i) = S i := (ENat.natCast_toNat (addVal_eq_top_iff.not.mpr (sn i))).symm
  have le (i) : S i ≤ A i := by exact_mod_cast (hs i ▸ ha i ▸ ss i)
  have pos (i) : 0 < B i := Nat.pos_of_ne_zero fun eq =>
    bm i (addVal_eq_zero_iff.mp ((hb i).trans (eq ▸ Nat.cast_zero)))
  obtain ⟨j,hj⟩ := pole
  have negative : S j < A j := by
    have H : addVal (V j) (s j) < addVal (V j) (a j) := by
      simpa only [s,if_neg hj] using lt_of_not_ge (fun h => hj (addVal_le_iff_dvd.mp h))
    rw [hs,ha,Nat.cast_lt] at H
    exact H
  obtain ⟨i,m,n,hm,hn,hi,clear,unit⟩ := clear_exceptional_poles V a b s A B S ha hb hs le pos ⟨j,negative⟩
  obtain ⟨u,hu⟩ := clear i
  have congr (j) (t : V j) (h : a j ∣ t-r j) : a j ∣ t-s j := by
    simpa only [sub_add_sub_cancel] using dvd_add h (cmp j)
  have ip : addVal (V i) (s i) < addVal (V i) (a i) := by rw [hs,ha,Nat.cast_lt]; exact hi
  refine ⟨i,m,n,u,hm,hn,unit u hu,?_,fun t z h hz =>
    (principal_part_independent (an i) ip (congr i t h) hu hz).symm⟩
  intro j t h
  by_cases pole' : addVal (V j) (s j) < addVal (V j) (a j)
  · have eq := order_of_congruent_lift pole' (congr j t h)
    have dvd : s j ∣ t := addVal_le_iff_dvd.mp eq.ge
    exact (clear j).trans (mul_dvd_mul_right (pow_dvd_pow_of_dvd dvd _) _)
  · have ds := addVal_le_iff_dvd.mp (le_of_not_gt pole')
    have dt : a j ∣ t := by simpa only [sub_add_cancel] using dvd_add (congr j t h) ds
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd dt _) _

end Resolution.Lipman
end LipmanUniformPoles

/- Simultaneous clearing of poles for all local lifts of a divisor section
supported over the closed point of a local surface. -/
noncomputable section LipmanDivisorPoles
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u

variable {X : Scheme.{u}} [IsIntegral X]

theorem dvr_stalk_of_coheight_one [IsLocallyNoetherian X] (x : X) (h : Order.coheight x = 1)
    (normal : IsIntegrallyClosed (X.presheaf.stalk x)) : IsDiscreteValuationRing (X.presheaf.stalk x) := by
  let R := X.presheaf.stalk x
  have dim : ringKrullDim R = 1 := by rw [ringKrullDim_stalk_eq_coheight,h]; rfl
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr dim.le
  have : Ring.DimensionLEOne R := ⟨fun {I} hI hp =>
    (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹Ring.KrullDimLE 1 R›) I hI hp⟩
  have : IsDedekindRing R := {}
  have non : ¬ IsField R := fun hf => zero_ne_one ((ringKrullDim_eq_zero_of_isField hf).symm.trans dim)
  exact ((IsDiscreteValuationRing.TFAE R non).out 2 0).mp (inferInstance : IsDedekindDomain R)

variable {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A]
    [IsNoetherianRing A] (f : X ⟶ Spec (.of A)) [IsProper f] (bir : Scheme.BirationalOver f (𝟙 _))
    (dim : (maximalIdeal A).height = 2) (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (a : A) (ha : a ≠ 0)

abbrev verticalDivisorPoints := {y : divisorScheme f a //
  (f (divisorMap X (baseToGlobal f) a y)).asIdeal = maximalIdeal A ∧
  Order.coheight (divisorMap X (baseToGlobal f) a y) = 1}

include bir dim normal ha in
theorem clear_vertical_divisor_classes (b : A) (bn : b ≠ 0) (bm : b ∈ maximalIdeal A)
    (s : Γ(divisorScheme f a,⊤)) (sn : s ≠ 0)
    (away : ∀ y : divisorScheme f a, (f (divisorMap X (baseToGlobal f) a y)).asIdeal ≠ maximalIdeal A →
        (divisorScheme f a).presheaf.germ ⊤ y trivial s = 0) :
    let d := divisorMap X (baseToGlobal f) a
    let x (i : verticalDivisorPoints f a) := d i.val
    let lift (i : verticalDivisorPoints f a) (t : X.presheaf.stalk (x i)) :=
      d.stalkMap i.val t = (divisorScheme f a).presheaf.germ ⊤ i.val trivial s
    ∃ (i : verticalDivisorPoints f a) (m n : ℕ) (u : X.presheaf.stalk (x i)),
      0 < m ∧ 0 < n ∧ IsUnit u ∧
      (∀ j t, lift j t → scalarStalk f (x j) a ^ m ∣ t ^ m * scalarStalk f (x j) b ^ n) ∧
      (∀ t z, lift i t → t ^ m * scalarStalk f (x i) b ^ n = scalarStalk f (x i) a ^ m * z →
        residue (X.presheaf.stalk (x i)) z = residue _ u) := by
  classical
  let d := divisorMap X (baseToGlobal f) a
  let I := verticalDivisorPoints f a
  let x (i : I) := d i.val
  let V (i : I) := X.presheaf.stalk (x i)
  let A' (i : I) := scalarStalk f (x i) a
  let B' (i : I) := scalarStalk f (x i) b
  let G (i : I) := (divisorScheme f a).presheaf.germ ⊤ i.val trivial s
  have := finite_verticalPrimes f bir dim
  let v (i : I) : verticalPrimes f := ⟨x i,i.property⟩
  have : Finite I := Finite.of_injective v fun i j h =>
    Subtype.ext (d.isClosedEmbedding.injective (congrArg (fun w : verticalPrimes f => w.val) h))
  letI : Fintype I := Fintype.ofFinite I
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have (i : I) : IsDiscreteValuationRing (V i) := dvr_stalk_of_coheight_one _ i.property.2 (normal _)
  have scalar_inj (i : I) : Function.Injective (scalarStalk f (x i)) :=
    (germ_injective_of_isIntegral X (U := ⊤) (x i) trivial).comp (birational_global_bijective f bir).1
  choose r hr using fun i : I => d.stalkMap_surjective i.val (G i)
  have equation_zero (i : I) : d.stalkMap i.val (A' i) = 0 := by
    obtain ⟨_,⟨U,hU,rfl⟩,hx,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (x i)) isOpen_univ
    have H := ConcreteCategory.congr_hom (d.germ_stalkMap U i.val hx) (restrictTop X U (baseToGlobal f a))
    have hz : d.app U (restrictTop X U (baseToGlobal f a)) = 0 := by
      change restrictTop X U _ ∈ RingHom.ker (d.app U).hom
      rw [affine_principal_ker (baseToGlobal f a) ⟨U,hU⟩]
      exact Ideal.mem_span_singleton_self _
    change d.stalkMap i.val (X.presheaf.germ ⊤ (x i) trivial (baseToGlobal f a)) = 0
    rw [← X.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) (x i) hx]
    exact H.trans (by rw [CommRingCat.comp_apply,hz]; exact map_zero _)
  have bad : ∃ i : I, ¬ A' i ∣ r i := by
    obtain ⟨k,y,hy,hn⟩ := exists_nonzero_vertical_germ f bir normal a ha s sn away
    let i : I := ⟨y,hy.symm ▸ k.property⟩
    refine ⟨i,fun h => hn ?_⟩
    obtain ⟨w,hw⟩ := h
    change G i = 0
    rw [← hr,hw,map_mul,equation_zero,zero_mul]
  have congr (i : I) (t : V i) (h : d.stalkMap i.val t = G i) : A' i ∣ t-r i := by
    apply principal_stalk_ker_mem_dvd (baseToGlobal f a) i.val
    rw [map_sub,h,hr,sub_self]
  have nonunit (i : I) : B' i ∈ maximalIdeal (V i) := by
    have H : b ∈ (f (x i)).asIdeal := i.property.1.symm ▸ bm
    rwa [scalarStalk_center] at H
  obtain ⟨i,m,n,u,hm,hn,hu,clear,eq⟩ := clear_congruent_exceptional_poles (fun i => (V i : Type u)) A' B' r
    (fun i => (map_ne_zero_iff _ (scalar_inj i)).mpr ha)
    (fun i => (map_ne_zero_iff _ (scalar_inj i)).mpr bn) nonunit bad
  exact ⟨i,m,n,u,hm,hn,hu,fun j t h => clear j t (congr j t h),fun t z h hz => eq t z (congr i t h) hz⟩

end Resolution.Lipman
end LipmanDivisorPoles

/- Regularity on affine charts of the cleared powers of lifts of a
vertical divisor section. -/
noncomputable section LipmanDivisorCharts
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u

variable {A : Type u} [CommRing A] [IsLocalRing A] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A)) (a : A)
abbrev chartLifts (s : Γ(divisorScheme f a,⊤)) {U : X.Opens} (t : Γ(X,U)) :=
  (divisorMap X (baseToGlobal f) a).app U t =
    restrictTop (divisorScheme f a) ((divisorMap X (baseToGlobal f) a) ⁻¹ᵁ U) s

theorem divisor_chart_lift (s : Γ(divisorScheme f a,⊤)) {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ t : Γ(X,U), chartLifts f a s t :=
  (divisorIdeal X (baseToGlobal f) a).subschemeι_app_surjective ⟨U,hU⟩ _

theorem divisor_chart_stalk (s : Γ(divisorScheme f a,⊤)) {U : X.Opens} (t : Γ(X,U))
    (lift : chartLifts f a s t) (y : divisorScheme f a) (hy : divisorMap X (baseToGlobal f) a y ∈ U) :
    let d := divisorMap X (baseToGlobal f) a
    d.stalkMap y (X.presheaf.germ U (d y) hy t) = (divisorScheme f a).presheaf.germ ⊤ y trivial s := by
  let d := divisorMap X (baseToGlobal f) a
  let Z := divisorScheme f a
  exact (ConcreteCategory.congr_hom (d.germ_stalkMap U y hy) t).trans <|
    (congrArg (Z.presheaf.germ (d ⁻¹ᵁ U) y hy) lift).trans
      (Z.presheaf.germ_res_apply (homOfLE (show d ⁻¹ᵁ U ≤ ⊤ from le_top)) y hy s)

theorem chart_dvd_away (s : Γ(divisorScheme f a,⊤))
    (away : ∀ y : divisorScheme f a, (f (divisorMap X (baseToGlobal f) a y)).asIdeal ≠ maximalIdeal A →
        (divisorScheme f a).presheaf.germ ⊤ y trivial s = 0)
    {U : X.Opens} (t : Γ(X,U)) (lift : chartLifts f a s t)
    (x : X) (hx : x ∈ U) (horizontal : (f x).asIdeal ≠ maximalIdeal A) :
    scalarStalk f x a ∣ X.presheaf.germ U x hx t := by
  let d := divisorMap X (baseToGlobal f) a
  by_cases inZ : x ∈ Set.range d
  · obtain ⟨w,rfl⟩ := inZ
    exact principal_stalk_ker_mem_dvd (baseToGlobal f a) w _
      ((divisor_chart_stalk f a s t lift w hx).trans (away w horizontal))
  · have unit : IsUnit (X.presheaf.germ ⊤ x trivial (baseToGlobal f a)) :=
      (X.mem_basicOpen_top _ x).mp (not_not.mp (fun h => inZ ((principal_range (baseToGlobal f a)).symm ▸ h)))
    exact unit.dvd

variable [IsIntegral X] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  [IsProper f] (bir : Scheme.BirationalOver f (𝟙 _))
  (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (ha : a ≠ 0)

include bir normal ha in
theorem affine_chart_clear (b : A) (m n : ℕ) (s : Γ(divisorScheme f a,⊤))
    (away : ∀ y : divisorScheme f a, (f (divisorMap X (baseToGlobal f) a y)).asIdeal ≠ maximalIdeal A →
        (divisorScheme f a).presheaf.germ ⊤ y trivial s = 0)
    (vertical : ∀ (y : divisorScheme f a) (t : X.presheaf.stalk (divisorMap X (baseToGlobal f) a y)),
      (f (divisorMap X (baseToGlobal f) a y)).asIdeal = maximalIdeal A →
      Order.coheight (divisorMap X (baseToGlobal f) a y) = 1 →
      (divisorMap X (baseToGlobal f) a).stalkMap y t = (divisorScheme f a).presheaf.germ ⊤ y trivial s →
      scalarStalk f (divisorMap X (baseToGlobal f) a y) a ^ m ∣ t ^ m * scalarStalk f (divisorMap X (baseToGlobal f) a y) b ^ n)
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (t : Γ(X,U)) (lift : chartLifts f a s t) :
    (restrictTop X U (baseToGlobal f a))^m ∣ t^m * (restrictTop X U (baseToGlobal f b))^n := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have an : baseToGlobal f a ≠ 0 := fun h => ha ((birational_global_bijective f bir).1 (h.trans (map_zero _).symm))
  have dn : restrictTop X U (baseToGlobal f a) ≠ 0 := fun h => an
    ((map_injective_of_isIntegral X (homOfLE (show U ≤ ⊤ from le_top))) (h.trans (map_zero _).symm))
  apply affine_dvd_of_codimension_one normal hU (pow_ne_zero _ dn)
  intro x hx hc
  have eq (v : A) : X.presheaf.germ U x hx (restrictTop X U (baseToGlobal f v)) = scalarStalk f x v :=
    X.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) x hx _
  simp only [map_pow,map_mul,eq]
  let d := divisorMap X (baseToGlobal f) a
  by_cases inZ : x ∈ Set.range d
  · obtain ⟨w,rfl⟩ := inZ
    by_cases hv : (f (d w)).asIdeal = maximalIdeal A
    · exact vertical w _ hv hc (divisor_chart_stalk f a s t lift w hx)
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (chart_dvd_away f a s away t lift _ hx hv) m) _
  · have unit : IsUnit (scalarStalk f x a) := (X.mem_basicOpen_top _ x).mp
      (not_not.mp (fun h => inZ ((principal_range (baseToGlobal f a)).symm ▸ h)))
    exact (unit.pow m).dvd

end Resolution.Lipman
end LipmanDivisorCharts

/- A common unit residue at the generic point of an integral closed
subscheme determines the same nonzero rational function on every chart. -/
noncomputable section LipmanExceptionalValues
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u

private theorem eq_of_residue_eq_into_field {R K : Type*} [CommRing R] [IsLocalRing R] [Field K]
    (j : R →+* K) [IsLocalHom j] {t u : R} (h : residue R t = residue R u) : j t = j u := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  by_contra hn
  have H : t-u ∈ maximalIdeal R := (residue_eq_zero_iff _).mp (by rw [map_sub,h,sub_self])
  exact H (isUnit_of_map_unit j _ (isUnit_iff_ne_zero.mpr hn))

theorem common_generic_value {E X : Scheme.{u}} [IsIntegral E] (e : E ⟶ X) {x : X}
    (center : e (genericPoint E) = x) (u : X.presheaf.stalk x) (unit : IsUnit u) :
    ∃ z : E.functionField, z ≠ 0 ∧ ∀ (U : X.Opens) (hx : x ∈ U) (q : Γ(X,U)),
      residue _ (X.presheaf.germ U x hx q) = residue _ u →
      ∀ (y : E) (hy : e y ∈ U), algebraMap (E.presheaf.stalk y) E.functionField
        (e.stalkMap y (X.presheaf.germ U (e y) hy q)) = z := by
  subst x
  let η := genericPoint E
  let j : X.presheaf.stalk (e η) →+* E.functionField := (e.stalkMap η).hom
  have : IsLocalHom j := inferInstanceAs (IsLocalHom (e.stalkMap η).hom)
  refine ⟨j u,(unit.map j).ne_zero,fun U hx q eq y hy => ?_⟩
  have val := eq_of_residue_eq_into_field j eq
  have : Nonempty (e ⁻¹ᵁ U) := ⟨⟨y,hy⟩⟩
  calc
    _ = E.germToFunctionField (e ⁻¹ᵁ U) (e.app U q) := by
      rw [e.germ_stalkMap_apply]
      exact E.algebraMap_germ_eq_germToFunctionField hy _
    _ = j (X.presheaf.germ U (e η) hx q) := (e.germ_stalkMap_apply U η hx q).symm
    _ = _ := val

variable {A : Type u} [CommRing A] [IsLocalRing A] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

theorem generic_point_of_exceptionalCurve (x : X) :
    letI := integral_pointClosure (f.fiber (f x)) (f.asFiber x)
    exceptionalCurveι f x (genericPoint (exceptionalCurve f x)) = x := by
  let g := (f.fiber (f x)).fromSpecResidueField (f.asFiber x)
  have := integral_pointClosure (f.fiber (f x)) (f.asFiber x)
  have H := congrArg (fun (t : _ ⟶ f.fiber (f x)) =>
    t (genericPoint (Spec ((f.fiber (f x)).residueField (f.asFiber x))))) g.toImage_imageι
  have eq : g.imageι (genericPoint g.image) = f.asFiber x := by
    rw [← image_generic g.toImage]
    exact H.trans (Scheme.fromSpecResidueField_apply _ _)
  exact (congrArg (f.fiberι (f x)) eq).trans (f.fiberι_asFiber _)

end Resolution.Lipman
end LipmanExceptionalValues

/- A chart at a transverse point can be chosen to avoid the other exceptional
prime divisors. Divisibility there forces the leading function to vanish. -/
noncomputable section LipmanTransverseChart
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Opposite
universe u

variable {X : Scheme.{u}}

theorem affine_factors_near_point (w : Γ(X,⊤)) (x : X) (g : X.presheaf.stalk x)
    (divides : g ∣ X.presheaf.germ ⊤ x trivial w) (O : X.Opens) (xo : x ∈ O) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hx : x ∈ U), U ≤ O ∧
      ∃ (G H : Γ(X,U)), X.presheaf.germ U x hx G = g ∧ restrictTop X U w = G*H := by
  obtain ⟨h,hh⟩ := divides
  obtain ⟨V,hV,hxV,gV,hg⟩ := X.presheaf.exists_le_germ_eq g xo
  obtain ⟨W,hW,hxW,hW',hh'⟩ := X.presheaf.exists_le_germ_eq h hxV
  let G := X.presheaf.map (homOfLE hW).op gV
  have gW : X.presheaf.germ W x hxW G = g := (X.presheaf.germ_res_apply _ x hxW gV).trans hg
  have equal : X.presheaf.germ W x hxW (restrictTop X W w) = X.presheaf.germ W x hxW (G*hW') := by
    rw [map_mul,gW,hh',← hh]
    exact X.presheaf.germ_res_apply _ x hxW _
  have basis : Opens.IsBasis (Set.range (Subtype.val : X.affineOpens → X.Opens)) := by
    simpa only [Subtype.range_coe] using X.isBasis_affineOpens
  obtain ⟨_,hx,⟨U,rfl⟩,le,_,eq⟩ := TopCat.Presheaf.germ_eq_of_isBasis basis X.presheaf x hxW hxW equal
  refine ⟨U,U.property,hx,le.trans (hW.trans hV),X.presheaf.map (homOfLE le).op G,
    X.presheaf.map (homOfLE le).op hW', (X.presheaf.germ_res_apply _ x hx G).trans gW, ?_⟩
  exact (restrictTop_res X (homOfLE le) w).trans (eq.trans (map_mul _ _ _))

variable {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  [IsLocalRing A] [IsIntegral X] (f : X ⟶ Spec (.of A)) [IsProper f] (bir : Scheme.BirationalOver f (𝟙 _))
  (dim : (maximalIdeal A).height = 2)

include bir dim in
theorem affine_chart_at_transverse_point (b : A) (i : verticalPrimes f) (y : exceptionalCurve f i.val)
    (avoid : ∀ j : verticalPrimes f, j ≠ i → exceptionalCurveι f i.val y ∉ Set.range (exceptionalCurveι f j.val))
    (g : X.presheaf.stalk (exceptionalCurveι f i.val y))
    (nonzero : (exceptionalCurveι f i.val).stalkMap y g ≠ 0)
    (divides : g ∣ scalarStalk f (exceptionalCurveι f i.val y) b) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hy : exceptionalCurveι f i.val y ∈ U) (G H : Γ(X,U)),
      X.presheaf.germ U (exceptionalCurveι f i.val y) hy G = g ∧ restrictTop X U (baseToGlobal f b) = G*H ∧
      ∀ (j : verticalPrimes f) (hj : j.val ∈ U), IsUnit (X.presheaf.germ U j.val hj G) := by
  classical
  have := finite_verticalPrimes f bir dim
  let E := exceptionalCurve f i.val
  let e := exceptionalCurveι f i.val
  have : IsIntegral E := integral_pointClosure _ _
  let η := genericPoint E
  have center : e η = i.val := generic_point_of_exceptionalCurve f i.val
  let C := ⋃ j : {j : verticalPrimes f // j ≠ i}, Set.range (exceptionalCurveι f j.val.val)
  have hc : IsClosed C := isClosed_iUnion_of_finite fun j => by
    rw [range_exceptionalCurve f j.val.val j.val.property.1]
    exact isClosed_closure
  let O : X.Opens := ⟨Cᶜ,hc.isOpen_compl⟩
  have yo : e y ∈ O := fun h => by
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact avoid j.val j.property hj
  obtain ⟨U,hU,hy,inc,G,H,hg,fac⟩ := affine_factors_near_point (baseToGlobal f b) (e y) g divides O yo
  refine ⟨U,hU,hy,G,H,hg,fac,fun j hj => ?_⟩
  have eq : j = i := by
    by_contra hn
    exact inc hj (Set.mem_iUnion.mpr ⟨⟨j,hn⟩,(range_exceptionalCurve f j.val j.property.1).symm ▸ subset_closure (Set.mem_singleton _)⟩)
  subst j
  have hη : e η ∈ U := center.symm ▸ hj
  have : Nonempty (e ⁻¹ᵁ U) := ⟨⟨y,hy⟩⟩
  have hn : e.app U G ≠ 0 := by
    intro hz
    exact nonzero ((congrArg (e.stalkMap y) hg.symm).trans <|
      (e.germ_stalkMap_apply U y hy G).trans ((congrArg (E.presheaf.germ (e ⁻¹ᵁ U) y hy) hz).trans (map_zero _)))
  have hfield : (e.stalkMap η) (X.presheaf.germ U (e η) hη G) ≠ 0 :=
    (e.germ_stalkMap_apply U η hη G).symm ▸ (map_ne_zero_iff _ (E.germToFunctionField_injective (e ⁻¹ᵁ U))).mpr hn
  have hu : IsUnit (X.presheaf.germ U (e η) hη G) := isUnit_of_map_unit (e.stalkMap η).hom _
    ((isUnit_iff_ne_zero (G₀ := E.functionField)).mpr hfield)
  let P (p : X) := ∀ hp : p ∈ U, IsUnit (X.presheaf.germ U p hp G)
  have hP : P (e η) := fun _ => hu
  exact (center ▸ hP : P i.val) hj

private theorem factor_of_cleared {R : Type*} [CommRing R] [IsDomain R]
    {a b g t q : R} {m n : ℕ} (an : a ≠ 0) (dt : a ∣ t) (gb : g ∣ b)
    (hn : 0 < n) (eq : t^m * b^n = a^m*q) : g ∣ q := by
  obtain ⟨r,hr⟩ := dt
  have qeq : q = r^m * b^n := mul_left_cancel₀ (pow_ne_zero _ an) (by rw [← eq,hr,mul_pow,mul_assoc])
  rw [qeq]
  exact dvd_mul_of_dvd_right (gb.trans (dvd_pow_self _ hn.ne')) _

include bir in
theorem affine_transverse_divides
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (a b : A) (ha : a ≠ 0)
    (s : Γ(divisorScheme f a,⊤))
    (away : ∀ y : divisorScheme f a, (f (divisorMap X (baseToGlobal f) a y)).asIdeal ≠ maximalIdeal A →
      (divisorScheme f a).presheaf.germ ⊤ y trivial s = 0)
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (t G q : Γ(X,U)) (lift : chartLifts f a s t)
    (gn : G ≠ 0) (gb : G ∣ restrictTop X U (baseToGlobal f b))
    (vunit : ∀ (j : verticalPrimes f) (hj : j.val ∈ U), IsUnit (X.presheaf.germ U j.val hj G))
    {m n : ℕ} (hn : 0 < n)
    (eq : t^m * (restrictTop X U (baseToGlobal f b))^n = (restrictTop X U (baseToGlobal f a))^m*q) :
    G ∣ q := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  apply affine_dvd_of_codimension_one normal hU gn
  intro x hx hc
  by_cases hv : (f x).asIdeal = maximalIdeal A
  · exact (vunit ⟨x,hv,hc⟩ hx).dvd
  let j := X.presheaf.germ U x hx
  have val (v : A) : j (restrictTop X U (baseToGlobal f v)) = scalarStalk f x v :=
    X.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) x hx _
  have inj : Function.Injective (scalarStalk f x) :=
    (germ_injective_of_isIntegral X (U := ⊤) x trivial).comp (birational_global_bijective f bir).1
  apply factor_of_cleared ((map_ne_zero_iff _ inj).mpr ha) (chart_dvd_away f a s away t lift x hx hv)
    (val b ▸ map_dvd j.hom gb) hn
  simpa only [map_mul,map_pow,val] using congrArg j eq

end Resolution.Lipman
end LipmanTransverseChart

/- Vanishing of vertical sections of a principal divisor and the uniform
divisor cokernel length bound of Stacks 0AXJ on algebraic local surfaces. -/
noncomputable section LipmanVerticalVanishing
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
variable {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of A)) [IsProper f]

theorem vertical_section_zero [IsNoetherianRing A] (bir : Scheme.BirationalOver f (𝟙 _))
    (dim : (maximalIdeal A).height = 2) (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (a : A) (ha : a ≠ 0) (s : Γ(divisorScheme f a,⊤))
    (away : ∀ y : divisorScheme f a, (f (divisorMap X (baseToGlobal f) a y)).asIdeal ≠ maximalIdeal A →
      (divisorScheme f a).presheaf.germ ⊤ y trivial s = 0) : s = 0 := by
  classical
  by_contra sn
  obtain ⟨j,-⟩ := exists_nonzero_vertical_germ f bir normal a ha s sn away
  have : Nonempty (verticalPrimes f) := ⟨j⟩
  obtain ⟨b,bm,bn,trans⟩ := transverse_on_vertical_primes f bir dim
  obtain ⟨k,m,n,u,_,hn,hu,clear,res⟩ := clear_vertical_divisor_classes f bir dim normal a ha b bn bm s sn away
  let d := divisorMap X (baseToGlobal f) a
  let i : verticalPrimes f := ⟨d k.val,k.property⟩
  let E := exceptionalCurve f i.val
  let e := exceptionalCurveι f i.val
  have : IsIntegral E := integral_pointClosure _ _
  have center : e (genericPoint E) = d k.val := generic_point_of_exceptionalCurve f i.val
  obtain ⟨z,zn,val⟩ := common_generic_value e center u hu
  have chart_value (w : E) (U : X.Opens) (hU : IsAffineOpen U) (hw : e w ∈ U) :
      ∃ (t q : Γ(X,U)), chartLifts f a s t ∧
        t^m * (restrictTop X U (baseToGlobal f b))^n = (restrictTop X U (baseToGlobal f a))^m*q ∧
        algebraMap (E.presheaf.stalk w) E.functionField (e.stalkMap w (X.presheaf.germ U (e w) hw q)) = z := by
    have : Nonempty U := ⟨⟨e w,hw⟩⟩
    obtain ⟨t,ht⟩ := divisor_chart_lift f a s hU
    obtain ⟨q,hq⟩ := affine_chart_clear f a bir normal ha b m n s away
      (fun y t hv hc h => clear (⟨y,hv,hc⟩ : verticalDivisorPoints f a) t h) hU t ht
    have hη : genericPoint E ∈ e ⁻¹ᵁ U := (genericPoint_specializes w).mem_open (e ⁻¹ᵁ U).isOpen hw
    have hk : d k.val ∈ U := center ▸ (show e (genericPoint E) ∈ U from hη)
    refine ⟨t,q,ht,hq,val U hk q (res _ _ (divisor_chart_stalk f a s t ht k.val hk) ?_) w hw⟩
    let j := X.presheaf.germ U (d k.val) hk
    have jv (v : A) : j (restrictTop X U (baseToGlobal f v)) = scalarStalk f (d k.val) v :=
      X.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) _ hk _
    simpa only [map_mul,map_pow,jv] using congrArg j hq
  have reg (w : E) : ∃ t : E.presheaf.stalk w, algebraMap _ E.functionField t = z := by
    obtain ⟨_,⟨U,hU,rfl⟩,hw,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (e w)) isOpen_univ
    obtain ⟨t,q,ht,hq,hw'⟩ := chart_value w U hU hw
    exact ⟨_,hw'⟩
  obtain ⟨w,_,avoid,g,gm,gn,gb⟩ := trans i
  obtain ⟨U,hU,hw,G,H,hg,bfac,vunit⟩ := affine_chart_at_transverse_point f bir dim b i w avoid g gn gb
  have : Nonempty U := ⟨⟨e w,hw⟩⟩
  obtain ⟨t,q,ht,hq,hw'⟩ := chart_value w U hU hw
  have Gn : G ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hg
    exact gn (hg ▸ map_zero _)
  obtain ⟨h,hh⟩ := affine_transverse_divides f bir normal a b ha s away hU t G q ht Gn ⟨H,bfac⟩ vunit hn hq
  have qm : e.stalkMap w (X.presheaf.germ U (e w) hw q) ∈ maximalIdeal (E.presheaf.stalk w) := by
    rw [hh,map_mul,hg,map_mul]
    exact (maximalIdeal _).mul_mem_right _ (fun u => gm (isUnit_of_map_unit (e.stalkMap w).hom _ u))
  let K := ((Spec (.of A)).residueField (f i.val) : Type u)
  let p : E ⟶ Spec (.of K) := exceptionalCurveToField f i.val
  have : UniversallyClosed p := (proper_exceptionalCurveToField f i.val).toUniversallyClosed
  exact zn (zero_of_regular_everywhere_and_zero_at E p z reg w _ qm hw')

/-- The uniform length bound, independent of the normal modification. -/
theorem uniform_divisor_cokernel_length (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : (maximalIdeal A).height = 2) (a : A) (ha : a ≠ 0) :
    ∃ B : ℕ, ∀ {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ Spec (.of A)) [IsProper p],
      Scheme.BirationalOver p (𝟙 _) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
        Module.length A (divisorCokernel p a) ≤ B := by
  have := Algebra.EssFiniteType.isNoetherianRing k A
  exact uniform_cokernel_bound_of_vertical_vanishing k dim
    (fun c _ cn _ {Y} _ p _ bir normal => vertical_section_zero p bir dim normal c cn) a ha

open CategoryTheory.Abelian in
attribute [local instance] HasExt.standard in
/-- Uniform bound for the submodule killed by a fixed scalar in the first
cohomology of the structure sheaf of every normal modification (Stacks 0AXK). -/
theorem uniform_H1_torsion_length (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : (maximalIdeal A).height = 2) (a : A) (ha : a ≠ 0) :
    ∃ B : ℕ, ∀ {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ Spec (.of A)) [IsProper p],
      Scheme.BirationalOver p (𝟙 _) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
        Module.length A (Submodule.torsionBy A (firstCohomology Y A (structureModule Y (baseToGlobal p))) a) ≤ B := by
  obtain ⟨B,hB⟩ := uniform_divisor_cokernel_length k dim a ha
  refine ⟨B,fun {Y} _ p _ bir normal => ?_⟩
  rw [← (modificationDivisorTorsion p bir a ha).length_eq]
  exact hB p bir normal

end Resolution.Lipman
end LipmanVerticalVanishing
