/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

import research.Resolution.ProperPointExtension
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.Properties

/-! The affine blow-up definitions and chart calculations below come from NYLL,
commit 85d94d1c4ede2fc5ccd78348876dd22a290185e8. Adapted for Mathlib v4.33.1. -/

noncomputable section

universe u

open Polynomial DirectSum

namespace ReesAlgebra

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The degree `n` monomial with an actual coefficient in `I ^ n`. -/
def monomial (n : ℕ) : ↥(I ^ n) →ₗ[R] reesAlgebra I where
  toFun r := ⟨Polynomial.monomial n r.val, reesAlgebra.monomial_mem.mpr r.property⟩
  map_add' r s := Subtype.ext ((Polynomial.monomial n).map_add r.val s.val)
  map_smul' r s := Subtype.ext ((Polynomial.monomial n).map_smul r s.val)

/-- The native homogeneous degree `n` submodule of the Rees algebra. -/
def homogeneousPart (n : ℕ) : Submodule R (reesAlgebra I) := (monomial I n).range

/-- The actual degree `n` component of an element of the Rees algebra. -/
def component (p : reesAlgebra I) (n : ℕ) : homogeneousPart I n :=
  ⟨monomial I n ⟨p.val.coeff n, p.property n⟩, ⟨⟨p.val.coeff n, p.property n⟩, rfl⟩⟩

lemma homogeneousPart_monomial_coeff (n : ℕ) (x : homogeneousPart I n) :
    x.val.val = Polynomial.monomial n (x.val.val.coeff n) := by
  obtain ⟨r, hr⟩ := x.property
  have hx : x.val.val = Polynomial.monomial n r.val :=
    congrArg (fun p : reesAlgebra I => p.val) hr.symm
  rw [hx, Polynomial.coeff_monomial_same]

lemma homogeneousPart_coeff (n m : ℕ) (x : homogeneousPart I n) :
    x.val.val.coeff m = if n = m then x.val.val.coeff n else 0 :=
  (congrArg (fun p : R[X] => p.coeff m) (homogeneousPart_monomial_coeff I n x)).trans
    Polynomial.coeff_monomial

private lemma component_coeff (p : reesAlgebra I) (n : ℕ) :
    (component I p n).val.val.coeff n = p.val.coeff n :=
  Polynomial.coeff_monomial_same n _

private lemma coefficient_sum (x : ⨁ n, homogeneousPart I n) (n : ℕ) :
    (DirectSum.coeAddMonoidHom (homogeneousPart I) x).val.coeff n =
      (x n).val.val.coeff n := by
  induction x using DirectSum.induction_on with
  | zero => rfl
  | of m x =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases h : m = n
    · subst m
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne (β := fun n => ↥(homogeneousPart I n)) m n x (Ne.symm h)]
      exact (homogeneousPart_coeff I m n x).trans (if_neg h)
  | add x y hx hy =>
    simp only [map_add, Subalgebra.coe_add, Polynomial.coeff_add, DirectSum.add_apply,
      Submodule.coe_add, hx, hy]

/-- Decompose a Rees algebra element into its finitely supported homogeneous components. -/
def decomposition (p : reesAlgebra I) : ⨁ n, homogeneousPart I n :=
  DirectSum.mk (fun n => homogeneousPart I n) p.val.support
    (fun n => component I p n.val)

private lemma decomposition_apply (p : reesAlgebra I) (n : ℕ) :
    decomposition I p n = component I p n := by
  classical
  by_cases hn : n ∈ p.val.support
  · exact DirectSum.mk_apply_of_mem hn
  · have hp : p.val.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [decomposition, DirectSum.mk_apply_of_notMem hn]
    apply Subtype.ext
    apply Subtype.ext
    change 0 = Polynomial.monomial n (p.val.coeff n)
    rw [hp, map_zero]

/-- Summing the homogeneous decomposition recovers the original Rees algebra element. -/
lemma decomposition_leftInverse :
    Function.LeftInverse (DirectSum.coeAddMonoidHom (homogeneousPart I)) (decomposition I) := by
  intro p
  apply Subtype.ext
  apply Polynomial.ext
  intro n
  rw [coefficient_sum, decomposition_apply, component_coeff]

/-- Decomposing a sum of homogeneous components recovers the original direct-sum element. -/
lemma decomposition_rightInverse :
    Function.RightInverse (DirectSum.coeAddMonoidHom (homogeneousPart I)) (decomposition I) := by
  intro x
  apply DFinsupp.ext
  intro n
  rw [decomposition_apply]
  apply Subtype.ext
  apply Subtype.ext
  change Polynomial.monomial n
      ((DirectSum.coeAddMonoidHom (homogeneousPart I) x).val.coeff n) = (x n).val.val
  rw [coefficient_sum]
  exact (homogeneousPart_monomial_coeff I n (x n)).symm

instance : SetLike.GradedMonoid (homogeneousPart I) where
  one_mem := by
    let r : ↥(I ^ 0) := ⟨1, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
    refine ⟨r, ?_⟩
    apply Subtype.ext
    exact Polynomial.monomial_zero_left.trans (map_one Polynomial.C)
  mul_mem := by
    intro n m x y hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    have hab : a.val * b.val ∈ I ^ (n + m) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul a.property b.property
    refine ⟨⟨a.val * b.val, hab⟩, ?_⟩
    apply Subtype.ext
    exact (Polynomial.monomial_mul_monomial n m a.val b.val).symm

/-- The Rees algebra has its actual nonnegative grading by ideal powers. -/
instance gradedAlgebra : GradedAlgebra (homogeneousPart I) where
  __ := (inferInstance : SetLike.GradedMonoid (homogeneousPart I))
  decompose' := decomposition I
  left_inv := decomposition_leftInverse I
  right_inv := decomposition_rightInverse I

/-- The actual degree-zero part of the Rees algebra is the coefficient ring. -/
def degreeZeroEquiv : R ≃+* homogeneousPart I 0 where
  toFun r := ⟨algebraMap R (reesAlgebra I) r, by
    let a : ↥(I ^ 0) := ⟨r, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
    refine ⟨a, ?_⟩
    apply Subtype.ext
    change Polynomial.monomial 0 r = Polynomial.C r
    exact Polynomial.monomial_zero_left (R := R) (a := r)⟩
  invFun x := x.val.val.coeff 0
  left_inv r := Polynomial.coeff_C_zero
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change Polynomial.C (x.val.val.coeff 0) = x.val.val
    exact Polynomial.monomial_zero_left.symm.trans
      (homogeneousPart_monomial_coeff I 0 x).symm
  map_add' r s := Subtype.ext (map_add (algebraMap R (reesAlgebra I)) r s)
  map_mul' r s := Subtype.ext (map_mul (algebraMap R (reesAlgebra I)) r s)

/-- Finite generation of the ideal makes its actual Rees algebra of finite
type over its degree-zero part, with no Noetherian hypothesis on the ring. -/
theorem finiteType_degreeZero (hI : I.FG) :
    Algebra.FiniteType (homogeneousPart I 0) (reesAlgebra I) := by
  obtain ⟨s, hs⟩ := (reesAlgebra I).fg_top.mpr (reesAlgebra.fg hI)
  refine ⟨⟨s, ?_⟩⟩
  apply top_unique
  intro x _
  have hx : x ∈ Algebra.adjoin R (s : Set (reesAlgebra I)) := by
    rw [hs]
    exact Algebra.mem_top
  refine Algebra.adjoin_induction (R := R)
    (p := fun x _ => x ∈ Algebra.adjoin (homogeneousPart I 0) (s : Set (reesAlgebra I)))
    (fun x hx => Algebra.subset_adjoin hx) (fun r => ?_)
    (fun x y _ _ hx hy => Subalgebra.add_mem _ hx hy)
    (fun x y _ _ hx hy => Subalgebra.mul_mem _ hx hy) hx
  exact (Algebra.adjoin (homogeneousPart I 0) (s : Set (reesAlgebra I))).algebraMap_mem
    (degreeZeroEquiv I r)

end ReesAlgebra

end

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The affine blowup is Proj of the graded polynomial Rees subalgebra. -/
def affineBlowup : Scheme.{u} := Proj (ReesAlgebra.homogeneousPart I)

/-- The actual structure map of the affine blowup to the coefficient spectrum. -/
def affineBlowupMap : affineBlowup I ⟶ Spec (.of R) :=
  Proj.toSpecZero (ReesAlgebra.homogeneousPart I) ≫
    Spec.map (RingEquiv.toCommRingCatIso (R := R)
      (S := ↥(ReesAlgebra.homogeneousPart I 0)) (ReesAlgebra.degreeZeroEquiv I)).hom

/-- Blowing up a finitely generated ideal in an affine scheme is proper. -/
theorem affineBlowupMap_isProper (hI : I.FG) : IsProper (affineBlowupMap I) := by
  have : Algebra.FiniteType (ReesAlgebra.homogeneousPart I 0) (reesAlgebra I) :=
    ReesAlgebra.finiteType_degreeZero I hI
  have : IsProper (Proj.toSpecZero (ReesAlgebra.homogeneousPart I)) := inferInstance
  let e : CommRingCat.of R ≅ CommRingCat.of ↥(ReesAlgebra.homogeneousPart I 0) :=
    (ReesAlgebra.degreeZeroEquiv I).toCommRingCatIso
  have : IsProper (Spec.map e.hom) := inferInstance
  unfold affineBlowupMap
  exact inferInstanceAs
    (IsProper (Proj.toSpecZero (ReesAlgebra.homogeneousPart I) ≫ Spec.map e.hom))

end AlgebraicGeometry

end

noncomputable section

universe u

open Polynomial

namespace ReesAlgebra

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The actual degree-one element `aT` attached to `a ∈ I`. -/
def degreeOne (a : I) : reesAlgebra I :=
  monomial I 1 ⟨a.val, by rw [pow_one]; exact a.property⟩

lemma degreeOne_mem (a : I) : degreeOne I a ∈ homogeneousPart I 1 :=
  ⟨⟨a.val, by rw [pow_one]; exact a.property⟩, rfl⟩

/-- The ideal's degree-one elements generate its actual Rees algebra. -/
theorem adjoin_degreeOne : Algebra.adjoin R (Set.range (degreeOne I)) = ⊤ := by
  apply Subalgebra.map_injective (f := (reesAlgebra I).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
  have hi : (reesAlgebra I).val '' Set.range (degreeOne I) =
      (Submodule.map (Polynomial.monomial 1 : R →ₗ[R] R[X]) I : Set R[X]) := by
    apply Set.ext
    intro p
    constructor
    · rintro ⟨q, ⟨a, rfl⟩, rfl⟩
      exact ⟨a.val, a.property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨degreeOne I ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  rw [hi]
  exact adjoin_monomial_eq_reesAlgebra (R := R) (I := I)

/-- The same concrete degree-one family generates over the native degree-zero
ring used by Proj. -/
theorem adjoin_degreeOne_degreeZero :
    Algebra.adjoin (homogeneousPart I 0) (Set.range (degreeOne I)) = ⊤ := by
  apply top_unique
  intro x _
  have hx : x ∈ Algebra.adjoin R (Set.range (degreeOne I)) := by
    rw [adjoin_degreeOne]
    trivial
  refine Algebra.adjoin_induction (R := R)
    (p := fun x _ => x ∈ Algebra.adjoin (homogeneousPart I 0) (Set.range (degreeOne I)))
    (fun x hx => Algebra.subset_adjoin hx) (fun r => ?_)
    (fun x y _ _ hx hy => Subalgebra.add_mem _ hx hy)
    (fun x y _ _ hx hy => Subalgebra.mul_mem _ hx hy) hx
  exact (Algebra.adjoin (homogeneousPart I 0) (Set.range (degreeOne I))).algebraMap_mem
    (degreeZeroEquiv I r)

end ReesAlgebra

end

noncomputable section

universe u

namespace ReesAlgebra

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The native homogeneous localization at the degree-one element `aT`. -/
abbrev Chart (a : I) :=
  HomogeneousLocalization.Away (homogeneousPart I) (degreeOne I a)

/-- The actual coefficient homomorphism to a degree-one chart. -/
def coefficientToChart (a : I) : R →+* Chart I a :=
  (HomogeneousLocalization.fromZeroRingHom (homogeneousPart I)
    (Submonoid.powers (degreeOne I a))).comp (degreeZeroEquiv I).toRingHom

/-- The actual homogeneous fraction `(bT)/(aT)` in the chart at `aT`. -/
def chartRatio (a b : I) : Chart I a :=
  HomogeneousLocalization.Away.mk (homogeneousPart I) (degreeOne_mem I a) 1
    (degreeOne I b) (by simpa only [one_smul] using degreeOne_mem I b)

/-- Evaluation of the coefficient map in the ordinary localization. -/
lemma val_coefficientToChart (a : I) (r : R) :
    (coefficientToChart I a r).val =
      Localization.mk (algebraMap R (reesAlgebra I) r)
        (1 : Submonoid.powers (degreeOne I a)) := rfl

/-- Evaluation of the actual degree-one fraction. -/
lemma val_chartRatio (a b : I) :
    (chartRatio I a b).val =
      Localization.mk (degreeOne I b)
        (⟨degreeOne I a ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (degreeOne I a)) := rfl

/-- Multiplying the native ratio by its coefficient denominator recovers
its coefficient numerator, including when the original ideal has zero divisors. -/
theorem coefficient_mul_chartRatio (a b : I) :
    coefficientToChart I a a.val * chartRatio I a b = coefficientToChart I a b.val := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers (degreeOne I a))
  rw [HomogeneousLocalization.val_mul, val_coefficientToChart, val_chartRatio,
    val_coefficientToChart]
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, pow_one]
  apply Subtype.ext
  change Polynomial.C a.val * Polynomial.monomial 1 b.val =
    Polynomial.monomial 1 a.val * Polynomial.C b.val
  rw [mul_comm (Polynomial.monomial 1 a.val), Polynomial.C_mul_monomial,
    Polynomial.C_mul_monomial, mul_comm a.val b.val]

/-- The extended ideal on the actual chart is generated by its denominator. -/
theorem map_ideal_coefficientToChart (a : I) :
    I.map (coefficientToChart I a) = Ideal.span {coefficientToChart I a a.val} := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    apply Ideal.mem_span_singleton.mpr
    exact ⟨chartRatio I a ⟨b, hb⟩, (coefficient_mul_chartRatio I a ⟨b, hb⟩).symm⟩
  · apply Ideal.span_le.mpr
    intro b hb
    obtain rfl := Set.mem_singleton_iff.mp hb
    exact Ideal.mem_map_of_mem (coefficientToChart I a) a.property

end ReesAlgebra

end

noncomputable section

universe u

namespace ReesAlgebra

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The actual homogeneous fraction `b / a^n` for `b ∈ I^n`. -/
def chartFraction (a : I) (n : ℕ) (b : ↥(I ^ n)) : Chart I a :=
  HomogeneousLocalization.Away.mk (homogeneousPart I) (degreeOne_mem I a) n
    (monomial I n b) (by
      simpa only [smul_eq_mul, mul_one] using
        (show monomial I n b ∈ homogeneousPart I n from ⟨b, rfl⟩))

/-- The native homogeneous-localization presentation has numerator in an
actual ideal power. -/
theorem exists_chartFraction (a : I) (x : Chart I a) :
    ∃ (n : ℕ) (b : ↥(I ^ n)), chartFraction I a n b = x := by
  obtain ⟨n, q, hq, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (homogeneousPart I) (degreeOne_mem I a) x
  have hq' : q ∈ homogeneousPart I n := by
    simpa only [smul_eq_mul, mul_one] using hq
  obtain ⟨b, hb⟩ := hq'
  subst q
  exact ⟨n, b, rfl⟩

/-- Clearing the denominator recovers the actual coefficient numerator. -/
lemma val_chartFraction (a : I) (n : ℕ) (b : ↥(I ^ n)) :
    (chartFraction I a n b).val =
      Localization.mk (monomial I n b)
        (⟨degreeOne I a ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (degreeOne I a)) := rfl

/-- Clearing the denominator recovers the actual coefficient numerator. -/
theorem coefficient_pow_mul_chartFraction (a : I) (n : ℕ) (b : ↥(I ^ n)) :
    coefficientToChart I a a.val ^ n * chartFraction I a n b =
      coefficientToChart I a b.val := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers (degreeOne I a))
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
    val_coefficientToChart, val_chartFraction, val_coefficientToChart]
  rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [one_pow, OneMemClass.coe_one, one_mul]
  apply Subtype.ext
  change Polynomial.C a.val ^ n * Polynomial.monomial n b.val =
    Polynomial.monomial 1 a.val ^ n * Polynomial.C b.val
  rw [← Polynomial.C_pow, Polynomial.monomial_pow, one_mul,
    Polynomial.C_mul_monomial, Polynomial.monomial_mul_C, mul_comm (a.val ^ n)]

end ReesAlgebra

end

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The canonical open immersion from the homogeneous chart at `aT`. -/
def affineBlowupChartι (a : I) : Spec (.of (ReesAlgebra.Chart I a)) ⟶ affineBlowup I :=
  Proj.awayι (ReesAlgebra.homogeneousPart I) (ReesAlgebra.degreeOne I a)
    (ReesAlgebra.degreeOne_mem I a) Nat.zero_lt_one

instance (a : I) : IsOpenImmersion (affineBlowupChartι I a) :=
  inferInstanceAs (IsOpenImmersion
    (Proj.awayι (ReesAlgebra.homogeneousPart I) (ReesAlgebra.degreeOne I a)
      (ReesAlgebra.degreeOne_mem I a) Nat.zero_lt_one))

/-- The coefficient maps are literally the restrictions of the blowup map. -/
theorem affineBlowupChartι_map (a : I) :
    affineBlowupChartι I a ≫ affineBlowupMap I =
      Spec.map (CommRingCat.ofHom (ReesAlgebra.coefficientToChart I a)) := by
  change Proj.awayι (ReesAlgebra.homogeneousPart I) (ReesAlgebra.degreeOne I a)
      (ReesAlgebra.degreeOne_mem I a) Nat.zero_lt_one ≫
      (Proj.toSpecZero (ReesAlgebra.homogeneousPart I) ≫
        Spec.map (RingEquiv.toCommRingCatIso (R := R)
          (S := ↥(ReesAlgebra.homogeneousPart I 0))
          (ReesAlgebra.degreeZeroEquiv I)).hom) = _
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

/-- The degree-one charts cover the actual affine blowup. -/
theorem affineBlowup_iSup_basicOpen :
    (⨆ a : I, Proj.basicOpen (ReesAlgebra.homogeneousPart I) (ReesAlgebra.degreeOne I a)) =
      ⊤ :=
  Proj.iSup_basicOpen_eq_top' (ReesAlgebra.homogeneousPart I) (ReesAlgebra.degreeOne I)
    (fun a => ⟨1, ReesAlgebra.degreeOne_mem I a⟩)
    (ReesAlgebra.adjoin_degreeOne_degreeZero I)

/-- The native affine open cover indexed by elements of the original ideal. -/
def affineBlowupAffineCover : (affineBlowup I).AffineOpenCover where
  I₀ := I
  X a := .of (ReesAlgebra.Chart I a)
  f a := affineBlowupChartι I a
  idx x := (Opens.mem_iSup.mp ((affineBlowup_iSup_basicOpen I).ge (Set.mem_univ x))).choose
  covers x := by
    change x ∈ (affineBlowupChartι I _).opensRange
    change x ∈ (Proj.awayι (ReesAlgebra.homogeneousPart I) _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (Opens.mem_iSup.mp
      ((affineBlowup_iSup_basicOpen I).ge (Set.mem_univ x))).choose_spec

end AlgebraicGeometry

end

section Modification
open CategoryTheory AlgebraicGeometry

namespace Resolution

universe u

variable {R : Type u} [CommRing R] (I : Ideal R)

open ReesAlgebra

/-- Inverting the chart denominator identifies the chart with the same principal
open in the base. This includes rings with zero divisors. -/
theorem chartAway_bijective (a : I) :
    Function.Bijective (Localization.awayMap (coefficientToChart I a) a.val) := by
  constructor
  · apply Localization.awayMap_injective_iff.mpr
    intro b hb
    have hz := congrArg HomogeneousLocalization.val hb
    rw [val_coefficientToChart, HomogeneousLocalization.val_zero] at hz
    change algebraMap (reesAlgebra I) (Localization.Away (degreeOne I a))
      (algebraMap R (reesAlgebra I) b) = 0 at hz
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
      (M := Submonoid.powers (degreeOne I a)) _ _).mp hz
    use n
    have h := congrArg (fun p : reesAlgebra I => p.val.coeff n) hn
    change ((Polynomial.monomial 1 a.val) ^ n * Polynomial.C b).coeff n = 0 at h
    simpa [Polynomial.monomial_pow, Polynomial.monomial_mul_C] using h
  · apply Localization.awayMap_surjective_iff.mpr
    intro x
    obtain ⟨n, b, rfl⟩ := exists_chartFraction I a x
    exact ⟨b.val, n, (coefficient_pow_mul_chartFraction I a n b).symm⟩

/-- The projective spectrum of a graded domain is integral as soon as the
irrelevant ideal is nonzero. Its generic point is the homogeneous zero ideal. -/
theorem integralProj {A σ : Type u} [CommRing A] [IsDomain A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (h : HomogeneousIdeal.irrelevant 𝒜 ≠ ⊥) : IsIntegral (Proj 𝒜) := by
  let η : ProjectiveSpectrum 𝒜 := ⟨⊥, Ideal.isPrime_bot, fun le => h (le_bot_iff.mp le)⟩
  have hc : closure ({η} : Set (ProjectiveSpectrum 𝒜)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact (ProjectiveSpectrum.le_iff_mem_closure 𝒜 η y).mp
      (show η.asHomogeneousIdeal ≤ y.asHomogeneousIdeal from bot_le)
  have hirr : IrreducibleSpace (ProjectiveSpectrum 𝒜) :=
    (irreducibleSpace_def _).mpr (by
      change IsIrreducible (Set.univ : Set (ProjectiveSpectrum 𝒜))
      rw [← hc]
      exact isIrreducible_singleton.closure)
  have : IrreducibleSpace (Proj 𝒜) := hirr
  have : IsReduced (Proj 𝒜) := by
    apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro x
    let P := x.asHomogeneousIdeal.toIdeal
    have : P.IsPrime := x.isPrime
    let e := (Proj.stalkIso 𝒜 x).commRingCatIsoToRingEquiv
    let f := algebraMap (HomogeneousLocalization.AtPrime 𝒜 P) (Localization.AtPrime P)
    exact isReduced_of_injective (f.comp e.toRingHom)
      ((HomogeneousLocalization.val_injective P.primeCompl).comp e.injective)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem affineBlowup_integral [IsDomain R] (a : I) (ha : a.val ≠ 0) :
    IsIntegral (affineBlowup I) := by
  apply integralProj
  intro h
  have hm := HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousPart I)
    Nat.zero_lt_one (degreeOne_mem I a)
  rw [h] at hm
  have hz : degreeOne I a = 0 := hm
  apply ha
  have e := congrArg (fun p : reesAlgebra I => p.val.coeff 1) hz
  simpa [degreeOne, monomial] using e

/-- The nonzero chart denominator exhibits a common dense open in the blow-up
and the base. The two inclusions agree over the base scheme. -/
theorem affineBlowup_birational [IsDomain R] (a : I) (ha : a.val ≠ 0) :
    Scheme.BirationalOver (affineBlowupMap I) (𝟙 (Spec (.of R))) := by
  let c := coefficientToChart I a
  let A := Localization.Away a.val
  let B := Localization.Away (c a.val)
  let e : A ≃+* B := RingEquiv.ofBijective (Localization.awayMap c a.val)
    (chartAway_bijective I a)
  let g : Spec (.of B) ⟶ Spec (.of A) := Spec.map e.toCommRingCatIso.hom
  let i : Spec (.of B) ⟶ Spec (.of (Chart I a)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Chart I a) B))
  let j : Spec (.of A) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let v := i ≫ affineBlowupChartι I a
  let w := g ≫ j
  have : IsIso g := inferInstanceAs (IsIso (Spec.map e.toCommRingCatIso.hom))
  have : IsOpenImmersion i := IsOpenImmersion.of_isLocalization (c a.val)
  have : IsOpenImmersion j := IsOpenImmersion.of_isLocalization a.val
  have : IsOpenImmersion v := inferInstanceAs (IsOpenImmersion (i ≫ affineBlowupChartι I a))
  have : IsOpenImmersion w := inferInstanceAs (IsOpenImmersion (g ≫ j))
  have : IsDomain A := Localization.Away.isDomain ha
  have : Nonempty (Spec (.of B)) := ⟨g.homeomorph.symm (Classical.arbitrary (Spec (.of A)))⟩
  have := affineBlowup_integral I a ha
  have : IsDominant v := ⟨v.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  have : IsDominant w := ⟨w.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  have comm : v ≫ affineBlowupMap I = w := by
    change (i ≫ affineBlowupChartι I a) ≫ affineBlowupMap I = g ≫ j
    rw [Category.assoc, affineBlowupChartι_map]
    dsimp only [i, g, j]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    simp [e, Localization.awayMap, IsLocalization.Away.map, c, B]
  exact (v.birationalOver _ w comm).symm.trans (w.birationalOver _ w (Category.comp_id _))

end Resolution
end Modification

section LipmanBlowupStalks
/- Every local ring mapping through an affine blowup principalizes its center. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
variable {A : Type u} [CommRing A]

theorem principal_at_local_point_of_blowup (J : Ideal A) {O : Type u} [CommRing O] [IsLocalRing O]
    (l : Spec (.of O) ⟶ affineBlowup J) : (J.map (Spec.preimage (l ≫ affineBlowupMap J)).hom).IsPrincipal := by
  let U := (affineBlowupAffineCover J).openCover
  let j : J := U.idx (l (closedPoint O))
  have cover : Set.range l ⊆ Set.range (U.f j) := by
    rintro _ ⟨x,rfl⟩
    exact ((specializes_closedPoint x).map l.continuous).mem_open (U.f j).opensRange.isOpen (U.covers _)
  let v := IsOpenImmersion.lift (U.f j) l cover
  let r := Spec.preimage v
  have H : (Spec.preimage (l ≫ affineBlowupMap J)) = (CommRingCat.ofHom (ReesAlgebra.coefficientToChart J j) ≫ r) := by
    apply Spec.map_injective
    erw [Spec.map_preimage,Spec.map_comp,Spec.map_preimage,← affineBlowupChartι_map]
    change (l ≫ _) = (v ≫ U.f j ≫ _)
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
  rw [H]
  change (J.map (r.hom.comp (ReesAlgebra.coefficientToChart J j))).IsPrincipal
  erw [← Ideal.map_map,ReesAlgebra.map_ideal_coefficientToChart]
  exact Submodule.IsPrincipal.map_ringHom r.hom (inferInstance : (Ideal.span {ReesAlgebra.coefficientToChart J j j.val}).IsPrincipal)

theorem principal_at_stalk_of_blowup (J : Ideal A) {X : Scheme.{u}} (p : X ⟶ affineBlowup J) (x : X) :
    (J.map (Spec.preimage (X.fromSpecStalk x ≫ p ≫ affineBlowupMap J)).hom).IsPrincipal := by
  rw [← Category.assoc]
  exact principal_at_local_point_of_blowup (O := X.presheaf.stalk x) J _

end Resolution.Lipman
end
end LipmanBlowupStalks

section LipmanBlowupExtension
/- A single actual blowup controls all extensions of a field-valued point
of a proper scheme to normal integral schemes over the blowup. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable {A L : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field L] [Algebra A L] [Algebra.IsAlgebraic A L] {Y : Scheme.{u}}

theorem exists_blowup_dominating_proper_model (inj : Function.Injective (algebraMap A L))
    (q : Y ⟶ Spec (.of A)) [IsProper q] (g : Spec (.of L) ⟶ Y)
    (w : (g ≫ q) = Spec.map (CommRingCat.ofHom (algebraMap A L))) :
    ∃ J : Ideal A, J ≠ 0 ∧ J.FG ∧ IsIntegral (affineBlowup J) ∧ IsProper (affineBlowupMap J) ∧
      Scheme.BirationalOver (affineBlowupMap J) (𝟙 _) ∧ ∀ {X : Scheme.{u}} [IsIntegral X]
      (p : X ⟶ affineBlowup J) [IsProper p] (v : X.functionField ≃+* L),
      (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ X.fromSpecStalk (genericPoint X) ≫ p ≫ affineBlowupMap J) =
        Spec.map (CommRingCat.ofHom (algebraMap A L)) →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∃ r : X ⟶ Y, IsProper r ∧
        (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ X.fromSpecStalk (genericPoint X) ≫ r) = g ∧
        (r ≫ q) = (p ≫ affineBlowupMap J) := by
  obtain ⟨J,ne,fg,H⟩ := exists_ideal_dominating_proper_model inj q g w
  obtain ⟨a,ha,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have proper := affineBlowupMap_isProper J fg
  refine ⟨J,ne,fg,Resolution.affineBlowup_integral J ⟨a,ha⟩ an,proper,
    Resolution.affineBlowup_birational J ⟨a,ha⟩ an,fun {X} _ p _ v comm normal => ?_⟩
  obtain ⟨r,er,eq⟩ := H (p ≫ affineBlowupMap J) v comm normal (principal_at_stalk_of_blowup J p)
  have : IsProper (r ≫ q) := eq ▸ inferInstanceAs (IsProper (p ≫ affineBlowupMap J))
  exact ⟨r,IsProper.of_comp r q,er,eq⟩

end Resolution.Lipman
end
end LipmanBlowupExtension
