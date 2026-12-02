import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.RelativeGluing
import Mathlib.GroupTheory.MonoidLocalization.Away
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.RingTheory.ReesAlgebra

/-! Blowups of ideal sheaves. Source modules from resolutionorg/hironaka
at 29f3df958d023a944de44adcca91a18e5dabec88 (Apache-2.0), grouped for the pinned checker. -/

section HironakaSchemeBlowUpReesDefs

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
/-
# The graded Rees algebra

Mathlib's `reesAlgebra I` is the subalgebra `R[It] ⊆ R[t]` of the polynomials whose `i`-th
coefficient lies in `I ^ i`; it carries no grading there. The grading of [Hau14, Definition 4.6]
gives the variable `t` degree `1`, so that the `i`-th piece `reesAlgebra.grading I i` is `Iⁱ tⁱ`:
the polynomials all of whose coefficients of index `j ≠ i` vanish. Mathlib's polynomial variable
`X` plays the role of Hauser's `t`. The pieces are independent and span, since a polynomial is the
sum of its monomials and is determined by its coefficients (the degree-`n` component of `p` is
`(coeff n p) tⁿ`, `reesAlgebra.component`), and degrees add under products; so the Rees algebra is
a graded `R`-algebra, `reesAlgebra.gradedAlgebra`, by Mathlib's constructor
`DirectSum.IsInternal.gradedAlgebra`.

The degree-zero piece is `R` itself, embedded by `g ↦ g · t⁰` (`reesAlgebra.gradingZeroEquiv`).
A ring map `φ : R → S` with `φ(I) ⊆ J` sends `Rees(I)` into `Rees(J)` degreewise, by applying `φ`
to the coefficients (`reesAlgebra.mapOfLe`); these are the transition maps of the relative `Proj`
of the Rees algebra of an ideal sheaf [Sta, Tags 01OF and 0804].

`R` is any commutative ring and `I` any ideal: finiteness of `I` belongs to the properness of the
blow-up, not to the construction. For `I = 0` the Rees algebra is `R` in degree `0` and `0` in
positive degrees; for `I = R` it is `R[t]` with the degree grading; for the zero ring everything is
`0` [Hau14, Definition 4.6].
-/

open Polynomial
open scoped DirectSum

universe u

section Grading

variable {R : Type u} [CommRing R]

section Pieces

variable (I : Ideal R)

/-- **The graded pieces of the Rees algebra** [Hau14, Definition 4.6]: the variable `t` has
degree `1`, so that the elements of `Iⁱ · tⁱ` have degree `i`.  The `i`-th piece is the
`R`-submodule of `reesAlgebra I` of the polynomials all of whose coefficients of index `j ≠ i`
vanish, that is, of the monomials `c tⁱ` with `c ∈ I ^ i`
(`reesAlgebra.eq_monomial_of_mem_grading`). -/
def reesAlgebra.grading (i : ℕ) : Submodule R (reesAlgebra I) where
  carrier := {p | ∀ j, j ≠ i → (p : R[X]).coeff j = 0}
  add_mem' := fun {p q} hp hq j hj => by
    rw [Subalgebra.coe_add, coeff_add, hp j hj, hq j hj, add_zero]
  zero_mem' := fun j _ => by rw [Subalgebra.coe_zero, coeff_zero]
  smul_mem' := fun r {p} hp j hj => by simp [hp j hj]

variable {I}

/-- Membership: `p` has degree `n` iff its coefficients of index `≠ n` vanish. -/
theorem reesAlgebra.mem_grading_iff {n : ℕ} {p : reesAlgebra I} :
    p ∈ reesAlgebra.grading I n ↔ ∀ j ≠ n, (p : R[X]).coeff j = 0 :=
  Iff.rfl

theorem reesAlgebra.coeff_eq_zero_of_mem_grading {n : ℕ} {p : reesAlgebra I}
    (hp : p ∈ reesAlgebra.grading I n) {j : ℕ} (hj : j ≠ n) : (p : R[X]).coeff j = 0 :=
  reesAlgebra.mem_grading_iff.mp hp j hj

/-- The `n`-th coefficient of an element of the Rees algebra lies in `I ^ n`
(`mem_reesAlgebra_iff`, read on the subtype). -/
theorem reesAlgebra.coeff_mem_pow (p : reesAlgebra I) (n : ℕ) : (p : R[X]).coeff n ∈ I ^ n :=
  (mem_reesAlgebra_iff I p).mp p.2 n

/-- The normal form: an element of degree `n` is the monomial `c tⁿ` of its `n`-th coefficient
`c`, and `c ∈ I ^ n`. -/
theorem reesAlgebra.eq_monomial_of_mem_grading {n : ℕ} {p : reesAlgebra I}
    (hp : p ∈ reesAlgebra.grading I n) :
    (p : R[X]) = monomial n ((p : R[X]).coeff n) ∧ (p : R[X]).coeff n ∈ I ^ n := by
  refine ⟨Polynomial.ext fun j => ?_, reesAlgebra.coeff_mem_pow p n⟩
  rw [coeff_monomial]
  split_ifs with h
  · rw [h]
  · exact reesAlgebra.coeff_eq_zero_of_mem_grading hp (Ne.symm h)

/-- An element of the Rees algebra that is a monomial of degree `i` lies in the `i`-th piece. -/
theorem reesAlgebra.mem_grading_of_coe_eq_monomial {i : ℕ} {p : reesAlgebra I} {c : R}
    (hp : (p : R[X]) = monomial i c) : p ∈ reesAlgebra.grading I i :=
  fun j hj => by rw [hp, coeff_monomial, if_neg (Ne.symm hj)]

/-- The `n`-th piece consists of the monomials `c tⁿ`, `c ∈ I ^ n`. -/
theorem reesAlgebra.mem_grading_iff_exists {n : ℕ} {p : reesAlgebra I} :
    p ∈ reesAlgebra.grading I n ↔ ∃ c ∈ I ^ n, (p : R[X]) = monomial n c :=
  ⟨fun hp => ⟨_, (reesAlgebra.eq_monomial_of_mem_grading hp).2,
      (reesAlgebra.eq_monomial_of_mem_grading hp).1⟩,
    fun ⟨_, _, hp⟩ => reesAlgebra.mem_grading_of_coe_eq_monomial hp⟩

end Pieces

section Components

variable (I : Ideal R)

/-- The degree-`n` component `(coeff n p) tⁿ` of an element `p` of the Rees algebra, as an element
of the `n`-th piece; `R`-linear in `p`.  It recovers a homogeneous element of degree `n`
(`reesAlgebra.component_of_mem`) and kills one of any other degree
(`reesAlgebra.component_of_mem_of_ne`). -/
noncomputable def reesAlgebra.component (n : ℕ) : reesAlgebra I →ₗ[R] reesAlgebra.grading I n where
  toFun p := ⟨⟨monomial n ((p : R[X]).coeff n),
      reesAlgebra.monomial_mem.mpr (reesAlgebra.coeff_mem_pow p n)⟩,
    reesAlgebra.mem_grading_of_coe_eq_monomial rfl⟩
  map_add' p q := Subtype.ext <| Subtype.ext <| by simp
  map_smul' r p := Subtype.ext <| Subtype.ext <| by simp [smul_monomial]

variable {I}


theorem reesAlgebra.component_of_mem {n : ℕ} {p : reesAlgebra I}
    (hp : p ∈ reesAlgebra.grading I n) : reesAlgebra.component I n p = ⟨p, hp⟩ :=
  Subtype.ext <| Subtype.ext (reesAlgebra.eq_monomial_of_mem_grading hp).1.symm

theorem reesAlgebra.component_of_mem_of_ne {m n : ℕ} {p : reesAlgebra I}
    (hp : p ∈ reesAlgebra.grading I m) (h : m ≠ n) : reesAlgebra.component I n p = 0 :=
  Subtype.ext <| Subtype.ext <| by
    change monomial n ((p : R[X]).coeff n) = 0
    simp [reesAlgebra.coeff_eq_zero_of_mem_grading hp (Ne.symm h)]

/-- Independence: the `n`-th component of a finite sum of homogeneous elements is its degree-`n`
summand — a polynomial is determined by its coefficients, and the `n`-th coefficient of the sum
is the `n`-th coefficient of the degree-`n` summand. -/
theorem reesAlgebra.component_coeAddMonoidHom (x : ⨁ i, reesAlgebra.grading I i) (n : ℕ) :
    reesAlgebra.component I n (DirectSum.coeAddMonoidHom (reesAlgebra.grading I) x) = x n := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_of x, map_sum, map_sum]
  simp_rw [DirectSum.coeAddMonoidHom_of]
  rw [Finset.sum_eq_single n (fun i _ hi => reesAlgebra.component_of_mem_of_ne (x i).2 hi)
    fun hn => by rw [DFinsupp.notMem_support_iff.mp hn, ZeroMemClass.coe_zero, map_zero]]
  exact reesAlgebra.component_of_mem (x n).2

end Components

section Instances

variable (I : Ideal R)

/-- `1 = 1 · t⁰` has degree `0`, and the product `c tⁱ · d tʲ = cd tⁱ⁺ʲ` of elements of degrees
`i` and `j` has degree `i + j` (`Polynomial.monomial_mul_monomial`). -/
instance reesAlgebra.gradedMonoid : SetLike.GradedMonoid (reesAlgebra.grading I) where
  one_mem := reesAlgebra.mem_grading_of_coe_eq_monomial (c := (1 : R)) (by simp)
  mul_mem := fun {i j p q} hp hq => by
    obtain ⟨c, -, hc⟩ := reesAlgebra.mem_grading_iff_exists.mp hp
    obtain ⟨d, -, hd⟩ := reesAlgebra.mem_grading_iff_exists.mp hq
    exact reesAlgebra.mem_grading_of_coe_eq_monomial (c := c * d)
      (by rw [Subalgebra.coe_mul, hc, hd, monomial_mul_monomial])

/-- `reesAlgebra I` is the internal direct sum of its pieces [Hau14, Definition 4.6].
Independence is `reesAlgebra.component_coeAddMonoidHom` (compare coefficients); spanning is
`Polynomial.as_sum_support`, each monomial `monomial i (coeff i p)` lying in the `i`-th piece by
`reesAlgebra.monomial_mem`. -/
theorem reesAlgebra.isInternal_grading : DirectSum.IsInternal (reesAlgebra.grading I) := by
  classical
  refine ⟨fun x y hxy => DirectSum.ext fun n => ?_, fun p => ?_⟩
  · rw [← reesAlgebra.component_coeAddMonoidHom x n,
      ← reesAlgebra.component_coeAddMonoidHom y n, hxy]
  · refine ⟨∑ n ∈ (p : R[X]).support, DirectSum.of (fun i => reesAlgebra.grading I i) n
      (reesAlgebra.component I n p), ?_⟩
    rw [map_sum]
    simp_rw [DirectSum.coeAddMonoidHom_of]
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (as_sum_support (p : R[X])).symm

/-- **The grading on the Rees algebra**, `reesAlgebra I = ⨁ᵢ Iⁱ tⁱ` as a graded `R`-algebra
[Hau14, Definition 4.6], from Mathlib's constructor `DirectSum.IsInternal.gradedAlgebra` applied
to `reesAlgebra.isInternal_grading`. -/
noncomputable instance reesAlgebra.gradedAlgebra : GradedAlgebra (reesAlgebra.grading I) :=
  (reesAlgebra.isInternal_grading I).gradedAlgebra

end Instances

end Grading

section DegreeZero

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- Degree zero consists of the constant polynomials [Hau14, Definition 4.6]. -/
theorem reesAlgebra.mem_grading_zero_iff {p : reesAlgebra I} :
    p ∈ reesAlgebra.grading I 0 ↔ ∃ r : R, (p : R[X]) = C r := by
  constructor
  · intro hp
    exact ⟨_, (reesAlgebra.eq_monomial_of_mem_grading hp).1.trans (monomial_zero_left (a := _))⟩
  · rintro ⟨r, hr⟩
    exact reesAlgebra.mem_grading_of_coe_eq_monomial (hr.trans (monomial_zero_left (a := r)).symm)

/-- The constant `r · t⁰` has degree zero. -/
theorem reesAlgebra.algebraMap_mem_grading_zero (r : R) :
    algebraMap R (reesAlgebra I) r ∈ reesAlgebra.grading I 0 :=
  reesAlgebra.mem_grading_zero_iff.mpr ⟨r, by rw [Subalgebra.coe_algebraMap, algebraMap_eq]⟩

variable (I)

/-- **Degree zero is `R`** [Hau14, Definition 4.6]: `R` embeds into the Rees algebra by sending
`g` to the degree-zero element `g · t⁰`.  An element of degree zero is the constant polynomial of
its constant coefficient, and `r ∈ R` goes to the constant `algebraMap R (reesAlgebra I) r`.  The
compatibility with the grading-induced algebra structure is
`reesAlgebra.algebraMap_gradingZeroEquiv_symm`. -/
noncomputable def reesAlgebra.gradingZeroEquiv : reesAlgebra.grading I 0 ≃+* R where
  toFun p := ((p : reesAlgebra I) : R[X]).coeff 0
  invFun r := ⟨algebraMap R (reesAlgebra I) r, reesAlgebra.algebraMap_mem_grading_zero r⟩
  left_inv p := Subtype.ext <| Subtype.ext <| by
    obtain ⟨r, hr⟩ := reesAlgebra.mem_grading_zero_iff.mp p.2
    change ((algebraMap R (reesAlgebra I) (((p : reesAlgebra I) : R[X]).coeff 0) :
      reesAlgebra I) : R[X]) = ((p : reesAlgebra I) : R[X])
    rw [Subalgebra.coe_algebraMap, algebraMap_eq, hr, coeff_C_zero]
  right_inv r := by
    change ((algebraMap R (reesAlgebra I) r : reesAlgebra I) : R[X]).coeff 0 = r
    rw [Subalgebra.coe_algebraMap, algebraMap_eq, coeff_C_zero]
  map_mul' p q := by
    change (((p : reesAlgebra I) * q : reesAlgebra I) : R[X]).coeff 0 = _
    rw [Subalgebra.coe_mul, mul_coeff_zero]
  map_add' p q := by
    change (((p : reesAlgebra I) + q : reesAlgebra I) : R[X]).coeff 0 = _
    rw [Subalgebra.coe_add, coeff_add]

end DegreeZero

section GradedMap

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- The graded ring map `Rees(I) → Rees(J)` induced by `φ : R →+* S` when `φ(I) ⊆ J`:
`∑ pₙ tⁿ ↦ ∑ φ(pₙ) tⁿ` [Sta, Tag 01OF]. -/
noncomputable def reesAlgebra.mapOfLe (φ : R →+* S) {I : Ideal R} {J : Ideal S}
    (hIJ : I.map φ ≤ J) : reesAlgebra.grading I →+*ᵍ reesAlgebra.grading J where
  toRingHom := (Polynomial.mapRingHom φ).restrict (reesAlgebra I) (reesAlgebra J) fun p hp n => by
    rw [coe_mapRingHom, coeff_map]
    have := Ideal.mem_map_of_mem φ (hp n)
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hIJ n this
  map_mem := fun {i p} hp j hj => by
    change ((p : R[X]).map φ).coeff j = 0
    rw [coeff_map, reesAlgebra.coeff_eq_zero_of_mem_grading hp hj, map_zero]

end GradedMap

end HironakaSchemeBlowUpReesDefs

section HironakaSchemeBlowUpReesBasic

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
/-
# The graded Rees algebra: components and degree one

Basic facts about the grading `reesAlgebra.grading I` of the Rees algebra `⨁ᵢ Iⁱ tⁱ`
[Hau14, Definition 4.6], in which Mathlib's polynomial variable `X` plays the role of Hauser's `t`.

* `reesAlgebra.coe_component`: the degree-`n` component of `p` is the monomial `(coeff n p) tⁿ`.
* `reesAlgebra.degreeOne I : I →ₗ[R] reesAlgebra I`: the degree-one element `a t` of `a ∈ I`
  [Hau14, Definition 4.16], whose range is the degree-one piece
  (`reesAlgebra.grading_one_eq_range`) and whose values generate the irrelevant ideal
  (`Hironaka.Scheme.BlowUp.Rees.Irrelevant`).
-/

open Polynomial

universe u

variable {R : Type u} [CommRing R]

section Components

variable {I : Ideal R}

@[simp]
theorem reesAlgebra.coe_component (n : ℕ) (p : reesAlgebra I) :
    ((reesAlgebra.component I n p : reesAlgebra I) : R[X]) = monomial n ((p : R[X]).coeff n) :=
  rfl

end Components

section DegreeOne

variable (I : Ideal R)

/-- The degree-one element `a t` of the Rees algebra, for `a ∈ I` — an element of `I` defines a
homogeneous element of degree `1` of the Rees algebra [Hau14, Definition 4.16] — as an `R`-linear
map `I → reesAlgebra I`.  Its range is the degree-one piece (`reesAlgebra.grading_one_eq_range`),
its values generate the irrelevant ideal (`reesAlgebra.irrelevant_le_span_degreeOne`), and the
chart cover of the affine blow-up is indexed by it (`affineBlowUp.affineOpenCover`). -/
noncomputable def reesAlgebra.degreeOne : I →ₗ[R] reesAlgebra I where
  toFun a := ⟨monomial 1 (a : R), reesAlgebra.monomial_mem.mpr (by simp)⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' r a := Subtype.ext (by simp [smul_monomial])

variable {I}

@[simp]
theorem reesAlgebra.coe_degreeOne (a : I) :
    (reesAlgebra.degreeOne I a : R[X]) = monomial 1 (a : R) :=
  rfl

theorem reesAlgebra.degreeOne_mem (a : I) :
    reesAlgebra.degreeOne I a ∈ reesAlgebra.grading I 1 :=
  reesAlgebra.mem_grading_of_coe_eq_monomial rfl

/-- The degree-one piece is `I t`: its elements are exactly the `a t`, `a ∈ I`. -/
theorem reesAlgebra.mem_grading_one_iff {p : reesAlgebra I} :
    p ∈ reesAlgebra.grading I 1 ↔ ∃ a : I, reesAlgebra.degreeOne I a = p := by
  refine ⟨fun hp => ?_, fun ⟨a, ha⟩ => ha ▸ reesAlgebra.degreeOne_mem a⟩
  obtain ⟨c, hc, hpc⟩ := reesAlgebra.mem_grading_iff_exists.mp hp
  exact ⟨⟨c, by simpa using hc⟩, Subtype.ext hpc.symm⟩

variable (I) in
/-- The degree-one piece is the range of `a ↦ a t`. -/
theorem reesAlgebra.grading_one_eq_range :
    reesAlgebra.grading I 1 = LinearMap.range (reesAlgebra.degreeOne I) :=
  Submodule.ext fun _ => reesAlgebra.mem_grading_one_iff.trans LinearMap.mem_range.symm

end DegreeOne

end HironakaSchemeBlowUpReesBasic

section HironakaSchemeBlowUpReesDegreeZero

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
/-
# Degree zero of the graded Rees algebra, and finite type

The degree-zero piece of `reesAlgebra I = ⨁ₙ Iⁿ tⁿ` is `R` itself: `R` embeds into the Rees
algebra by sending `g` to the degree-zero element `g · t⁰` [Hau14, Definition 4.6], and the ring
isomorphism `reesAlgebra.gradingZeroEquiv I : grading I 0 ≃+* R` records that identification.
This file proves the *constant-map triangle*: composing its inverse with the grading-induced
structure map `algebraMap (grading I 0) (reesAlgebra I)` — the map Mathlib's `Proj.toSpecZero`
and `HomogeneousLocalization.fromZeroRingHom` use — gives `algebraMap R (reesAlgebra I)`.

The triangle is what transports finite type: if `I` is finitely generated by `g₁, …, gₖ` then
the Rees algebra is `R[g₁t, …, gₖt]` [Hau14, Definition 4.6] (Mathlib's `reesAlgebra.fg`), and
the same finitely many degree-one generators generate over `grading I 0`, because the constants
`R → reesAlgebra I` factor through `grading I 0` — in Lean, the scalar tower
`IsScalarTower R (grading I 0) (reesAlgebra I)`, from which
`Algebra.FiniteType.of_restrictScalars_finiteType` restricts the base.  The finite-type
statement is for the grading-induced algebra structure on `reesAlgebra I` over `grading I 0`,
since that is the hypothesis of Mathlib's `IsProper (Proj.toSpecZero 𝒜)`; no unrelated algebra
structure is introduced.

## Main declarations

* `reesAlgebra.gradingZeroEquiv_apply`, `reesAlgebra.coe_gradingZeroEquiv_symm`: the
  equivalence is `p ↦ coeff 0 p`, with inverse `r ↦ algebraMap R (reesAlgebra I) r`.
* `reesAlgebra.algebraMap_gradingZeroEquiv_symm`: the constant-map triangle.
* `reesAlgebra.finiteType_of_fg`: `I.FG → Algebra.FiniteType (grading I 0) (reesAlgebra I)`.

## Boundary cases

For `I = 0` the Rees algebra is its own degree-zero piece and the equivalence is
`reesAlgebra 0 ≃ R`; for the zero ring both sides are singletons.  `I.FG` is used only in
`finiteType_of_fg`.
-/

open Polynomial

universe u

variable {R : Type u} [CommRing R] (I : Ideal R)

@[simp]
theorem reesAlgebra.gradingZeroEquiv_apply (p : reesAlgebra.grading I 0) :
    reesAlgebra.gradingZeroEquiv I p = ((p : reesAlgebra I) : R[X]).coeff 0 :=
  rfl

@[simp]
theorem reesAlgebra.coe_gradingZeroEquiv_symm (r : R) :
    (((reesAlgebra.gradingZeroEquiv I).symm r : reesAlgebra I) : R[X]) = C r := by
  change ((algebraMap R (reesAlgebra I) r : reesAlgebra I) : R[X]) = C r
  rw [Subalgebra.coe_algebraMap, algebraMap_eq]

/-- The **constant-map triangle**: `R → grading I 0 → reesAlgebra I` is
`algebraMap R (reesAlgebra I)`, where the second map is the grading-induced
`algebraMap (𝒜 0) A` of Mathlib's `SetLike.GradeZero` instance (the one `Proj.toSpecZero` and
`fromZeroRingHom` use). -/
@[simp]
theorem reesAlgebra.algebraMap_gradingZeroEquiv_symm (r : R) :
    algebraMap (reesAlgebra.grading I 0) (reesAlgebra I) ((reesAlgebra.gradingZeroEquiv I).symm r) =
      algebraMap R (reesAlgebra I) r :=
  rfl

/-- The constant-map triangle as a scalar tower: the `R`-algebra structure of `reesAlgebra I`
factors through its degree-zero piece. -/
instance reesAlgebra.isScalarTower_gradingZero :
    IsScalarTower R (reesAlgebra.grading I 0) (reesAlgebra I) :=
  by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    rfl

/-- For `I` finitely generated by `g₁, …, gₖ`, the Rees algebra is `R[g₁t, …, gₖt]`
[Hau14, Definition 4.6], hence of finite type over its degree-zero piece for the grading-induced
algebra structure — the hypothesis of Mathlib's `IsProper (Proj.toSpecZero 𝒜)`.  The finitely
many degree-one generators of `reesAlgebra.fg` generate over `grading I 0` because the two
constant maps agree (`reesAlgebra.algebraMap_gradingZeroEquiv_symm`, the scalar tower). -/
theorem reesAlgebra.finiteType_of_fg (hI : I.FG) :
    Algebra.FiniteType (reesAlgebra.grading I 0) (reesAlgebra I) :=
  haveI : Algebra.FiniteType R (reesAlgebra I) :=
    ⟨(reesAlgebra I).fg_top.mpr (reesAlgebra.fg hI)⟩
  Algebra.FiniteType.of_restrictScalars_finiteType R (reesAlgebra.grading I 0) (reesAlgebra I)

end HironakaSchemeBlowUpReesDegreeZero

section HironakaSchemeBlowUpReesIrrelevant

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
/-
# The graded Rees algebra is generated in degree one

The Rees algebra of `I` is generated by its elements of degree one [Hau14, Definition 4.6], and
`Proj` of the Rees algebra is covered by the `D₊(a t)`, `a ∈ I`, because these elements generate
the irrelevant ideal [Sta, Tag 0804].  Mathlib has the subalgebra statement
`adjoin_monomial_eq_reesAlgebra`; what `Proj.affineOpenCoverOfIrrelevantLESpan` needs is the
*ideal* statement proved here: the irrelevant ideal `HomogeneousIdeal.irrelevant (grading I)`
(the elements with vanishing degree-zero component) lies in
`Ideal.span (Set.range (reesAlgebra.degreeOne I))`.

## The argument

An element `x` of the Rees algebra is the sum of its homogeneous components
(`DirectSum.sum_support_decompose`); if `x` is in the irrelevant ideal the degree-zero component
is `0`, so it suffices to place every homogeneous element of positive degree in the ideal
generated by degree one.  Such an element is `c tⁿ` with `c ∈ I ^ n` and `n = m + 1`
(`reesAlgebra.eq_monomial_of_mem_grading`); writing `c` as a sum of products `d · a` with
`d ∈ I ^ m`, `a ∈ I` (`Submodule.mul_induction_on'` on `I ^ (m + 1) = I ^ m * I`) gives
`c t^(m+1) = ∑ (d tᵐ) · (a t)`, a combination of the generators `a t` with coefficients in the
Rees algebra (`reesAlgebra.mem_span_degreeOne_of_coe_eq_monomial`).  This is the induction of
Mathlib's `monomial_mem_adjoin_monomial`, run one step.

## Boundary cases

For `I = 0` the irrelevant ideal is `0` and the statement is trivial; for `I = R` the degree-one
elements are the `r t`, and the irrelevant ideal is `(t)`.
-/

open Polynomial

universe u

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- A monomial `c tⁿ` of positive degree `n` with `c ∈ I ^ n` lies in the ideal of the Rees algebra
generated by the degree-one elements `a t`, `a ∈ I` [Hau14, Definition 4.6]. -/
theorem reesAlgebra.mem_span_degreeOne_of_coe_eq_monomial {n : ℕ} (hn : 0 < n) {c : R}
    (hc : c ∈ I ^ n) {p : reesAlgebra I} (hp : (p : R[X]) = monomial n c) :
    p ∈ Ideal.span (Set.range (reesAlgebra.degreeOne I)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ] at hc
  refine Submodule.mul_induction_on' (C := fun c _ => ∀ q : reesAlgebra I,
    (q : R[X]) = monomial (m + 1) c → q ∈ Ideal.span (Set.range (reesAlgebra.degreeOne I)))
    ?_ ?_ hc p hp
  · intro d hd a ha q hq
    have : q = ⟨monomial m d, reesAlgebra.monomial_mem.mpr hd⟩ * reesAlgebra.degreeOne I ⟨a, ha⟩ :=
      Subtype.ext (by rw [hq, Subalgebra.coe_mul, reesAlgebra.coe_degreeOne, monomial_mul_monomial])
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  · intro x hx y hy ihx ihy q hq
    have hx' : monomial (m + 1) x ∈ reesAlgebra I :=
      reesAlgebra.monomial_mem.mpr (by rw [pow_succ]; exact hx)
    have hy' : monomial (m + 1) y ∈ reesAlgebra I :=
      reesAlgebra.monomial_mem.mpr (by rw [pow_succ]; exact hy)
    have : q = ⟨monomial (m + 1) x, hx'⟩ + ⟨monomial (m + 1) y, hy'⟩ :=
      Subtype.ext (by rw [hq, Subalgebra.coe_add, map_add])
    rw [this]
    exact Ideal.add_mem _ (ihx _ rfl) (ihy _ rfl)

/-- **Generated in degree one** [Hau14, Definition 4.6]; [Sta, Tag 0804]: the irrelevant ideal of
the graded Rees algebra lies in the ideal generated by the degree-one elements `a t`, `a ∈ I`.
This is the hypothesis of Mathlib's `Proj.affineOpenCoverOfIrrelevantLESpan`, which covers the
affine blow-up by the charts `D₊(a t)` (`affineBlowUp.affineOpenCover`). -/
theorem reesAlgebra.irrelevant_le_span_degreeOne :
    (HomogeneousIdeal.irrelevant (reesAlgebra.grading I)).toIdeal ≤
      Ideal.span (Set.range (reesAlgebra.degreeOne I)) := by
  classical
  intro x hx
  rw [HomogeneousIdeal.toIdeal_irrelevant, RingHom.mem_ker, GradedRing.projZeroRingHom_apply] at hx
  rw [← DirectSum.sum_support_decompose (reesAlgebra.grading I) x]
  refine Ideal.sum_mem _ fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hx]
    exact Ideal.zero_mem _
  · obtain ⟨heq, hmem⟩ :=
      reesAlgebra.eq_monomial_of_mem_grading (DirectSum.decompose (reesAlgebra.grading I) x i).2
    exact reesAlgebra.mem_span_degreeOne_of_coe_eq_monomial I hi hmem heq

/-- Generation in degree one from any generating set of `I` (for generators `g₁, …, g_k` of `I`
the blow-up is covered by the charts of the `gᵢ` [Hau14, Theorem 4.19]): the irrelevant ideal
lies in the ideal generated by the `x t`, `x ∈ s`, whenever `s` generates `I` — every `a t`,
`a ∈ I`, is an `R`-combination of them, since `a ↦ a t` is `R`-linear.  This covers the affine
blow-up by the charts of a generating set (`affineBlowUp.affineOpenCoverOfSpan`; the empty set
for `I = 0`). -/
theorem reesAlgebra.irrelevant_le_span_degreeOne_of_span_eq (s : Set R) (hs : Ideal.span s = I) :
    (HomogeneousIdeal.irrelevant (reesAlgebra.grading I)).toIdeal ≤
      Ideal.span (Set.range fun x : s =>
        reesAlgebra.degreeOne I ⟨x, hs ▸ Ideal.subset_span x.2⟩) := by
  refine (reesAlgebra.irrelevant_le_span_degreeOne I).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨a, rfl⟩
  set J := Ideal.span (Set.range fun x : s =>
    reesAlgebra.degreeOne I ⟨x, hs ▸ Ideal.subset_span x.2⟩) with hJ
  have key : ∀ x (hx : x ∈ Ideal.span s), ∀ hx' : x ∈ I,
      reesAlgebra.degreeOne I ⟨x, hx'⟩ ∈ J := by
    intro x hx
    refine Submodule.span_induction
      (p := fun x _ => ∀ hx' : x ∈ I, reesAlgebra.degreeOne I ⟨x, hx'⟩ ∈ J) ?_ ?_ ?_ ?_ hx
    · intro x hxs _
      exact Ideal.subset_span ⟨⟨x, hxs⟩, rfl⟩
    · intro _
      exact (map_zero (reesAlgebra.degreeOne I)).symm ▸ Ideal.zero_mem _
    · intro x y hxs hys ihx ihy _
      have hx' : x ∈ I := hs ▸ hxs
      have hy' : y ∈ I := hs ▸ hys
      exact (map_add (reesAlgebra.degreeOne I) ⟨x, hx'⟩ ⟨y, hy'⟩).symm ▸
        Ideal.add_mem _ (ihx hx') (ihy hy')
    · intro r x hxs ih _
      have hx' : x ∈ I := hs ▸ hxs
      exact (map_smul (reesAlgebra.degreeOne I) r ⟨x, hx'⟩).symm ▸
        Submodule.smul_of_tower_mem _ r (ih hx')
  exact key a (hs ▸ a.2) a.2

end HironakaSchemeBlowUpReesIrrelevant

section HironakaSchemeBlowUpReesMap

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
/-
# The graded Rees algebra along a ring map, and `Proj.map` over degree zero

For a ring map `φ : R → S` and ideals `I ⊆ R`, `J ⊆ S` with `φ(I) ⊆ J`, applying `φ` to the
coefficients sends `Rees(I) = ⨁ Iⁿtⁿ` into `Rees(J)` degreewise: the graded ring map
`reesAlgebra.mapOfLe φ hIJ : grading I →+*ᵍ grading J`.  These are the transition maps of the
relative `Proj` of the Rees algebra of an ideal sheaf [Sta, Tags 01OF and 0804]: they are
induced by the restriction maps of the structure sheaf, along which `I(U) = I(V) Γ(U)`.  When
`J = I S`, the degree-one elements `b t`, `b ∈ J`, are `S`-combinations of the images `φ(a) t`,
`a ∈ I`, so the irrelevant ideal of `Rees(J)` lies in the image of that of `Rees(I)`
(`reesAlgebra.irrelevant_le_map_mapOfEq`, from the generation in degree one of
`Hironaka.Scheme.BlowUp.Rees.Irrelevant`) — the hypothesis under which Mathlib's `Proj.map` produces
`Proj Rees(J) ⟶ Proj Rees(I)`.

Mathlib's `Proj.map` comes with its chart compatibility `awayι_comp_map` but not with its
compatibility with the structure map `toSpecZero`; `Proj.map_toSpecZero` below proves it for any
graded ring map, by the affine cover of `Proj` and `awayι_toSpecZero`: on `Spec (B_{f s})₀` both
composites are `Spec` of the ring map `𝒜₀ → (B_{f s})₀`, `x ↦ f(x)/1`.

## Boundary cases

No hypothesis on `φ` (it need not be flat or injective); `I.map φ ≤ J` suffices for the graded
map, `I.map φ = J` for the `Proj.map` hypothesis.  `φ = id` gives the identity graded map
(`reesAlgebra.mapOfLe_id`) and composites compose (`reesAlgebra.mapOfLe_comp`).
-/

open AlgebraicGeometry

open Polynomial

universe u

section GradedMap

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable {I : Ideal R} {J : Ideal S} {K : Ideal T}

@[simp]
theorem reesAlgebra.coe_mapOfLe_apply (φ : R →+* S) (hIJ : I.map φ ≤ J) (p : reesAlgebra I) :
    ((reesAlgebra.mapOfLe φ hIJ p : reesAlgebra J) : S[X]) = (p : R[X]).map φ :=
  rfl

theorem reesAlgebra.mapOfLe_degreeOne (φ : R →+* S) (hIJ : I.map φ ≤ J) (a : I) :
    reesAlgebra.mapOfLe φ hIJ (reesAlgebra.degreeOne I a) =
      reesAlgebra.degreeOne J ⟨φ a, hIJ (Ideal.mem_map_of_mem φ a.2)⟩ :=
  Subtype.ext (by simp [map_monomial])

theorem reesAlgebra.mapOfLe_id (h : I.map (RingHom.id R) ≤ I) :
    reesAlgebra.mapOfLe (RingHom.id R) h = GradedRingHom.id (reesAlgebra.grading I) :=
  GradedRingHom.ext fun p => Subtype.ext (Polynomial.map_id (p := (p : R[X])))

theorem reesAlgebra.mapOfLe_comp (φ : R →+* S) (ψ : S →+* T) (hIJ : I.map φ ≤ J)
    (hJK : J.map ψ ≤ K) (hIK : I.map (ψ.comp φ) ≤ K) :
    reesAlgebra.mapOfLe (ψ.comp φ) hIK =
      (reesAlgebra.mapOfLe ψ hJK).comp (reesAlgebra.mapOfLe φ hIJ) :=
  GradedRingHom.ext fun p => Subtype.ext (Polynomial.map_map φ ψ (p : R[X])).symm

/-- The degree-zero restriction of a graded Rees map is the constant map `φ`, through the
identifications `grading I 0 ≅ R` and `grading J 0 ≅ S`. -/
theorem reesAlgebra.coe_mapOfLe_gradingZeroEquiv_symm (φ : R →+* S) (hIJ : I.map φ ≤ J) (r : R) :
    ((reesAlgebra.mapOfLe φ hIJ ((reesAlgebra.gradingZeroEquiv I).symm r) : reesAlgebra J) : S[X]) =
      (((reesAlgebra.gradingZeroEquiv J).symm (φ r) : reesAlgebra J) : S[X]) := by
  rw [reesAlgebra.coe_mapOfLe_apply, reesAlgebra.coe_gradingZeroEquiv_symm,
    reesAlgebra.coe_gradingZeroEquiv_symm, map_C]

/-- The `Proj.map` hypothesis: when `J = I S`, the irrelevant ideal of `Rees(J)` lies in the image
of that of `Rees(I)`, because `Rees(J)` is generated in degree one [Hau14, Definition 4.6] and
every degree-one element `b t`, `b ∈ J`, is an `S`-combination of the images `φ(a) t`, `a ∈ I`. -/
theorem reesAlgebra.irrelevant_le_map_mapOfEq (φ : R →+* S) (hJ : I.map φ = J) :
    HomogeneousIdeal.irrelevant (reesAlgebra.grading J) ≤
      (HomogeneousIdeal.irrelevant (reesAlgebra.grading I)).map (reesAlgebra.mapOfLe φ hJ.le) := by
  rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map]
  refine (reesAlgebra.irrelevant_le_span_degreeOne J).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨b, rfl⟩
  set M := (HomogeneousIdeal.irrelevant (reesAlgebra.grading I)).toIdeal.map
    (reesAlgebra.mapOfLe φ hJ.le) with hM
  have hb : (b : S) ∈ Ideal.map φ I := hJ ▸ b.2
  refine Submodule.span_induction
    (p := fun b _ => ∀ hb : b ∈ J, reesAlgebra.degreeOne J ⟨b, hb⟩ ∈ M) ?_ ?_ ?_ ?_ hb b.2
  · rintro _ ⟨a, ha, rfl⟩ hb
    rw [show reesAlgebra.degreeOne J ⟨φ a, hb⟩ =
        reesAlgebra.mapOfLe φ hJ.le (reesAlgebra.degreeOne I ⟨a, ha⟩) from
      (reesAlgebra.mapOfLe_degreeOne φ hJ.le ⟨a, ha⟩).symm]
    exact Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (reesAlgebra.degreeOne_mem _))
  · intro _
    exact (map_zero (reesAlgebra.degreeOne J)).symm ▸ Ideal.zero_mem _
  · intro x y hx hy ihx ihy _
    have hx' : x ∈ J := hJ ▸ hx
    have hy' : y ∈ J := hJ ▸ hy
    exact (map_add (reesAlgebra.degreeOne J) ⟨x, hx'⟩ ⟨y, hy'⟩).symm ▸
      Ideal.add_mem _ (ihx hx') (ihy hy')
  · intro s x hx ih _
    have hx' : x ∈ J := hJ ▸ hx
    exact (map_smul (reesAlgebra.degreeOne J) s ⟨x, hx'⟩).symm ▸
      Submodule.smul_of_tower_mem _ s (ih hx')

end GradedMap

section ProjMap

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Graded

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- The degree-zero part of a graded ring map, as a ring map `𝒜 0 →+* ℬ 0`. -/
def GradedRingHom.zeroRingHom (f : 𝒜 →+*ᵍ ℬ) : 𝒜 0 →+* ℬ 0 where
  toFun x := ⟨f x, map_mem f x.2⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f (x : A) (y : A))
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f (x : A) (y : A))

@[simp]
theorem GradedRingHom.coe_zeroRingHom_apply (f : 𝒜 →+*ᵍ ℬ) (x : 𝒜 0) :
    (GradedRingHom.zeroRingHom f x : B) = f x :=
  rfl

/-- `Away.map` sends the constants of degree zero to the constants of degree zero. -/
theorem AlgebraicGeometry.Away.map_fromZeroRingHom (f : 𝒜 →+*ᵍ ℬ) (s : A) (x : 𝒜 0) :
    HomogeneousLocalization.Away.map f s (fromZeroRingHom 𝒜 (Submonoid.powers s) x) =
      fromZeroRingHom ℬ (Submonoid.powers (f s)) (GradedRingHom.zeroRingHom f x) := by
  change HomogeneousLocalization.map f _ (HomogeneousLocalization.mk ⟨0, x, 1, one_mem _⟩) =
    HomogeneousLocalization.mk ⟨0, GradedRingHom.zeroRingHom f x, 1, one_mem _⟩
  rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.ext_iff_val, val_mk, val_mk]
  congr 1
  exact Subtype.ext (map_one f)

variable (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)

/-- The chart-by-chart statement of `Proj.map_toSpecZero`: on the chart `D₊(f x)` of `Proj ℬ`
both composites are `Spec` of the ring map `𝒜₀ → (B_{f x})₀`, `x ↦ f(x)/1`. -/
theorem AlgebraicGeometry.Proj.awayι_map_toSpecZero (i : ℕ+) (x : 𝒜 i) :
    Proj.awayι ℬ (f x) (f.2 x.2) i.pos ≫ Proj.map f hf ≫ Proj.toSpecZero 𝒜 =
      Proj.awayι ℬ (f x) (f.2 x.2) i.pos ≫ Proj.toSpecZero ℬ ≫
        Spec.map (CommRingCat.ofHom (GradedRingHom.zeroRingHom f)) := by
  rw [Proj.awayι_comp_map_assoc _ _ i.pos _ x.2, Proj.awayι_toSpecZero,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  exact Away.map_fromZeroRingHom f _ y

/-- `Proj.map` over the structure maps to degree zero: for a graded ring map `f : 𝒜 → ℬ`, the
square `Proj ℬ → Proj 𝒜` over `Spec ℬ₀ → Spec 𝒜₀` commutes (Mathlib has the chart compatibility
`Proj.awayι_comp_map`; this is its consequence for `Proj.toSpecZero`, by the affine cover of
`Proj ℬ` and `Proj.awayι_toSpecZero`). -/
@[reassoc]
theorem AlgebraicGeometry.Proj.map_toSpecZero :
    Proj.map f hf ≫ Proj.toSpecZero 𝒜 =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (GradedRingHom.zeroRingHom f)) :=
  (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s =>
    Proj.awayι_map_toSpecZero f hf s.1 s.2

end ProjMap

end HironakaSchemeBlowUpReesMap

section HironakaSchemeBlowUpAffineBlowUpDefs

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
/-
# Affine blow-ups and their gluing datum

For an ideal `I` of a commutative ring `R`, the blow-up of `Spec R` along the closed subscheme
`Spec (R/I)` is `Proj` of the graded Rees algebra `⨁ₙ Iⁿ tⁿ`, with the morphism to `Spec R` induced
by the inclusion `R → Rees(I)` in degree zero [Hau14, Definition 4.7]; [Sta, Tags 01OF and 0804],
restricted to an affine base: `affineBlowUp I` and `affineBlowUp.π I`. The map `π` is
`Proj.toSpecZero` followed by `Spec.map` of the degree-zero identification `R ≅ (Rees I)₀`
(`reesAlgebra.gradingZeroEquiv`), written as the `hom` of the corresponding isomorphism of
`CommRingCat` so that Mathlib's instances see an isomorphism; `Spec.map` reverses the direction.

For `φ : R → S` with `I S = J`, the graded map `Rees(I) → Rees(J)` induces, through Mathlib's
`Proj.map`, the morphism of affine blow-ups
`affineBlowUp.mapOfEq φ : affineBlowUp J ⟶ affineBlowUp I` over `Spec.map φ` (the functoriality of
`Proj` in the graded ring, [Sta, Tags 01OF and 01LH]); `affineBlowUp.mapHom` is the same morphism
for a morphism of `CommRingCat`. It is functorial, from `Proj.map_id` and `Proj.map_comp`, and lies
over `Spec.map φ`, from `Proj.map_toSpecZero` and the degree-zero identifications `R ≅ (Rees I)₀`,
`S ≅ (Rees J)₀`.

The blow-up of a scheme `X` along an ideal sheaf `I` is `Proj_X (⨁ₙ Iⁿ)`, obtained by gluing the
affine blow-ups `Proj Rees(I(U))` over the affine opens `U` of `X` along the canonical isomorphisms
`π⁻¹(U) ≅ Proj Rees(I(U))`; the relative gluing lemma [Sta, Tag 01LH] performs this from a functor
on the affine opens and pullback squares over the inclusions, in Mathlib's form
`Scheme.Cover.RelativeGluingData` over the directed cover `X.directedAffineCover` of all affine
opens. The functor is `affineBlowUpFunctor I : U ↦ affineBlowUp (I.ideal U)`, with transition map
for `U ≤ V` the morphism of affine blow-ups induced by the restriction `Γ(X, V) → Γ(X, U)`, along
which `I(U) = I(V) Γ(U)` (Mathlib's `IdealSheafData.map_ideal`); `affineBlowUpNatTrans I` has the
components `affineBlowUp.π ≫ U.isoSpec.inv : affineBlowUp (I.ideal U) ⟶ U`. Given a proof `h` that
its naturality squares are pullbacks, `relativeGluingDataOf I h` is the gluing datum and
`blowUpOf I h` with `blowUpOf.π I h` the glued scheme over `X`.
-/

namespace AlgebraicGeometry

open AlgebraicGeometry CategoryTheory

universe u

section AffineBlowUp

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- **The affine blow-up** of `Spec R` along `I`: `Proj` of the graded Rees algebra `⨁ₙ Iⁿ tⁿ`
[Hau14, Definition 4.7]; [Sta, Tags 01OF and 0804].  An `abbrev`, so that Mathlib's instances on
`Proj` (separatedness, the chart cover, …) apply to it directly. -/
noncomputable abbrev affineBlowUp : Scheme.{u} := Proj (reesAlgebra.grading I)

/-- **The blow-up map** `π : affineBlowUp I ⟶ Spec R`, induced by the natural ring homomorphism
`R → Rees(I)` [Hau14, Definition 4.7]: `Proj.toSpecZero` followed by `Spec` of the degree-zero
identification `R ≅ (Rees I)₀`. -/
noncomputable def affineBlowUp.π : affineBlowUp I ⟶ Spec (.of R) :=
  Proj.toSpecZero (reesAlgebra.grading I) ≫
    Spec.map (reesAlgebra.gradingZeroEquiv I).symm.toCommRingCatIso.hom

end AffineBlowUp

section Map

open Polynomial

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable {I : Ideal R} {J : Ideal S} {K : Ideal T}

/-- The morphism of affine blow-ups `affineBlowUp J ⟶ affineBlowUp I` induced by `φ : R →+* S`
with `I.map φ = J`: `Proj.map` of the graded map `Rees(I) → Rees(J)` [Sta, Tag 01OF]. -/
noncomputable def affineBlowUp.mapOfEq (φ : R →+* S) (hJ : I.map φ = J) :
    affineBlowUp J ⟶ affineBlowUp I :=
  Proj.map (reesAlgebra.mapOfLe φ hJ.le) (reesAlgebra.irrelevant_le_map_mapOfEq φ hJ)

/-- Functoriality, identity: the identity ring map induces the identity of the affine blow-up
(from `Proj.map_id`). -/
theorem affineBlowUp.mapOfEq_id (I : Ideal R) (hJ : I.map (RingHom.id R) = I) :
    affineBlowUp.mapOfEq (RingHom.id R) hJ = 𝟙 (affineBlowUp I) := by
  have key : ∀ (f : reesAlgebra.grading I →+*ᵍ reesAlgebra.grading I) (hf),
      f = GradedRingHom.id _ → Proj.map f hf = 𝟙 (Proj (reesAlgebra.grading I)) := by
    rintro f hf rfl
    exact Proj.map_id
  exact key _ _ (reesAlgebra.mapOfLe_id hJ.le)

theorem affineBlowUp.mapOfEq_eq_id {φ : R →+* R} (hφ : φ = RingHom.id R) (I : Ideal R)
    (hJ : I.map φ = I) : affineBlowUp.mapOfEq φ hJ = 𝟙 (affineBlowUp I) := by
  subst hφ
  exact affineBlowUp.mapOfEq_id I hJ

/-- Functoriality, composites (from `Proj.map_comp`). -/
theorem affineBlowUp.mapOfEq_comp (φ : R →+* S) (ψ : S →+* T) (hJ : I.map φ = J)
    (hK : J.map ψ = K) (hK' : I.map (ψ.comp φ) = K) :
    affineBlowUp.mapOfEq (ψ.comp φ) hK' =
      affineBlowUp.mapOfEq ψ hK ≫ affineBlowUp.mapOfEq φ hJ := by
  have key : ∀ (g : reesAlgebra.grading I →+*ᵍ reesAlgebra.grading K) (hg),
      g = (reesAlgebra.mapOfLe ψ hK.le).comp (reesAlgebra.mapOfLe φ hJ.le) →
        Proj.map g hg = Proj.map (reesAlgebra.mapOfLe ψ hK.le)
          (reesAlgebra.irrelevant_le_map_mapOfEq ψ hK) ≫ Proj.map (reesAlgebra.mapOfLe φ hJ.le)
          (reesAlgebra.irrelevant_le_map_mapOfEq φ hJ) := by
    rintro g hg rfl
    exact Proj.map_comp _ _ _ _
  exact key _ _ (reesAlgebra.mapOfLe_comp φ ψ hJ.le hK.le hK'.le)

theorem affineBlowUp.mapOfEq_eq_comp {φ : R →+* S} {ψ : S →+* T} {χ : R →+* T}
    (hχ : χ = ψ.comp φ) (hJ : I.map φ = J) (hK : J.map ψ = K) (hK' : I.map χ = K) :
    affineBlowUp.mapOfEq χ hK' = affineBlowUp.mapOfEq ψ hK ≫ affineBlowUp.mapOfEq φ hJ := by
  subst hχ
  exact affineBlowUp.mapOfEq_comp φ ψ hJ hK hK'

/-- Over the base: `mapOfEq φ` lies over `Spec.map φ` — the blow-up map is induced by `R → Rees(I)`
[Hau14, Definition 4.7], naturally in `R`; from `Proj.map_toSpecZero` and the degree-zero
identifications `reesAlgebra.gradingZeroEquiv`. -/
theorem affineBlowUp.mapOfEq_π (φ : R →+* S) (hJ : I.map φ = J) :
    affineBlowUp.mapOfEq φ hJ ≫ affineBlowUp.π I =
      affineBlowUp.π J ≫ Spec.map (CommRingCat.ofHom φ) := by
  unfold affineBlowUp.mapOfEq affineBlowUp.π
  rw [Category.assoc, Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    RingEquiv.toCommRingCatIso_hom, RingEquiv.coe_toRingHom]
  exact Subtype.ext (Subtype.ext (reesAlgebra.coe_mapOfLe_gradingZeroEquiv_symm φ hJ.le r))

section CommRingCat

/- ### The same morphisms for morphisms of `CommRingCat`

Applying `affineBlowUp.mapOfEq` to a restriction map `Γ(X, V) ⟶ Γ(X, U)` of a scheme through its
underlying ring map makes Lean unify the ring instances on the carrier `↑Γ(X, U)` obtained by two
different routes, which unfolds the presheaf and times out; passing the rings as objects of
`CommRingCat` avoids it.  The gluing functor `affineBlowUpFunctor` below uses these forms. -/

variable {R S T : CommRingCat.{u}} {I : Ideal R} {J : Ideal S} {K : Ideal T}

/-- `affineBlowUp.mapOfEq` for a morphism `φ : R ⟶ S` of `CommRingCat`. -/
noncomputable def affineBlowUp.mapHom (φ : R ⟶ S) (hJ : I.map φ.hom = J) :
    affineBlowUp J ⟶ affineBlowUp I :=
  affineBlowUp.mapOfEq φ.hom hJ

theorem affineBlowUp.mapHom_eq_id {φ : R ⟶ R} (hφ : φ = 𝟙 R) (I : Ideal R)
    (hJ : I.map φ.hom = I) : affineBlowUp.mapHom φ hJ = 𝟙 (affineBlowUp I) := by
  subst hφ
  exact affineBlowUp.mapOfEq_eq_id CommRingCat.hom_id I hJ

theorem affineBlowUp.mapHom_eq_comp {φ : R ⟶ S} {ψ : S ⟶ T} {χ : R ⟶ T} (hχ : χ = φ ≫ ψ)
    (hJ : I.map φ.hom = J) (hK : J.map ψ.hom = K) (hK' : I.map χ.hom = K) :
    affineBlowUp.mapHom χ hK' = affineBlowUp.mapHom ψ hK ≫ affineBlowUp.mapHom φ hJ := by
  subst hχ
  exact affineBlowUp.mapOfEq_eq_comp (CommRingCat.hom_comp φ ψ) hJ hK hK'

/-- Over the base, for a morphism of `CommRingCat`: `mapHom φ` lies over `Spec.map φ`. -/
@[reassoc]
theorem affineBlowUp.mapHom_π (φ : R ⟶ S) (hJ : I.map φ.hom = J) :
    affineBlowUp.mapHom φ hJ ≫ affineBlowUp.π I = affineBlowUp.π J ≫ Spec.map φ := by
  unfold affineBlowUp.mapHom
  rw [affineBlowUp.mapOfEq_π, CommRingCat.ofHom_hom]

end CommRingCat

end Map

section Gluing

open Polynomial

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The affineness of an affine open, as a term whose type is syntactically `IsAffineOpen U.1`
(the membership `U.2 : U.1 ∈ X.affineOpens` unfolds to it only at default transparency, which
breaks the motives of `rw`). -/
theorem affineOpens_isAffineOpen (U : X.affineOpens) : IsAffineOpen U.1 := U.2

section Functor

/-- **The functor of affine blow-ups** on the affine opens of `X`, `U ↦ affineBlowUp (I.ideal U)`,
with transition map for `U ≤ V` the morphism induced by the restriction `Γ(X, V) → Γ(X, U)`,
along which `I(U) = I(V) Γ(U)` (`IdealSheafData.map_ideal`) [Sta, Tags 01OF and 01LH]. -/
noncomputable def affineBlowUpFunctor : X.affineOpens ⥤ Scheme.{u} where
  obj U := affineBlowUp (I.ideal U)
  map {U V} h :=
    affineBlowUp.mapHom (R := Γ(X, V)) (S := Γ(X, U)) (I := I.ideal V) (J := I.ideal U)
      (X.presheaf.map (homOfLE h.le).op) (I.map_ideal h.le)
  map_id U := by
    have hφ : X.presheaf.map (homOfLE (X := X.Opens) (leOfHom (𝟙 U))).op = 𝟙 Γ(X, U) := by
      rw [show homOfLE (X := X.Opens) (leOfHom (𝟙 U)) = 𝟙 (U : X.Opens) from rfl, op_id,
        CategoryTheory.Functor.map_id]
    exact affineBlowUp.mapHom_eq_id hφ _ _
  map_comp {U V W} f g := by
    have hχ : X.presheaf.map (homOfLE (X := X.Opens) (leOfHom (f ≫ g))).op =
        X.presheaf.map (homOfLE (X := X.Opens) (leOfHom g)).op ≫
          X.presheaf.map (homOfLE (X := X.Opens) (leOfHom f)).op := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp]
      rfl
    exact affineBlowUp.mapHom_eq_comp hχ (I.map_ideal g.le) (I.map_ideal f.le) _

/-- **The structure maps** `affineBlowUp (I.ideal U) ⟶ U`, `π` followed by `U ≅ Spec Γ(X, U)`, as
a natural transformation to the directed affine cover's diagram [Sta, Tag 01LH]. -/
noncomputable def affineBlowUpNatTrans :
    affineBlowUpFunctor I ⟶ X.directedAffineCover.functorOfLocallyDirected where
  app U := affineBlowUp.π (I.ideal U) ≫ (affineOpens_isAffineOpen U).isoSpec.inv
  naturality {U V} h := by
    have hle : U ≤ V := h.le
    have hle' : (U : X.Opens) ≤ V := hle
    obtain rfl : h = homOfLE hle := (homOfLE_leOfHom h).symm
    have key : Spec.map (X.presheaf.map (homOfLE (X := X.Opens) hle).op) ≫
        (affineOpens_isAffineOpen V).isoSpec.inv =
        (affineOpens_isAffineOpen U).isoSpec.inv ≫ X.homOfLE hle' := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, IsAffineOpen.isoSpec_hom,
        IsAffineOpen.isoSpec_hom]
      exact Scheme.Opens.toSpecΓ_SpecMap_presheaf_map _ _ hle'
    change affineBlowUp.mapHom (R := Γ(X, V)) (S := Γ(X, U)) (I := I.ideal V) (J := I.ideal U)
        (X.presheaf.map (homOfLE (X := X.Opens) hle).op) (I.map_ideal hle) ≫
        (affineBlowUp.π (I.ideal V) ≫ (affineOpens_isAffineOpen V).isoSpec.inv) =
      (affineBlowUp.π (I.ideal U) ≫ (affineOpens_isAffineOpen U).isoSpec.inv) ≫ X.homOfLE hle'
    calc _ = affineBlowUp.π (I.ideal U) ≫
          Spec.map (X.presheaf.map (homOfLE (X := X.Opens) hle).op) ≫
            (affineOpens_isAffineOpen V).isoSpec.inv :=
          affineBlowUp.mapHom_π_assoc (R := Γ(X, V)) (S := Γ(X, U)) (I := I.ideal V)
            (J := I.ideal U) _ (I.map_ideal hle) _
      _ = affineBlowUp.π (I.ideal U) ≫
          (affineOpens_isAffineOpen U).isoSpec.inv ≫ X.homOfLE hle' := by
          rw [key]
      _ = _ := (Category.assoc _ _ _).symm

end Functor

section Glued

variable (h : (affineBlowUpNatTrans I).Equifibered)

/-- The relative gluing datum of the affine blow-ups over the directed affine cover
[Sta, Tag 01LH], given the pullback squares `h`. -/
noncomputable def relativeGluingDataOf : X.directedAffineCover.RelativeGluingData where
  functor := affineBlowUpFunctor I
  natTrans := affineBlowUpNatTrans I
  equifibered := h

/-- **The blow-up of `X` along `I`**, glued from the affine blow-ups over the affine opens
[Sta, Tags 01OF and 01LH], given the pullback squares `h`. -/
noncomputable abbrev blowUpOf : Scheme.{u} := (relativeGluingDataOf I h).glued

/-- The blow-up map `blowUpOf I h ⟶ X`. -/
noncomputable def blowUpOf.π : blowUpOf I h ⟶ X := (relativeGluingDataOf I h).toBase

end Glued

end Gluing

end AlgebraicGeometry

end HironakaSchemeBlowUpAffineBlowUpDefs

section HironakaSchemeBlowUpAffineBlowUpAlgebra

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
/-
# The affine blow-up algebra `R[I/a]`

For an ideal `I ⊆ R` and `a ∈ I`, the affine blow-up algebra `R[I/a]` is the `R`-subalgebra of
the localization `R_a = R[1/a]` generated by the fractions `x/a`, `x ∈ I` [Sta, Tag 052P]; it is
Hauser's ring extension `R_j = R[g₁/g_j, …, g_k/g_j] ⊆ R_{g_j}` [Hau14, Definition 4.13] and the
degree-zero part of the localized Rees algebra, consisting of the fractions `f/gˡ` with `f ∈ Iˡ`
[Hau14, Definition 4.16].  Its elements are exactly the fractions `x/aⁿ` with `x ∈ Iⁿ`
(`mem_affineBlowUpAlgebra_iff`): the set of such fractions contains the generators and the
constants and is closed under sums (`x/aⁿ + y/aᵐ = (aᵐx + aⁿy)/aⁿ⁺ᵐ`, with `aᵐx ∈ Iⁿ⁺ᵐ` because
`a ∈ I`) and products, and conversely `x/aⁿ⁺¹ = ∑ (d/aⁿ)(c/a)` for `x = ∑ dc ∈ Iⁿ · I`.
Equality of fractions is that of `R_a`: `x/aⁿ = y/aᵐ` iff `aᵏ(aᵐx − aⁿy) = 0` for some `k`
(`IsLocalization.mk'_eq_iff_eq`).

The definition makes sense for every `a`; the membership lemma uses `a ∈ I` (as the sources
assume) exactly once, to place `aᵐx` in `Iⁿ⁺ᵐ` when adding two fractions — for `a ∉ I` it fails
(`R = k[a, b]`, `I = (b)`: `b/a + b²/a²` is no `z/aⁿ` with `z ∈ (bⁿ)`).  Boundary cases: `a = 1`
gives `R_1 ≅ R` and `R[I/1] = R_1` (every constant is a fraction `x/1⁰`); `a` nilpotent gives
the zero ring `R_a`.  The properties of `R[I/a]` (its generators, `a` a nonzerodivisor,
`I·R[I/a] = a·R[I/a]`, the lifting property) are in `Hironaka.Scheme.BlowUp.AffineAlgebra`; its
spectrum is the chart of the affine blow-up at `a` (`Hironaka.Scheme.BlowUp.Rees.ChartRing`).
-/

namespace AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R]

/-- The fraction `x / aⁿ` in `R_a`, the shape of the elements of `R[I/a]`. -/
noncomputable abbrev awayFrac (a : R) (n : ℕ) (x : R) : Localization.Away a :=
  Localization.mk x ⟨a ^ n, n, rfl⟩

/-- **The affine blow-up algebra** `R[I/a]` [Sta, Tag 052P]; [Hau14, Definitions 4.13 and 4.16]:
the `R`-subalgebra of `R_a` generated by the fractions `x/a`, `x ∈ I`.  Its elements are the
fractions `x/aⁿ` with `x ∈ Iⁿ` (`mem_affineBlowUpAlgebra_iff`). -/
noncomputable def affineBlowUpAlgebra (I : Ideal R) (a : R) : Subalgebra R (Localization.Away a) :=
  Algebra.adjoin R ((fun x => Localization.mk x ⟨a, Submonoid.mem_powers a⟩) '' (I : Set R))

variable {I : Ideal R} {a : R}

theorem awayFrac_one (x : R) : awayFrac a 1 x = Localization.mk x ⟨a, Submonoid.mem_powers a⟩ := by
  unfold awayFrac
  congr 1
  exact Subtype.ext (pow_one a)

theorem awayFrac_zero (x : R) : awayFrac a 0 x = algebraMap R (Localization.Away a) x := by
  rw [← Localization.mk_one_eq_algebraMap]
  unfold awayFrac
  congr 1
  exact Subtype.ext (pow_zero a)

theorem awayFrac_add (n m : ℕ) (x y : R) :
    awayFrac a n x + awayFrac a m y = awayFrac a (n + m) (a ^ m * x + a ^ n * y) := by
  unfold awayFrac
  rw [Localization.add_mk]
  congr 1
  · ring
  · exact Subtype.ext (pow_add a n m).symm

theorem awayFrac_mul (n m : ℕ) (x y : R) :
    awayFrac a n x * awayFrac a m y = awayFrac a (n + m) (x * y) := by
  unfold awayFrac
  rw [Localization.mk_mul]
  congr 1
  exact Subtype.ext (pow_add a n m).symm

/-- The fractions `x/aⁿ`, `x ∈ Iⁿ`, lie in `R[I/a]` [Sta, Tag 052P]. -/
theorem awayFrac_mem_affineBlowUpAlgebra (n : ℕ) {x : R} (hx : x ∈ I ^ n) :
    awayFrac a n x ∈ affineBlowUpAlgebra I a := by
  induction n generalizing x with
  | zero =>
    rw [awayFrac_zero]
    exact Subalgebra.algebraMap_mem _ x
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on'
      (C := fun x _ => awayFrac a (n + 1) x ∈ affineBlowUpAlgebra I a) ?_ ?_ hx
    · intro d hd c hc
      rw [← awayFrac_mul, awayFrac_one]
      exact Subalgebra.mul_mem _ (ih hd) (Algebra.subset_adjoin ⟨c, hc, rfl⟩)
    · intro x _ y _ hx' hy'
      have : awayFrac a (n + 1) (x + y) = awayFrac a (n + 1) x + awayFrac a (n + 1) y := by
        unfold awayFrac
        rw [Localization.add_mk_self]
      rw [this]
      exact Subalgebra.add_mem _ hx' hy'

/-- The membership lemma [Sta, Tag 052P]: the elements of `R[I/a]` are exactly the fractions
`x/aⁿ` with `x ∈ Iⁿ`. -/
theorem mem_affineBlowUpAlgebra_iff (ha : a ∈ I) {y : Localization.Away a} :
    y ∈ affineBlowUpAlgebra I a ↔ ∃ n, ∃ x ∈ I ^ n, y = awayFrac a n x := by
  constructor
  · intro hy
    refine Algebra.adjoin_induction (p := fun y _ => ∃ n, ∃ x ∈ I ^ n, y = awayFrac a n x)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨1, x, by simpa using hx, (awayFrac_one x).symm⟩
    · intro r
      exact ⟨0, r, by simp, (awayFrac_zero r).symm⟩
    · rintro _ _ _ _ ⟨n, x, hx, rfl⟩ ⟨m, y, hy, rfl⟩
      refine ⟨n + m, a ^ m * x + a ^ n * y, Ideal.add_mem _ ?_ ?_, awayFrac_add n m x y⟩
      · rw [add_comm n m, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha m) hx
      · rw [pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha n) hy
    · rintro _ _ _ _ ⟨n, x, hx, rfl⟩ ⟨m, y, hy, rfl⟩
      exact ⟨n + m, x * y, (pow_add I n m).symm ▸ Ideal.mul_mem_mul hx hy, awayFrac_mul n m x y⟩
  · rintro ⟨n, x, hx, rfl⟩
    exact awayFrac_mem_affineBlowUpAlgebra n hx

end AlgebraicGeometry

end HironakaSchemeBlowUpAffineBlowUpAlgebra

section HironakaSchemeBlowUpAffineAlgebra

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
/-
# The affine blow-up algebra `R[I/a]`: elements, basic properties, lifting

For a ring `R`, an ideal `I ⊆ R` and an element `a ∈ R`, the affine blow-up algebra `R[I/a]` is
the `R`-subalgebra of `R_a = R[1/a]` generated by the fractions `x/a`, `x ∈ I` [Sta, Tag 052P];
[Hau14, Definition 4.13] (the rings `R[g₁/gⱼ, …, g_k/gⱼ] ⊆ R_{gⱼ}`); [Hau14, Definition 4.16] (the
degree-zero part of the localized Rees algebra).  `Spec R[I/a]` is the chart of the blow-up of
`Spec R` along `I` at the generator `a` (`Hironaka.Scheme.BlowUp.AffineBlowUp.Chart`).  The
definition `AlgebraicGeometry.affineBlowUpAlgebra` is in
`Hironaka.Scheme.BlowUp.AffineBlowUpAlgebra`; this module builds its properties.

## Main declarations

* `affineBlowUpAlgebra.frac hx = x/a` for `x ∈ I`, the generators, written as
  `algebraMap x * invSelf a` (`coe_frac`; `coe_frac_eq_awayFrac` relates them to the fraction
  `awayFrac a 1 x` of the definition module); `affineBlowUpAlgebra_eq_adjoin` and the induction
  principle `affineBlowUpAlgebra.induction_on`.
* `affineBlowUpAlgebra.mem_iff`: for `a ∈ I` the elements of `R[I/a]` are the fractions `x/aⁿ`
  with `x ∈ Iⁿ`; `algebraMap_mul_pow_eq_iff`: `x/aⁿ = y/aᵐ` in `R_a` iff `aᵏ(aᵐx − aⁿy) = 0`
  for some `k`.
* `affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors`, `map_algebraMap_eq_span_singleton`,
  `isLocalization_away` [Sta, Tag 07Z3]: `a` is a nonzerodivisor of `R[I/a]`,
  `I·R[I/a] = a·R[I/a]` for `a ∈ I`, and `R[I/a]_a = R_a`.
* `affineBlowUpAlgebra.lift` with `lift_comp_algebraMap`, `lift_unique`, `mul_pow_of_comp_eq`
  [Hau14, Theorem 4.18, proof (d)]: if `β : R → S` sends `f ∈ I` to a nonzerodivisor generating
  `β(I)S`, there is a unique ring map `δ : R[I/f] → S` extending `β`, and it is given by
  "division by `β(f)`": `δ(x/fⁿ)·β(f)ⁿ = β(x)`.

## The arguments

*Elements.*  A generator `x/a` is `x/a¹`; `r ∈ R` is `r/a⁰`; a sum
`x/aⁿ + y/aᵐ = (x aᵐ + y aⁿ)/aⁿ⁺ᵐ` needs `a ∈ I` to keep the numerator in `Iⁿ⁺ᵐ`; a product is
`xy/aⁿ⁺ᵐ`.  Conversely `x/aⁿ ∈ R[I/a]` for `x ∈ Iⁿ` by induction on `n`, since `Iⁿ⁺¹ = I·Iⁿ`.

*Basic properties.*  `a` is a unit of `R_a ⊇ R[I/a]`, so multiplication by `a` is injective on
`R[I/a]`.  For `x ∈ I`, `x = a·(x/a)` shows `I·R[I/a] ⊆ (a)`, and `a ∈ I` gives the other
inclusion.  `R_a` is the localization of `R[I/a]` at `a` because `a` is a unit of `R_a`, every
element of `R_a` is `p/aⁿ = (image of p)·a⁻ⁿ`, and `R[I/a] → R_a` is injective.

*Lifting.*  Hauser defines `δ(hₗ/fˡ) = aₗ` where `β(hₗ) = aₗ β(f)ˡ`, the quotient being unique
because `β(f)` is a nonzerodivisor.  This division is realized as follows: `β` induces
`R_f → S_{β(f)}` on localizations; restricted to `R[I/f]` its values lie in the image of `S`,
because `β(x) ∈ (β(I)S)ⁿ = (β(f)ⁿ)` for `x ∈ Iⁿ`; and `S → S_{β(f)}` is injective because `β(f)` is
a nonzerodivisor.  So `δ` is the composite of the restricted map with the inverse of this
injection.  Uniqueness: a ring map `δ'` extending `β` satisfies `δ'(z) β(f)ⁿ = β(x)` whenever
`z fⁿ = x`, which pins `δ'(z)` by cancellation.

## Conventions

The definition takes any `a : R`; the hypothesis `a ∈ I` of the sources enters only the lemmas
that need it.  The fraction `x/a` is `algebraMap R R_a x * invSelf a` with
`IsLocalization.Away.invSelf a = 1/a`, and `x/aⁿ` is written multiplicatively (`y * aⁿ = x`).

## Boundary cases

`a = 0`: `R_a` and `R[I/a]` are the zero ring.  `a = 1`: `R[I/1]` is the image of `R` in
`R_1 ≅ R`.  `I = ⊥`: `R[⊥/a]` is the image of `R` in `R_a`.  `I = ⊤`, `a ∈ I` arbitrary:
`R[R/a] = R_a`.
-/

universe u v

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] (I : Ideal R) (a : R)

variable {a} in
/-- The fraction `x/a` of `R_a` (the generator shape of the definition module) is
`algebraMap x * invSelf a` with `invSelf a = 1/a`. -/
theorem awayFrac_one_eq (x : R) :
    awayFrac a 1 x = algebraMap R (Localization.Away a) x * IsLocalization.Away.invSelf a := by
  rw [awayFrac_one, Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  rfl

/-- `R[I/a]` is generated by the fractions `algebraMap x * invSelf a`, `x ∈ I` (the definition's
generators `Localization.mk x a` rewritten). -/
theorem affineBlowUpAlgebra_eq_adjoin :
    affineBlowUpAlgebra I a = Algebra.adjoin R
      ((fun x : R => algebraMap R (Localization.Away a) x * IsLocalization.Away.invSelf a) ''
        I) := by
  unfold affineBlowUpAlgebra
  congr 1
  exact Set.image_congr fun x _ => (awayFrac_one x).symm.trans (awayFrac_one_eq x)

namespace affineBlowUpAlgebra

open IsLocalization.Away

variable {I a}

theorem mul_invSelf_mem {x : R} (hx : x ∈ I) :
    algebraMap R (Localization.Away a) x * invSelf a ∈ affineBlowUpAlgebra I a := by
  rw [affineBlowUpAlgebra_eq_adjoin]
  exact Algebra.subset_adjoin ⟨x, hx, rfl⟩

/-- The generator `x/a ∈ R[I/a]` for `x ∈ I`. -/
noncomputable def frac {x : R} (hx : x ∈ I) : affineBlowUpAlgebra I a :=
  ⟨algebraMap R (Localization.Away a) x * invSelf a, mul_invSelf_mem hx⟩

@[simp]
theorem coe_frac {x : R} (hx : x ∈ I) :
    (frac (a := a) hx : Localization.Away a) = algebraMap R (Localization.Away a) x * invSelf a :=
  rfl

theorem coe_frac_eq_awayFrac {x : R} (hx : x ∈ I) :
    (frac (a := a) hx : Localization.Away a) = awayFrac a 1 x :=
  (awayFrac_one_eq x).symm

/-- Induction over `R[I/a]` along its generators `x/a`, the constants, sums and products. -/
@[elab_as_elim]
theorem induction_on {p : ∀ y : Localization.Away a, y ∈ affineBlowUpAlgebra I a → Prop}
    (mem : ∀ x (hx : x ∈ I),
      p (algebraMap R (Localization.Away a) x * invSelf a) (mul_invSelf_mem hx))
    (algebraMap : ∀ r, p (algebraMap R (Localization.Away a) r) (Subalgebra.algebraMap_mem _ r))
    (add : ∀ y z hy hz, p y hy → p z hz → p (y + z) (add_mem hy hz))
    (mul : ∀ y z hy hz, p y hy → p z hz → p (y * z) (mul_mem hy hz))
    {y : Localization.Away a} (hy : y ∈ affineBlowUpAlgebra I a) : p y hy := by
  have heq := affineBlowUpAlgebra_eq_adjoin I a
  have hmem := heq.ge
  refine Algebra.adjoin_induction (p := fun y _ => ∀ hy : y ∈ affineBlowUpAlgebra I a, p y hy)
    ?_ ?_ ?_ ?_ (heq.le hy) hy
  · rintro _ ⟨x, hx, rfl⟩ _
    exact mem x hx
  · intro r _
    exact algebraMap r
  · intro y z hy hz ihy ihz _
    exact add y z (hmem hy) (hmem hz) (ihy _) (ihz _)
  · intro y z hy hz ihy ihz _
    exact mul y z (hmem hy) (hmem hz) (ihy _) (ihz _)

/-- `x/aⁿ ∈ R[I/a]` for `x ∈ Iⁿ`. -/
theorem mul_invSelf_pow_mem :
    ∀ (n : ℕ) {x : R}, x ∈ I ^ n →
      algebraMap R (Localization.Away a) x * invSelf a ^ n ∈ affineBlowUpAlgebra I a
  | 0, x, _ => by simp only [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ x
  | n + 1, x, hx => by
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun m hm k hk => ?_) (fun y z hy hz => ?_)
    · have : algebraMap R (Localization.Away a) (m * k) * invSelf a ^ (n + 1) =
          (algebraMap R (Localization.Away a) m * invSelf a) *
            (algebraMap R (Localization.Away a) k * invSelf a ^ n) := by
        rw [map_mul, pow_succ']; ring
      rw [this]
      exact mul_mem (mul_invSelf_mem hm) (mul_invSelf_pow_mem n hk)
    · rw [map_add, add_mul]
      exact add_mem hy hz

/-- For `a ∈ I`, `y ∈ R[I/a]` iff `y · aⁿ = x` in `R_a` for some `n` and `x ∈ Iⁿ`
[Sta, Tag 052P]. -/
theorem mem_iff (ha : a ∈ I) (y : Localization.Away a) :
    y ∈ affineBlowUpAlgebra I a ↔
      ∃ n : ℕ, ∃ x ∈ I ^ n, y * algebraMap R (Localization.Away a) a ^ n =
        algebraMap R (Localization.Away a) x := by
  constructor
  · intro hy
    induction hy using induction_on with
    | mem x hx =>
      exact ⟨1, x, by simpa using hx, by rw [pow_one, mul_assoc, mul_comm (invSelf a),
        mul_invSelf, mul_one]⟩
    | algebraMap r => exact ⟨0, r, by simp, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨n, x, hx, hxy⟩ := hy
      obtain ⟨m, x', hx', hx'z⟩ := hz
      refine ⟨n + m, x * a ^ m + x' * a ^ n, ?_, ?_⟩
      · refine add_mem ?_ ?_
        · rw [pow_add]; exact Ideal.mul_mem_mul hx (Ideal.pow_mem_pow ha m)
        · rw [pow_add, mul_comm (I ^ n)]; exact Ideal.mul_mem_mul hx' (Ideal.pow_mem_pow ha n)
      · rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hxy, ← hx'z, pow_add]; ring
    | mul y z _ _ hy hz =>
      obtain ⟨n, x, hx, hxy⟩ := hy
      obtain ⟨m, x', hx', hx'z⟩ := hz
      refine ⟨n + m, x * x', by rw [pow_add]; exact Ideal.mul_mem_mul hx hx', ?_⟩
      rw [map_mul, ← hxy, ← hx'z, pow_add]; ring
  · rintro ⟨n, x, hx, hxy⟩
    have : y = algebraMap R (Localization.Away a) x * invSelf a ^ n := by
      calc y = y * (algebraMap R (Localization.Away a) a * invSelf a) ^ n := by
            rw [mul_invSelf, one_pow, mul_one]
        _ = algebraMap R (Localization.Away a) x * invSelf a ^ n := by
            rw [mul_pow, ← mul_assoc, hxy]
    rw [this]
    exact mul_invSelf_pow_mem n hx

/-- `x/aⁿ = y/aᵐ` in `R_a` iff `aᵏ(aᵐx − aⁿy) = 0` in `R` for some `k` [Sta, Tag 052P]. -/
theorem algebraMap_mul_pow_eq_iff (x y : R) (n m : ℕ) :
    algebraMap R (Localization.Away a) x * algebraMap R (Localization.Away a) a ^ m =
        algebraMap R (Localization.Away a) y * algebraMap R (Localization.Away a) a ^ n ↔
      ∃ k : ℕ, a ^ k * (a ^ m * x - a ^ n * y) = 0 := by
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul,
    IsLocalization.eq_iff_exists (Submonoid.powers a)]
  constructor
  · rintro ⟨⟨c, k, rfl⟩, hc⟩
    refine ⟨k, ?_⟩
    rw [mul_sub, sub_eq_zero, mul_comm (a ^ m), mul_comm (a ^ n)]
    exact hc
  · rintro ⟨k, hk⟩
    refine ⟨⟨a ^ k, k, rfl⟩, ?_⟩
    rw [mul_sub, sub_eq_zero, mul_comm (a ^ m), mul_comm (a ^ n)] at hk
    exact hk

/- ### Basic properties -/

/-- `a` is a nonzerodivisor of `R[I/a]`, being a unit of `R_a ⊇ R[I/a]` [Sta, Tag 07Z3]. -/
theorem algebraMap_mem_nonZeroDivisors :
    algebraMap R (affineBlowUpAlgebra I a) a ∈ nonZeroDivisors (affineBlowUpAlgebra I a) := by
  have key : ∀ z : affineBlowUpAlgebra I a,
      z * algebraMap R (affineBlowUpAlgebra I a) a = 0 → z = 0 := fun z hz =>
    Subtype.ext ((algebraMap_isUnit (S := Localization.Away a) a).mul_left_eq_zero.mp
      (congrArg Subtype.val hz))
  exact mem_nonZeroDivisors_iff.mpr ⟨fun z hz => key z (by rw [mul_comm]; exact hz), key⟩

/-- `I·R[I/a] = a·R[I/a]` for `a ∈ I`, since `x = a·(x/a)` for `x ∈ I` [Sta, Tag 07Z3]. -/
theorem map_algebraMap_eq_span_singleton (ha : a ∈ I) :
    I.map (algebraMap R (affineBlowUpAlgebra I a)) =
      Ideal.span {algebraMap R (affineBlowUpAlgebra I a) a} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    refine ⟨frac hx, Subtype.ext ?_⟩
    change algebraMap R (Localization.Away a) x * invSelf a * algebraMap R (Localization.Away a) a
      = algebraMap R (Localization.Away a) x
    rw [mul_assoc, mul_comm (invSelf a), mul_invSelf, mul_one]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ ha

/-- `R[I/a]_a = R_a`: the ring `R_a` is the localization of its subring `R[I/a]` at `a`
[Sta, Tag 07Z3]. -/
theorem isLocalization_away :
    IsLocalization.Away (algebraMap R (affineBlowUpAlgebra I a) a) (Localization.Away a) := by
  refine IsLocalization.Away.mk _ (algebraMap_isUnit (S := Localization.Away a) a) ?_ ?_
  · intro s
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (S := Localization.Away a) a s
    exact ⟨n, algebraMap R (affineBlowUpAlgebra I a) p, hp⟩
  · intro x y h
    exact ⟨0, by rw [pow_zero, one_mul, one_mul]; exact Subtype.ext h⟩

/-- Two `R`-algebra maps out of `R[I/a]` agreeing on the generators `x/a` are equal. -/
theorem algHom_ext {A : Type v} [Semiring A] [Algebra R A] {φ ψ : affineBlowUpAlgebra I a →ₐ[R] A}
    (h : ∀ x (hx : x ∈ I), φ (frac hx) = ψ (frac hx)) : φ = ψ := by
  refine AlgHom.ext fun z => ?_
  obtain ⟨z, hz⟩ := z
  induction hz using induction_on with
  | mem x hx => exact h x hx
  | algebraMap r =>
    exact (φ.commutes r).trans (ψ.commutes r).symm
  | add y z hy hz ihy ihz =>
    change φ (⟨y, hy⟩ + ⟨z, hz⟩) = ψ (⟨y, hy⟩ + ⟨z, hz⟩)
    rw [map_add, map_add, ihy, ihz]
  | mul y z hy hz ihy ihz =>
    change φ (⟨y, hy⟩ * ⟨z, hz⟩) = ψ (⟨y, hy⟩ * ⟨z, hz⟩)
    rw [map_mul, map_mul, ihy, ihz]

/- ### The lifting lemma -/

section Lift

variable {S : Type v} [CommRing S] (β : R →+* S) {f : R}

/-- The map `R_f → S_{β(f)}` induced by `β` on localizations. -/
noncomputable def liftAux : Localization.Away f →+* Localization.Away (β f) :=
  IsLocalization.Away.map (Localization.Away f) (Localization.Away (β f)) β f

theorem liftAux_algebraMap (r : R) :
    liftAux β (algebraMap R (Localization.Away f) r) =
      algebraMap S (Localization.Away (β f)) (β r) := by
  unfold liftAux IsLocalization.Away.map
  exact IsLocalization.map_eq _ _

variable (hf : f ∈ I) (hβf : β f ∈ nonZeroDivisors S) (hI : I.map β = Ideal.span {β f})
include hf hI

/-- The restriction of `R_f → S_{β(f)}` to `R[I/f]` lands in the image of `S`: for `x ∈ Iⁿ`,
`β(x) ∈ (β(I)S)ⁿ = (β(f)ⁿ)`, so `β(x)/β(f)ⁿ` comes from `S`. -/
theorem liftAux_mem_range (z : affineBlowUpAlgebra I f) :
    liftAux β (z : Localization.Away f) ∈ (algebraMap S (Localization.Away (β f))).range := by
  obtain ⟨n, x, hx, hz⟩ := (mem_iff hf z).mp z.2
  have hx' : β x ∈ Ideal.span {β f ^ n} := by
    rw [← Ideal.span_singleton_pow, ← hI, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem β hx
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hx'
  refine ⟨s, ?_⟩
  have hu : IsUnit (algebraMap S (Localization.Away (β f)) (β f) ^ n) :=
    (algebraMap_isUnit (S := Localization.Away (β f)) (β f)).pow n
  apply hu.mul_left_injective
  calc algebraMap S (Localization.Away (β f)) s * algebraMap S (Localization.Away (β f)) (β f) ^ n
      = algebraMap S (Localization.Away (β f)) (β x) := by rw [← hs, map_mul, map_pow]
    _ = liftAux β (algebraMap R (Localization.Away f) x) := (liftAux_algebraMap β x).symm
    _ = liftAux β ((z : Localization.Away f) * algebraMap R (Localization.Away f) f ^ n) := by
        rw [hz]
    _ = liftAux β z * algebraMap S (Localization.Away (β f)) (β f) ^ n := by
        rw [map_mul, map_pow, liftAux_algebraMap]

omit hf hI
include hβf

theorem injective_algebraMap_away :
    Function.Injective (algebraMap S (Localization.Away (β f))) :=
  IsLocalization.injective (M := Submonoid.powers (β f)) (Localization.Away (β f))
    (Submonoid.powers_le.mpr hβf)

include hf hI

/-- The ring map `δ : R[I/f] → S` extending `β`, given by division by the nonzerodivisor `β(f)`
[Hau14, Theorem 4.18, proof (d)]. -/
noncomputable def lift : affineBlowUpAlgebra I f →+* S :=
  ((RingEquiv.ofBijective (algebraMap S (Localization.Away (β f))).rangeRestrict
    ⟨fun _ _ h => injective_algebraMap_away β hβf (congrArg Subtype.val h),
      (algebraMap S (Localization.Away (β f))).rangeRestrict_surjective⟩).symm : _ →+* S).comp
    (((liftAux β).comp (affineBlowUpAlgebra I f).val.toRingHom).codRestrict _
      (liftAux_mem_range β hf hI))

theorem algebraMap_lift (z : affineBlowUpAlgebra I f) :
    algebraMap S (Localization.Away (β f)) (lift β hf hβf hI z) = liftAux β z := by
  set e := RingEquiv.ofBijective (algebraMap S (Localization.Away (β f))).rangeRestrict
    ⟨fun _ _ h => injective_algebraMap_away β hβf (congrArg Subtype.val h),
      (algebraMap S (Localization.Away (β f))).rangeRestrict_surjective⟩
  have : algebraMap S (Localization.Away (β f)) (lift β hf hβf hI z) =
      (e (e.symm ⟨liftAux β z, liftAux_mem_range β hf hI z⟩) : Localization.Away (β f)) := rfl
  rw [this, RingEquiv.apply_symm_apply]

/-- The lift extends `β`. -/
theorem lift_comp_algebraMap :
    (lift β hf hβf hI).comp (algebraMap R (affineBlowUpAlgebra I f)) = β := by
  refine RingHom.ext fun r => injective_algebraMap_away β hβf ?_
  rw [RingHom.comp_apply, algebraMap_lift]
  exact liftAux_algebraMap β r

omit hf hβf hI

/-- Every ring map `δ : R[I/f] → S` extending `β` satisfies `δ(z)·β(f)ⁿ = β(x)` whenever
`z·fⁿ = x`; this is Hauser's formula `δ(hₗ/fˡ) = aₗ` with `β(hₗ) = aₗ β(f)ˡ`
[Hau14, Theorem 4.18, proof (d)]. -/
theorem mul_pow_of_comp_eq (δ : affineBlowUpAlgebra I f →+* S)
    (hδ : δ.comp (algebraMap R (affineBlowUpAlgebra I f)) = β) (z : affineBlowUpAlgebra I f)
    (x : R) (n : ℕ)
    (hz : (z : Localization.Away f) * algebraMap R (Localization.Away f) f ^ n =
      algebraMap R (Localization.Away f) x) :
    δ z * β f ^ n = β x := by
  have hz' : z * algebraMap R (affineBlowUpAlgebra I f) f ^ n =
      algebraMap R (affineBlowUpAlgebra I f) x := Subtype.ext hz
  rw [← hδ, RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul, hz']

include hf hβf hI

/-- A ring map `R[I/f] → S` extending `β` is the lift: `δ` is unique with this property
[Hau14, Theorem 4.18, proof (d)]. -/
theorem lift_unique (δ : affineBlowUpAlgebra I f →+* S)
    (hδ : δ.comp (algebraMap R (affineBlowUpAlgebra I f)) = β) : δ = lift β hf hβf hI := by
  refine RingHom.ext fun z => ?_
  obtain ⟨n, x, hx, hz⟩ := (mem_iff hf z).mp z.2
  have h₁ := mul_pow_of_comp_eq β δ hδ z x n hz
  have h₂ := mul_pow_of_comp_eq β (lift β hf hβf hI) (lift_comp_algebraMap β hf hβf hI) z x n hz
  exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem hβf n)).mp (h₁.trans h₂.symm)

end Lift

end affineBlowUpAlgebra

end AlgebraicGeometry

end HironakaSchemeBlowUpAffineAlgebra

section HironakaSchemeBlowUpReesChartRing

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
/-
# The chart rings of the affine blow-up: `(R̃_{at})₀ ≅ R[I/a]`

For `g ∈ I`, the degree-zero elements of the localized Rees algebra `R̃_g` form the ring
`R[I g⁻¹]` of fractions `f/gˡ` with `f ∈ Iˡ` [Hau14, Definition 4.16], and the affine chart
`D₊(a t)` of `Proj` of the Rees algebra is the spectrum of the affine blow-up algebra `R[I/a]`
[Sta, Tag 0804].  This file proves the ring isomorphism behind these statements, between
Mathlib's degree-zero homogeneous localization `HomogeneousLocalization.Away (grading I) (a t)`
of the graded Rees algebra and the affine blow-up algebra `affineBlowUpAlgebra I a ⊆ R_a`.

## The construction

Evaluation at `1/a` is the `R`-algebra map `reesAlgebra I → R_a`, `∑ pₙ tⁿ ↦ ∑ pₙ/aⁿ`
(`reesAlgebra.evalInv`, Mathlib's `Polynomial.aeval` at `IsLocalization.Away.invSelf a`).  It
sends `a t` to `a · (1/a) = 1`, so it extends to the localization `(reesAlgebra I)_{at}`
(`reesAlgebra.awayLift`, by `IsLocalization.Away.lift`) and restricts along `val` to the
degree-zero part (`reesAlgebra.chartHom`).  On the fraction `x tⁿ/(at)ⁿ` it gives `x/aⁿ`
(`reesAlgebra.chartHom_mk_eq_awayFrac`, by the normal form of the grading), so its image lies in
`R[I/a]` and, by `mem_affineBlowUpAlgebra_iff`, is all of it.  Injectivity: if `x/aⁿ = 0` in
`R_a` then `aᵏx = 0` for some `k`, so `(at)ᵏ · x tⁿ = aᵏx · tⁿ⁺ᵏ = 0` and the fraction
`x tⁿ/(at)ⁿ` is already `0` in the localization of the Rees algebra.  The result is
`reesAlgebra.chartRingEquiv a : Away (grading I) (a t) ≃+* affineBlowUpAlgebra I a`, compatible
with the constants: `R → grading I 0 → Away → R[I/a]` is `algebraMap R R[I/a]`
(`reesAlgebra.chartRingEquiv_fromZeroRingHom`).  The ring isomorphism and the constant-map
compatibility are the two halves of "isomorphism of `R`-algebras": Mathlib puts no `R`-algebra
structure on `HomogeneousLocalization`, only one over `grading I 0`, so the ring equivalence is
built first and the compatibility with the constants proved separately.

## Boundary cases

No hypothesis on `a` beyond `a ∈ I` (carried by `a : I`).  For `a` nilpotent both rings are
zero rings and the isomorphism is between singletons; for `a = 1 ∈ I = R` it is
`(R[t]_t)₀ ≅ R`.
-/

open AlgebraicGeometry

open Polynomial HomogeneousLocalization

universe u

variable {R : Type u} [CommRing R] (I : Ideal R)

section EvalInv

/-- Evaluation of the Rees algebra at `1/a`: the `R`-algebra map `reesAlgebra I → R_a`,
`∑ pₙ tⁿ ↦ ∑ pₙ/aⁿ`. -/
noncomputable def reesAlgebra.evalInv (a : R) : reesAlgebra I →ₐ[R] Localization.Away a :=
  (Polynomial.aeval (IsLocalization.Away.invSelf a : Localization.Away a)).comp
    (Subalgebra.val (reesAlgebra I))

variable {I}

theorem reesAlgebra.evalInv_apply (a : R) (p : reesAlgebra I) :
    reesAlgebra.evalInv I a p =
      Polynomial.aeval (IsLocalization.Away.invSelf a : Localization.Away a) (p : R[X]) :=
  rfl

/-- Evaluation at `1/a` sends the monomial `c tⁿ` to `c/aⁿ`. -/
theorem reesAlgebra.evalInv_of_coe_eq_monomial {a : R} {n : ℕ} {c : R} {p : reesAlgebra I}
    (hp : (p : R[X]) = monomial n c) : reesAlgebra.evalInv I a p = awayFrac a n c := by
  rw [reesAlgebra.evalInv_apply, hp, aeval_monomial]
  unfold awayFrac
  rw [Localization.mk_eq_mk'_apply, IsLocalization.eq_mk'_iff_mul_eq]
  change algebraMap R (Localization.Away a) c * IsLocalization.Away.invSelf a ^ n *
    algebraMap R (Localization.Away a) (a ^ n) = algebraMap R (Localization.Away a) c
  rw [map_pow, mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf a),
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

/-- Evaluation at `1/a` sends the degree-one element `a t` to `1`. -/
theorem reesAlgebra.evalInv_degreeOne (a : I) :
    reesAlgebra.evalInv I a (reesAlgebra.degreeOne I a) = 1 := by
  rw [reesAlgebra.evalInv_of_coe_eq_monomial (reesAlgebra.coe_degreeOne a), awayFrac_one]
  exact Localization.mk_self ⟨(a : R), Submonoid.mem_powers _⟩

end EvalInv

section ChartHom

variable {I}

/-- The ring map `(reesAlgebra I)_{at} → R_a` extending evaluation at `1/a`, which sends the
unit `at` to `1`. -/
noncomputable def reesAlgebra.awayLift (a : I) :
    Localization.Away (reesAlgebra.degreeOne I a) →+* Localization.Away (a : R) :=
  IsLocalization.Away.lift (reesAlgebra.degreeOne I a) (g := (reesAlgebra.evalInv I a).toRingHom)
    (by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, reesAlgebra.evalInv_degreeOne]
      exact isUnit_one)

theorem reesAlgebra.awayLift_algebraMap (a : I) (p : reesAlgebra I) :
    reesAlgebra.awayLift a
        (algebraMap (reesAlgebra I) (Localization.Away (reesAlgebra.degreeOne I a)) p) =
      reesAlgebra.evalInv I a p :=
  IsLocalization.Away.lift_eq _ _ p

/-- The chart map: the ring map from the degree-zero part `(R̃_{at})₀` to `R_a`,
`x tⁿ/(at)ⁿ ↦ x/aⁿ` (`reesAlgebra.chartHom_mk_eq_awayFrac`). -/
noncomputable def reesAlgebra.chartHom (a : I) :
    Away (reesAlgebra.grading I) (reesAlgebra.degreeOne I a) →+* Localization.Away (a : R) :=
  (reesAlgebra.awayLift a).comp
    (algebraMap (Away (reesAlgebra.grading I) (reesAlgebra.degreeOne I a))
      (Localization.Away (reesAlgebra.degreeOne I a)))

/-- Membership in the `n`-th piece written with the degree `n • 1` of `Away.mk`. -/
theorem reesAlgebra.mem_grading_smul_one_iff {n : ℕ} {p : reesAlgebra I} :
    p ∈ reesAlgebra.grading I (n • 1) ↔ p ∈ reesAlgebra.grading I n := by
  rw [smul_eq_mul, mul_one]

theorem reesAlgebra.chartHom_mk (a : I) (n : ℕ) (x : reesAlgebra I)
    (hx : x ∈ reesAlgebra.grading I (n • 1)) :
    reesAlgebra.chartHom a (Away.mk _ (reesAlgebra.degreeOne_mem a) n x hx) =
      reesAlgebra.evalInv I a x := by
  simp only [reesAlgebra.chartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk]
  rw [Localization.mk_eq_mk'_apply]
  unfold reesAlgebra.awayLift IsLocalization.Away.lift
  rw [IsLocalization.lift_mk'_spec]
  simp [map_pow, reesAlgebra.evalInv_degreeOne]

/-- The chart map sends `x tⁿ/(at)ⁿ` to `x/aⁿ`. -/
theorem reesAlgebra.chartHom_mk_eq_awayFrac (a : I) (n : ℕ) (x : reesAlgebra I)
    (hx : x ∈ reesAlgebra.grading I (n • 1)) :
    reesAlgebra.chartHom a (Away.mk _ (reesAlgebra.degreeOne_mem a) n x hx) =
      awayFrac (a : R) n ((x : R[X]).coeff n) := by
  rw [reesAlgebra.chartHom_mk]
  exact reesAlgebra.evalInv_of_coe_eq_monomial
    (reesAlgebra.eq_monomial_of_mem_grading (reesAlgebra.mem_grading_smul_one_iff.mp hx)).1

/-- The image of the chart map lies in `R[I/a]` (the normal form of the grading and
`Away.mk_surjective`). -/
theorem reesAlgebra.chartHom_mem (a : I)
    (z : Away (reesAlgebra.grading I) (reesAlgebra.degreeOne I a)) :
    reesAlgebra.chartHom a z ∈ affineBlowUpAlgebra I a := by
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective _ (reesAlgebra.degreeOne_mem a) z
  rw [reesAlgebra.chartHom_mk_eq_awayFrac]
  exact awayFrac_mem_affineBlowUpAlgebra n
    (reesAlgebra.eq_monomial_of_mem_grading (reesAlgebra.mem_grading_smul_one_iff.mp hx)).2

/-- Injectivity of the chart map: if `x/aⁿ = 0` in `R_a` then `aᵏx = 0` for some `k`, so `(at)ᵏ`
kills `x tⁿ` and the fraction vanishes in `(R̃_{at})₀`. -/
theorem reesAlgebra.chartHom_injective (a : I) : Function.Injective (reesAlgebra.chartHom a) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective _ (reesAlgebra.degreeOne_mem a) z
  have hx' := reesAlgebra.eq_monomial_of_mem_grading (reesAlgebra.mem_grading_smul_one_iff.mp hx)
  rw [reesAlgebra.chartHom_mk_eq_awayFrac] at hz
  unfold awayFrac at hz
  rw [Localization.mk_eq_mk'_apply, IsLocalization.mk'_eq_zero_iff] at hz
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := hz
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, val_zero, Localization.mk_eq_mk'_apply, IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨reesAlgebra.degreeOne I a ^ k, k, rfl⟩, Subtype.ext ?_⟩
  change ((reesAlgebra.degreeOne I a ^ k * x : reesAlgebra I) : R[X]) = 0
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, reesAlgebra.coe_degreeOne, monomial_pow, hx'.1,
    monomial_mul_monomial, hk, monomial_zero_right]

/-- **The chart ring isomorphism** `(R̃_{at})₀ ≃+* R[I/a]`, `x tⁿ/(at)ⁿ ↦ x/aⁿ`
[Hau14, Definition 4.16]; [Sta, Tags 0804 and 052P]. -/
noncomputable def reesAlgebra.chartRingEquiv (a : I) :
    Away (reesAlgebra.grading I) (reesAlgebra.degreeOne I a) ≃+* affineBlowUpAlgebra I a :=
  RingEquiv.ofBijective
    ((reesAlgebra.chartHom a).codRestrict (affineBlowUpAlgebra I a) (reesAlgebra.chartHom_mem a))
    ⟨fun z w h => reesAlgebra.chartHom_injective a (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨n, x, hx, rfl⟩ := (mem_affineBlowUpAlgebra_iff a.2).mp hy
      refine ⟨Away.mk _ (reesAlgebra.degreeOne_mem a) n
        ⟨monomial n x, reesAlgebra.monomial_mem.mpr hx⟩
        (reesAlgebra.mem_grading_smul_one_iff.mpr (reesAlgebra.mem_grading_of_coe_eq_monomial rfl)),
        Subtype.ext ?_⟩
      change reesAlgebra.chartHom a _ = awayFrac (a : R) n x
      rw [reesAlgebra.chartHom_mk_eq_awayFrac]
      congr 1
      exact coeff_monomial_same n x⟩

@[simp]
theorem reesAlgebra.coe_chartRingEquiv_mk (a : I) (n : ℕ) (x : reesAlgebra I)
    (hx : x ∈ reesAlgebra.grading I (n • 1)) :
    (reesAlgebra.chartRingEquiv a (Away.mk _ (reesAlgebra.degreeOne_mem a) n x hx) :
      Localization.Away (a : R)) = awayFrac (a : R) n ((x : R[X]).coeff n) :=
  reesAlgebra.chartHom_mk_eq_awayFrac a n x hx

theorem reesAlgebra.coe_chartRingEquiv_apply (a : I)
    (z : Away (reesAlgebra.grading I) (reesAlgebra.degreeOne I a)) :
    (reesAlgebra.chartRingEquiv a z : Localization.Away (a : R)) = reesAlgebra.chartHom a z :=
  rfl

/-- The `val` of a constant of degree zero in the homogeneous localization is the constant. -/
theorem reesAlgebra.val_fromZeroRingHom (x : Submonoid (reesAlgebra I))
    (f : reesAlgebra.grading I 0) :
    (fromZeroRingHom (reesAlgebra.grading I) x f).val =
      algebraMap (reesAlgebra I) (Localization x) (f : reesAlgebra I) := by
  rw [← Localization.mk_one_eq_algebraMap]
  rfl

/-- Compatibility with the constants: `R → grading I 0 → (R̃_{at})₀ → R_a` is `algebraMap R R_a`;
with `reesAlgebra.chartRingEquiv` this is the statement that the chart ring isomorphism is one of
`R`-algebras. -/
theorem reesAlgebra.chartHom_fromZeroRingHom (a : I) (r : R) :
    reesAlgebra.chartHom a
        (fromZeroRingHom (reesAlgebra.grading I) _ ((reesAlgebra.gradingZeroEquiv I).symm r)) =
      algebraMap R (Localization.Away (a : R)) r := by
  simp only [reesAlgebra.chartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    reesAlgebra.val_fromZeroRingHom, reesAlgebra.awayLift_algebraMap]
  change reesAlgebra.evalInv I a (algebraMap R (reesAlgebra I) r) = _
  exact (reesAlgebra.evalInv I a).commutes r

theorem reesAlgebra.chartRingEquiv_fromZeroRingHom (a : I) (r : R) :
    reesAlgebra.chartRingEquiv a
        (fromZeroRingHom (reesAlgebra.grading I) _ ((reesAlgebra.gradingZeroEquiv I).symm r)) =
      algebraMap R (affineBlowUpAlgebra I a) r :=
  Subtype.ext
    ((reesAlgebra.chartHom_fromZeroRingHom a r).trans (Subalgebra.coe_algebraMap _ r).symm)

end ChartHom

end HironakaSchemeBlowUpReesChartRing

section HironakaSchemeBlowUpAffineBlowUpChart

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
/-
# The charts of the affine blow-up

The affine blow-up `Proj Rees(I)` of `Spec R` along `I` is covered by the affine charts
`Spec R[I/a]`, `a ∈ I`, where `R[I/a] ⊆ R_a` is the subring of fractions `x/aⁿ` with `x ∈ Iⁿ`; for
generators `g₁, …, g_k` of `I` the charts of the `gᵢ` suffice, and over the base the chart of `a`
is `Spec` of the inclusion `R → R[I/a]` [Hau14, Theorem 4.19]; [Sta, Tag 0804].

* `affineBlowUp.chart I a : Spec R[I/a] ⟶ affineBlowUp I`: Mathlib's open immersion `Proj.awayι`
  of the chart `D₊(a t)` composed with `Spec` of the chart ring isomorphism `(Rees(I)_{at})₀ ≅
  R[I/a]` of `Hironaka.Scheme.BlowUp.Rees.ChartRing`.  It is an open immersion with image the basic
  open `D₊(a t)` of `Proj`.
* `affineBlowUp.affineOpenCover I`: the charts for `a ∈ I` cover, from Mathlib's
  `Proj.affineOpenCoverOfIrrelevantLESpan` and the fact that the irrelevant ideal is generated in
  degree one (`reesAlgebra.irrelevant_le_span_degreeOne`); `affineBlowUp.affineOpenCoverOfSpan s
  hs`: the charts of any generating set `s` of `I` cover (Hauser's `g₁, …, g_k`), with the empty
  family for `I = 0`, whence `affineBlowUp ⊥` is empty.
* `affineBlowUp.chart_π`: over the base the chart is `Spec (R → R[I/a])`, by
  `Proj.awayι_toSpecZero` and the constant-map compatibility of the chart ring isomorphism.
* `affineBlowUp.chart_preimage_chart`: inside the chart of `a`, the chart of `b` is the basic
  open `D(b/a) ⊆ Spec R[I/a]` — the identity `D₊(at) ∩ D₊(bt) = D₊(at · bt)` of `Proj`
  (Mathlib's `Proj.awayι_preimage_basicOpen`) transported along the chart ring isomorphism, under
  which Mathlib's localization element `bt/at` is `b/a`. This is the gluing of the charts along
  `R_{g_j}, R_{g_l} ⊆ R_{g_j g_l}` of [Hau14, Definition 4.13].

The underlying scheme is Mathlib's `Proj`; every statement here is a statement about `Proj` and
its `awayι` charts read through the ring isomorphism of `Hironaka.Scheme.BlowUp.Rees.ChartRing`.
-/

namespace AlgebraicGeometry

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Polynomial

universe u

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The chart ring isomorphism `(Rees(I)_{at})₀ ≅ R[I/a]` (`reesAlgebra.chartRingEquiv`) as an
isomorphism of `CommRingCat`. -/
noncomputable def _root_.reesAlgebra.chartIso (a : I) :
    CommRingCat.of (Away (reesAlgebra.grading I) (reesAlgebra.degreeOne I a)) ≅
      CommRingCat.of (affineBlowUpAlgebra I a) :=
  (reesAlgebra.chartRingEquiv a).toCommRingCatIso

/-- **The chart** of `a ∈ I` [Hau14, Theorem 4.19]; [Sta, Tag 0804]: the open immersion
`Spec R[I/a] ⟶ affineBlowUp I` — Mathlib's chart `Proj.awayι` of `D₊(a t)` composed with `Spec`
of the chart ring isomorphism. -/
noncomputable def affineBlowUp.chart (a : I) :
    Spec (.of (affineBlowUpAlgebra I a)) ⟶ affineBlowUp I :=
  Spec.map (reesAlgebra.chartIso I a).hom ≫
    Proj.awayι (reesAlgebra.grading I) (reesAlgebra.degreeOne I a) (reesAlgebra.degreeOne_mem a)
      one_pos

/-- The charts are open immersions. -/
instance affineBlowUp.isOpenImmersion_chart (a : I) : IsOpenImmersion (affineBlowUp.chart I a) :=
  inferInstanceAs (IsOpenImmersion (Spec.map _ ≫ Proj.awayι _ _ _ _))

/-- The image of the chart of `a` is the basic open `D₊(a t)` of `Proj`. -/
theorem affineBlowUp.opensRange_chart (a : I) :
    (affineBlowUp.chart I a).opensRange =
      Proj.basicOpen (reesAlgebra.grading I) (reesAlgebra.degreeOne I a) := by
  unfold affineBlowUp.chart
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

/-- Every point of the affine blow-up lies in the chart of some `a ∈ I`: the `D₊(a t)` cover
`Proj` because the `a t` generate the irrelevant ideal (`reesAlgebra.irrelevant_le_span_degreeOne`;
Mathlib's `Proj.iSup_basicOpen_eq_top`). -/
theorem affineBlowUp.exists_mem_opensRange_chart (x : affineBlowUp I) :
    ∃ a : I, x ∈ (affineBlowUp.chart I a).opensRange := by
  have h := Proj.iSup_basicOpen_eq_top (reesAlgebra.grading I) (reesAlgebra.degreeOne I)
    (reesAlgebra.irrelevant_le_span_degreeOne I)
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp (h ▸ TopologicalSpace.Opens.mem_top x)
  exact ⟨a, (affineBlowUp.opensRange_chart I a).symm ▸ ha⟩

/-- **The chart cover**: the charts `Spec R[I/a]`, `a ∈ I`, form an affine open cover of the
affine blow-up [Sta, Tag 0804]. -/
noncomputable def affineBlowUp.affineOpenCover : (affineBlowUp I).AffineOpenCover where
  I₀ := I
  X a := .of (affineBlowUpAlgebra I a)
  f a := affineBlowUp.chart I a
  idx x := (affineBlowUp.exists_mem_opensRange_chart I x).choose
  covers x := (affineBlowUp.exists_mem_opensRange_chart I x).choose_spec

/-- The charts cover. -/
theorem affineBlowUp.iSup_opensRange_chart :
    ⨆ a : I, (affineBlowUp.chart I a).opensRange = ⊤ :=
  eq_top_iff.mpr fun x _ =>
    TopologicalSpace.Opens.mem_iSup.mpr (affineBlowUp.exists_mem_opensRange_chart I x)

section GeneratingSet

variable (s : Set R) (hs : Ideal.span s = I)

/-- Every point lies in the chart of some element of a generating set `s` of `I` (Hauser's
charts of the generators `g₁, …, g_k` [Hau14, Theorem 4.19]). -/
theorem affineBlowUp.exists_mem_opensRange_chart_of_span_eq (x : affineBlowUp I) :
    ∃ y : s, x ∈ (affineBlowUp.chart I ⟨y, hs ▸ Ideal.subset_span y.2⟩).opensRange := by
  have h := Proj.iSup_basicOpen_eq_top (reesAlgebra.grading I)
    (fun y : s => reesAlgebra.degreeOne I ⟨y, hs ▸ Ideal.subset_span y.2⟩)
    (reesAlgebra.irrelevant_le_span_degreeOne_of_span_eq I s hs)
  obtain ⟨y, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp (h ▸ TopologicalSpace.Opens.mem_top x)
  exact ⟨y, (affineBlowUp.opensRange_chart I _).symm ▸ hy⟩

/-- The charts of a generating set `s` of `I` form an affine open cover; for `I = 0` the empty
family is allowed. -/
noncomputable def affineBlowUp.affineOpenCoverOfSpan : (affineBlowUp I).AffineOpenCover where
  I₀ := s
  X y := .of (affineBlowUpAlgebra I y)
  f y := affineBlowUp.chart I ⟨y, hs ▸ Ideal.subset_span y.2⟩
  idx x := (affineBlowUp.exists_mem_opensRange_chart_of_span_eq I s hs x).choose
  covers x := (affineBlowUp.exists_mem_opensRange_chart_of_span_eq I s hs x).choose_spec

/-- The charts of a generating set cover. -/
theorem affineBlowUp.iSup_opensRange_chart_of_span_eq :
    ⨆ y : s, (affineBlowUp.chart I ⟨y, hs ▸ Ideal.subset_span y.2⟩).opensRange = ⊤ :=
  eq_top_iff.mpr fun x _ =>
    TopologicalSpace.Opens.mem_iSup.mpr
      (affineBlowUp.exists_mem_opensRange_chart_of_span_eq I s hs x)

end GeneratingSet

/-- The affine blow-up along `I = 0` is empty — the empty generating set gives the empty cover.
Blowing up the zero ideal gives the empty scheme [Sta, Tag 02OS]; the Rees algebra of the zero
ideal is `R` in degree zero alone [Hau14, Definition 4.6]. -/
theorem affineBlowUp.isEmpty_bot : IsEmpty (affineBlowUp (⊥ : Ideal R)) :=
  ⟨fun x => (affineBlowUp.exists_mem_opensRange_chart_of_span_eq (⊥ : Ideal R) ∅
    Ideal.span_empty x).choose.2.elim⟩

/-- **Over the base, the chart of `a` is `Spec` of `R → R[I/a]`** — Hauser's chart expression of
the blow-up map [Hau14, Theorem 4.19] — by `Proj.awayι_toSpecZero` and the constant-map
compatibility of the chart ring isomorphism (`reesAlgebra.chartRingEquiv_fromZeroRingHom`). -/
theorem affineBlowUp.chart_π (a : I) :
    affineBlowUp.chart I a ≫ affineBlowUp.π I =
      Spec.map (CommRingCat.ofHom (algebraMap R (affineBlowUpAlgebra I a))) := by
  unfold affineBlowUp.chart affineBlowUp.π
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    RingEquiv.toCommRingCatIso_hom, reesAlgebra.chartIso, RingEquiv.coe_toRingHom]
  exact reesAlgebra.chartRingEquiv_fromZeroRingHom a r

/-- The fraction `b/a`, `a, b ∈ I`, as an element of `R[I/a]`. -/
noncomputable def affineBlowUpAlgebra.ratio (a b : I) : affineBlowUpAlgebra I a :=
  ⟨awayFrac (a : R) 1 (b : R), awayFrac_mem_affineBlowUpAlgebra 1 (by simp)⟩

/-- Mathlib's localization element `bt/at` of `(R̃_{at})₀` corresponds to `b/a ∈ R[I/a]`. -/
theorem _root_.reesAlgebra.chartRingEquiv_isLocalizationElem (a b : I) :
    reesAlgebra.chartRingEquiv a
        (Away.isLocalizationElem (reesAlgebra.degreeOne_mem a) (reesAlgebra.degreeOne_mem b)) =
      affineBlowUpAlgebra.ratio I a b := by
  refine Subtype.ext ?_
  change (reesAlgebra.chartRingEquiv a (Away.mk _ (reesAlgebra.degreeOne_mem a) 1
    (reesAlgebra.degreeOne I b ^ 1) _) : Localization.Away (a : R)) = awayFrac (a : R) 1 (b : R)
  rw [reesAlgebra.coe_chartRingEquiv_mk]
  congr 1
  rw [pow_one, reesAlgebra.coe_degreeOne, coeff_monomial_same]

/-- **Chart overlaps**: inside the chart of `a`, the chart of `b` is the basic open
`D(b/a) ⊆ Spec R[I/a]` — the identity `D₊(f) ∩ D₊(g) = D₊(fg)` of `Proj` for `f = at`, `g = bt`;
this is how the charts are glued in [Hau14, Definition 4.13]. -/
theorem affineBlowUp.chart_preimage_chart (a b : I) :
    affineBlowUp.chart I a ⁻¹ᵁ (affineBlowUp.chart I b).opensRange =
      PrimeSpectrum.basicOpen (affineBlowUpAlgebra.ratio I a b) := by
  rw [affineBlowUp.opensRange_chart]
  unfold affineBlowUp.chart
  rw [Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (reesAlgebra.degreeOne_mem a) one_pos
      (reesAlgebra.degreeOne_mem b) one_pos,
    SpecMap_preimage_basicOpen, ← reesAlgebra.chartRingEquiv_isLocalizationElem]
  rfl

end AlgebraicGeometry

end HironakaSchemeBlowUpAffineBlowUpChart
