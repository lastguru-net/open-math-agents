/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Finite scalar extension of the formal ambient ring. The coefficient
decomposition by a finite basis is from resolutionorg/singularity,
commit 3c7e33e5a727e311d688db5f81cd597d1ace4754,
Singularity/Algebra/PowerSeriesBaseChange. -/

noncomputable section
namespace Resolution.Lipman
open MvPowerSeries
open scoped TensorProduct

section BaseChange

variable {σ L K ι : Type*} [CommRing L] [CommRing K] [Algebra L K] [Fintype ι]

theorem smul_mvPowerSeries_def (a : MvPowerSeries σ L) (f : MvPowerSeries σ K) :
    a • f = map (algebraMap L K) a * f := by
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply'']

/-- The coordinate of a power series over `K` along the `i`-th element of a basis of `K` over `L`, taken coefficient by coefficient. -/
noncomputable def basisCoordSeries (b : Module.Basis ι L K) (i : ι) (f : MvPowerSeries σ K) :
    MvPowerSeries σ L :=
  fun m => b.repr (coeff m f) i

omit [Fintype ι] in
theorem coeff_basisCoordSeries (b : Module.Basis ι L K) (i : ι) (f : MvPowerSeries σ K)
    (m : σ →₀ ℕ) : coeff m (basisCoordSeries b i f) = b.repr (coeff m f) i := rfl

/-- The power series over `K` with the coordinates `g i` along a basis of `K` over `L`. -/
noncomputable def basisSumSeries (b : Module.Basis ι L K) (g : ι → MvPowerSeries σ L) :
    MvPowerSeries σ K :=
  fun m => ∑ i, coeff m (g i) • b i

theorem coeff_basisSumSeries (b : Module.Basis ι L K) (g : ι → MvPowerSeries σ L)
    (m : σ →₀ ℕ) : coeff m (basisSumSeries b g) = ∑ i, coeff m (g i) • b i := rfl

/-- A basis of `K` over `L` gives a linear isomorphism of `K[[x]]` with `L[[x]]^ι`. -/
noncomputable def basisSeriesEquiv (b : Module.Basis ι L K) :
    MvPowerSeries σ K ≃ₗ[MvPowerSeries σ L] (ι → MvPowerSeries σ L) where
  toFun f i := basisCoordSeries b i f
  map_add' f g := by
    funext i
    ext m
    simp [coeff_basisCoordSeries]
  map_smul' a f := by
    classical
    funext i
    ext m
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, coeff_basisCoordSeries,
      smul_mvPowerSeries_def, coeff_mul, coeff_map, map_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  invFun g := basisSumSeries b g
  left_inv f := by
    ext m
    rw [coeff_basisSumSeries]
    simp only [coeff_basisCoordSeries]
    exact b.sum_repr (coeff m f)
  right_inv g := by
    funext i
    ext m
    rw [coeff_basisCoordSeries, coeff_basisSumSeries, b.repr_sum_self]

end BaseChange

/-- Extending the coefficients of multivariate formal power series by a
finite field extension is tensor product with that field. On pure tensors
the equivalence multiplies the coefficientwise image by the constant. -/
theorem finite_power_series_base_change (σ k K : Type*) [Field k] [Field K]
    [Algebra k K] [FiniteDimensional k K] :
    let P := MvPowerSeries σ k
    ∃ E : (P ⊗[k] K) ≃ₐ[P] MvPowerSeries σ K,
      ∀ (f : P) (c : K), E (f ⊗ₜ[k] c) = MvPowerSeries.map (algebraMap k K) f * C c := by
  classical
  let P := MvPowerSeries σ k
  let S := MvPowerSeries σ K
  let T := P ⊗[k] K
  let : IsScalarTower k P S := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap k (MvPowerSeries σ K) a = MvPowerSeries.map (algebraMap k K) (C a)
    rw [MvPowerSeries.algebraMap_apply,map_C]
  let e : T →ₐ[P] S := Algebra.TensorProduct.lift (Algebra.ofId P S) (IsScalarTower.toAlgHom k K S)
    (fun _ _ => Commute.all _ _)
  have pure (f : P) (c : K) : e (f ⊗ₜ[k] c) = MvPowerSeries.map (algebraMap k K) f * C c := rfl
  let b := Module.finBasis k K
  let B := b.baseChange P
  let L := basisSeriesEquiv (σ := σ) b
  have cmp : L.toLinearMap.comp e.toLinearMap = B.equivFun.toLinearMap := by
    apply B.ext
    intro i
    ext j m
    change coeff m (L (e (B i)) j) = coeff m (B.equivFun (B i) j)
    rw [B.equivFun_self,show B i = 1 ⊗ₜ[k] b i from b.baseChange_apply P i,pure,map_one,one_mul]
    change b.repr (coeff m (C (b i) : S)) j = _
    by_cases hm : m = 0 <;> by_cases hij : i = j <;> simp [hm, hij, coeff_C, coeff_one]
  have eq : e.toLinearMap = (B.equivFun.trans L.symm).toLinearMap := by
    apply LinearMap.ext
    intro x
    apply L.injective
    exact (LinearMap.congr_fun cmp x).trans (L.apply_symm_apply _).symm
  have bij : Function.Bijective e := by
    change Function.Bijective e.toLinearMap
    rw [eq]
    exact (B.equivFun.trans L.symm).bijective
  exact ⟨AlgEquiv.ofBijective e bij,pure⟩

/-- Under a finite extension of the coefficient field, taking the quotient by
a formal hypersurface equation commutes with scalar extension. -/
theorem finite_hypersurface_base_change {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] [FiniteDimensional k K] (F : MvPowerSeries σ k) :
    let I := Ideal.span {F}
    let J := Ideal.span {MvPowerSeries.map (algebraMap k K) F}
    ∃ E : ((MvPowerSeries σ k ⧸ I) ⊗[k] K) ≃+* (MvPowerSeries σ K ⧸ J),
      ∀ (f : MvPowerSeries σ k) (c : K), E (Ideal.Quotient.mk I f ⊗ₜ[k] c) =
        Ideal.Quotient.mk J (MvPowerSeries.map (algebraMap k K) f * C c) := by
  let P := MvPowerSeries σ k
  let I := Ideal.span {F}
  let J := Ideal.span {MvPowerSeries.map (algebraMap k K) F}
  obtain ⟨e, he⟩ := finite_power_series_base_change σ k K
  let h := Algebra.TensorProduct.quotientTensorEquiv (R := k) k K P I
  have H : J = (I.map (algebraMap P (P ⊗[k] K))).map e.toRingEquiv.toRingHom := by
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
    change J = Ideal.span {e (F ⊗ₜ[k] 1)}
    rw [he, map_one, mul_one]
  let g := Ideal.quotientEquiv _ _ e.toRingEquiv H
  refine ⟨h.toRingEquiv.trans g, ?_⟩
  intro f c
  change Ideal.Quotient.mk J (e (f ⊗ₜ[k] c)) = _
  rw [he]

end Resolution.Lipman
