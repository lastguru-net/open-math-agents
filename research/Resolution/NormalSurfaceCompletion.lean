import research.Resolution.PuncturedNormality
import research.Resolution.LipmanSurfaceBound
import research.Resolution.NoetherianCompletion
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.TensorProduct.Quotient

/-! A normal algebraic surface has depth two after completion. Thus normality
of its completion only has to be proved on the punctured spectrum. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
open scoped nonZeroDivisors TensorProduct
universe u

private theorem regular_pair_of_normal_surface (A : Type u) [CommRing A] [IsLocalRing A]
    [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] (dim : ringKrullDim A = 2) :
    ∃ x ∈ maximalIdeal A, ∃ y ∈ maximalIdeal A, x ∈ A⁰ ∧ IsSMulRegular (A ⧸ Ideal.span {x}) y := by
  have ne : maximalIdeal A ≠ ⊥ := fun h =>
    (by decide : (0 : WithBot ℕ∞) ≠ 2) ((ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr h)).symm.trans dim)
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let Q := A ⧸ Ideal.span {x}
  let S := associatedPrimes A Q
  have avoid : ¬ (maximalIdeal A : Set A) ⊆ ⋃ P ∈ S, (P : Set A) := by
    intro inc
    obtain ⟨P,mem,le⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite A Q) (f := id) 0 0
      (fun P h _ _ => h.isPrime)).mp inc
    have eq : P = maximalIdeal A := le_antisymm (IsLocalRing.le_maximalIdeal mem.isPrime.ne_top) le
    have height := height_one_of_associated_principal nx mem
    rw [eq] at height
    have two := (maximalIdeal_height_eq_ringKrullDim (R := A)).trans dim
    rw [height] at two
    exact (by decide : (1 : WithBot ℕ∞) ≠ 2) two
  obtain ⟨y,hy,out⟩ := Set.not_subset.mp avoid
  refine ⟨x,hx,y,hy,mem_nonZeroDivisors_of_ne_zero nx,IsSMulRegular.of_right_eq_zero_of_smul ?_⟩
  intro z hz
  by_contra nz
  apply out
  exact biUnion_associatedPrimes_eq_zero_divisors A Q ▸ (show y ∈ {r : A | ∃ z : Q, z ≠ 0 ∧ r • z = 0} from ⟨z,nz,hz⟩)

private theorem flat_regular_pair (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    {x y : A} (nx : x ∈ A⁰) (hy : IsSMulRegular (A ⧸ Ideal.span {x}) y) :
    algebraMap A B x ∈ B⁰ ∧ ∀ a : B, algebraMap A B x ∣ algebraMap A B y*a → algebraMap A B x ∣ a := by
  let I := Ideal.span {x}
  let J := I.map (algebraMap A B)
  let π := Ideal.Quotient.mk J
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
  have span : J = Ideal.span {algebraMap A B x} := by simp only [J,I,Ideal.map_span,Set.image_singleton]
  constructor
  · rw [mem_nonZeroDivisors_iff]
    constructor <;> intro a h <;> apply (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) nx).right_eq_zero_of_smul <;>
      simpa only [Algebra.smul_def,mul_comm] using h
  · intro a ha
    have zero : π (algebraMap A B y*a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (span ▸ Ideal.mem_span_singleton.mpr ha)
    have kill : (algebraMap A B y) • e (π a) = 0 := by
      have h := congrArg e zero
      change e (algebraMap A B y • π a) = e 0 at h
      simpa only [map_smul,map_zero] using h
    have reg := hy.lTensor B
    have eq := reg.right_eq_zero_of_smul (show y • e (π a) = 0 by simpa only [IsScalarTower.algebraMap_smul] using kill)
    exact Ideal.mem_span_singleton.mp (span ▸ Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (eq.trans e.map_zero.symm)))

/-- For a normal Noetherian surface local ring, the completion is a normal
domain whenever every localization off its closed point is a normal domain. -/
theorem normal_surface_completion_of_punctured_normality (A : Type u) [CommRing A] [IsLocalRing A]
    [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] (dim : ringKrullDim A = 2)
    (away : let B := AdicCompletion (maximalIdeal A) A
      ∀ (P : Ideal B) [P.IsPrime], P ≠ maximalIdeal B →
        IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P)) :
    let B := AdicCompletion (maximalIdeal A) A
    IsDomain B ∧ IsIntegrallyClosed B := by
  let B := AdicCompletion (maximalIdeal A) A
  let := isNoetherianRing_adicCompletion (maximalIdeal A)
  obtain ⟨x,hx,y,hy,nx,reg⟩ := regular_pair_of_normal_surface A dim
  obtain ⟨nX,nY⟩ := flat_regular_pair A B nx reg
  exact normal_of_punctured_normal (map_nonunit (algebraMap A B) _ hx) (map_nonunit (algebraMap A B) _ hy) nX nY away

end Resolution.Lipman
