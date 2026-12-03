import research.Resolution.ProductBlowupCover
import research.Resolution.ProductHypersurfaceRegularity
import research.Resolution.RegularAffineBlowupCharts

/-! Resolution of xy = ∏ fᵢ on a regular affine base by a single blowup
when each divisor fᵢ = 0 is regular. Repetitions and arbitrary intersections
of these divisors are allowed. -/

noncomputable section
namespace Resolution.ProductHypersurface
open AlgebraicGeometry
universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsRegularRing R]

private theorem resolution_of_prefix (k : Type u) [Field k] [PerfectField k]
    (f : ℕ → R) (n : ℕ) (nz : ∀ i ≤ n, f i ≠ 0) (reg : ∀ i ≤ n, IsRegularRing (R ⧸ Ideal.span {f i}))
    (s : Spec (.of (Ring (factorProduct f n))) ⟶ Spec (.of k)) [LocallyOfFiniteType s] :
    Scheme.HasResolution s := by
  let F := factorProduct f n
  have nf : F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi => nz i (by have := Finset.mem_range.mp hi; omega))
  have := isDomain F nf
  let I := factorIdeal f n
  let a (j : Fin (n+1)) := factorDenominator f n j
  have a₀ : a 0 = (x F)^n := by simp [a,factorDenominator,chartGenerator,F]
  have xm : a 0 ∈ I := Ideal.subset_span (Set.mem_range_self 0)
  have ne : I ≠ ⊥ := by
    intro eq
    exact (pow_ne_zero n (nonZeroDivisors.ne_zero (x_regular F nf))) (a₀ ▸ (show a 0 = 0 by simpa [eq] using xm))
  apply Resolution.hasResolution_of_regular_affine_blowup_charts k s I ne (Set.range a) rfl
  rintro _ ⟨j,rfl⟩
  have jn := Nat.le_of_lt_succ j.isLt
  have := reg j jn
  have := isRegularRing (f j) (nz j jn)
  obtain ⟨e⟩ := factor_cover_chart f n nz j
  exact IsRegularRing.of_ringEquiv e.symm

/-- Over a perfect field, xy = ∏ fᵢ on a regular affine finite-type
integral base admits a resolution if each nonzero fᵢ cuts out a regular
divisor. For a plane base this is a family of threefolds. -/
theorem hasResolution_of_regular_factors (k : Type u) [Field k] [PerfectField k]
    [Algebra k R] [Algebra.FiniteType k R] {n : ℕ} (f : Fin (n+1) → R)
    (nz : ∀ i, f i ≠ 0) (reg : ∀ i, IsRegularRing (R ⧸ Ideal.span {f i})) :
    Scheme.HasResolution (Spec.map (CommRingCat.ofHom (algebraMap k (Ring (∏ i, f i))))) := by
  let t (i : ℕ) : R := if h : i < n+1 then f ⟨i,h⟩ else 1
  have product : factorProduct t n = ∏ i, f i := by
    rw [factorProduct,prefixProduct,Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => dif_pos i.isLt
  rw [← product]
  let A := Ring (factorProduct t n)
  have : Algebra.FiniteType k A := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have ht (i : ℕ) (h : i ≤ n) : t i = f ⟨i,Nat.lt_succ_of_le h⟩ := dif_pos (Nat.lt_succ_of_le h)
  apply resolution_of_prefix k t n _ _ _
  · intro j hj
    rw [ht j hj]
    exact nz _
  · intro j hj
    rw [ht j hj]
    exact reg _

end Resolution.ProductHypersurface
