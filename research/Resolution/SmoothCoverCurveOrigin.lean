import research.Resolution.CoverCurveLocalRing
import Hironaka.Algebra.RegularSmooth.RegularImpliesSmooth

/-! A smooth principal-open neighborhood of the exceptional curve on
the actual monic cover at the rational polynomial origin. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Polynomial
variable {k : Type*} {σ : Type} [Field k] [Fintype σ]
local notation "A" => MvPolynomial σ k

/-- The center on the hypersurface has one point above the base origin.
Its local ring is regular of dimension one, and the curve is smooth in
a principal open of the hypersurface containing that point. -/
def HasSmoothCoverCurveOrigin (n : ℕ) (I : Ideal A) (d z : A) (f : A[X]) : Prop :=
  let U := (ordinateCurveIdeal I d z).map (AdjoinRoot.mk f)
  let π := Ideal.Quotient.mk U
  let c := π.comp (AdjoinRoot.of f)
  ∃ (P : Ideal (AdjoinRoot f ⧸ U)) (_ : P.IsMaximal),
    P.comap c=RingHom.ker MvPolynomial.constantCoeff ∧
    (∀ (T : Ideal (AdjoinRoot f ⧸ U)) [T.IsPrime], T.comap c=RingHom.ker MvPolynomial.constantCoeff → T=P) ∧
    IsRegularLocalRing (Localization.AtPrime P) ∧ ringKrullDim (Localization.AtPrime P)=1 ∧
    ∃ w : A[X], π (AdjoinRoot.mk f w)∉P ∧ Algebra.Smooth k (Localization.Away (π (AdjoinRoot.mk f w))) ∧
      let α := algebraMap A[X] (Localization.Away w)
      α f∈((ordinateCurveIdeal I d z).map α)^n

theorem smooth_cover_curve_origin [PerfectField k] (I : Ideal A) (d z : A) (f : A[X])
    (n : ℕ) (pos : n≠0) (contained : C d^n*f∈(ordinateCurveIdeal I d z)^n) (unit : MvPolynomial.constantCoeff d≠0)
    (q : Ideal (A ⧸ I)) [q.IsMaximal] (origin : q.comap (Ideal.Quotient.mk I)=RingHom.ker MvPolynomial.constantCoeff)
    (regular : IsRegularLocalRing (Localization.AtPrime q)) (dim : ringKrullDim (Localization.AtPrime q)=1) :
    HasSmoothCoverCurveOrigin n I d z f := by
  let U := (ordinateCurveIdeal I d z).map (AdjoinRoot.mk f)
  let π := Ideal.Quotient.mk U
  let c := π.comp (AdjoinRoot.of f)
  have out : Ideal.Quotient.mk I d∉q := by
    change d∉q.comap (Ideal.Quotient.mk I)
    rw [origin]; exact unit
  obtain ⟨P,hm,pr,⟨E,_⟩⟩ := cover_curve_local_ring I d z f n (Ideal.pow_le_self pos contained) q out
  have point : P.comap c=RingHom.ker MvPolynomial.constantCoeff := pr.trans origin
  have reg : IsRegularLocalRing (Localization.AtPrime P) := IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime q) E
  have sm : Algebra.IsSmoothAt k P := Algebra.IsSmoothAt.of_isRegularLocalRing_of_perfectField P
  let : Algebra.FinitePresentation k (AdjoinRoot f ⧸ U) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨v,outv,smooth⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k P
  let ψ := π.comp (AdjoinRoot.mk f)
  have onto : Function.Surjective ψ :=
    Ideal.Quotient.mk_surjective.comp (show Function.Surjective (AdjoinRoot.mk f) from Ideal.Quotient.mk_surjective)
  obtain ⟨w,hw⟩ := onto v
  let b := w*C d
  let α := algebraMap A[X] (Localization.Away b)
  have non : c d∉P := by change d∉P.comap c; rw [point]; exact unit
  have product : ψ b=v*c d := (map_mul ψ w (C d)).trans (by rw [hw]; rfl)
  have good : Algebra.Smooth k (Localization.Away (ψ b)) := by
    apply Algebra.basicOpen_subset_smoothLocus_iff_smooth.mp
    rw [product]
    intro x hx
    exact (Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr smooth) ((PrimeSpectrum.basicOpen_mul_le_left v (c d)) hx)
  have invert : IsUnit (α (C d)) := by
    have hu : IsUnit (α w*α (C d)) := by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit b
    exact isUnit_of_mul_isUnit_right hu
  have power := Ideal.mem_map_of_mem α contained
  rw [map_mul,map_pow,Ideal.map_pow,Ideal.unit_mul_mem_iff_mem _ (invert.pow n)] at power
  refine ⟨P,hm,point,?_,reg,(ringKrullDim_eq_of_ringEquiv E).symm.trans dim,b,?_,good,power⟩
  · intro T prime above
    apply cover_curve_prime_unique I d z f T P _ (above.trans point.symm)
    change d∉T.comap c
    rw [above]; exact unit
  · change ψ b∉P
    rw [product,Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance]; exact not_or.mpr ⟨outv,non⟩

end Resolution.ArtinSchreier
