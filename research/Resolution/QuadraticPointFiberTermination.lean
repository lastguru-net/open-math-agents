import research.Resolution.NormalizeDoubleTangent
import research.Resolution.FormalFiberEquiv
import research.Resolution.DoublePointFiberTermination

/-! Uniform finite depth for a surface point of multiplicity two, with an
arbitrary initial tangent conic over a perfect field. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u

/-- A nonzero quadratic tangent suffices for finite formal point blowup
resolution in a family whose local models are normal domains, whose
double-line charts are normal domains, and whose completed exceptional
stalks remain in the family. The depth holds at every point of the fiber,
and the original equation can use arbitrary coordinates. -/
theorem regular_fibers_of_quadratic_tangent
    (models : ∀ (K : Type u) [Field K], Set (Series K))
    (normal : ∀ (K : Type u) [Field K] [PerfectField K], ∀ F ∈ models K,
      IsDomain (Surface K F) ∧ IsIntegrallyClosed (Surface K F))
    (chartNormal : ∀ (K : Type u) [Field K] [PerfectField K], ∀ F ∈ models K,
      truncTotal 3 F = (MvPolynomial.X 2)^2 → IsDomain (surfaceChart K F) ∧ IsIntegrallyClosed (surfaceChart K F))
    (closed : ∀ (K : Type u) [Field K] [PerfectField K], ∀ F ∈ models K, ∀ p, SingularOnFiber K F p →
      let L := (affineBlowUp (surfaceCenterIdeal K F)).presheaf.stalk p
      ∀ (K' : Type u) [Field K'] [PerfectField K'] (G : Series K'),
        Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* Surface K' G) → G ∈ models K')
    (k : Type u) [Field k] [PerfectField k] (F : Series k)
    (model : ∀ G : Series k, Nonempty (Surface k F ≃+* Surface k G) → G ∈ models k)
    (q : TernaryConicCoefficients k) (initial : truncTotal 3 F = q.equation)
    (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) :
    ∃ n, RegularFormalFibers n k F := by
  have hF := model F ⟨RingEquiv.refl _⟩
  by_cases double : q.IsDoubleLine
  · obtain ⟨G,tan,⟨e⟩⟩ := normal_form_of_double_tangent F q initial nz double
    have hG := model G ⟨e⟩
    let := (normal k F hF).1
    let := (normal k G hG).1
    let : IsLocalRing (Surface k F) := IsLocalRing.of_surjective' (surfaceProjection k F) Ideal.Quotient.mk_surjective
    let : IsLocalRing (Surface k G) := IsLocalRing.of_surjective' (surfaceProjection k G) Ideal.Quotient.mk_surjective
    obtain ⟨n,depth⟩ := regular_fibers_of_double_line models normal chartNormal closed k G hG tan
    exact ⟨n,regular_formal_fibers_of_equiv F G e (surface_center_of_equiv F G e) n depth⟩
  · apply regular_fibers_of_nondouble k (models k) (normal k) _ F hF q initial double
    exact fun f hf p hp g e => closed k f hf p hp k g e

end Resolution.Lipman.FormalPointChart
