import research.Resolution.PointChartContact
import research.Resolution.CoordinateHypersurfaceChart
import research.Resolution.ArtinSchreierRegularFiber
import Hironaka.Algebra.RegularSmooth.RegularImpliesSmooth

/-! The smooth surface and its point-blowup chart in the polynomial
presentation, including the actual quotient ring and the open around
the new rational center. -/
noncomputable section
namespace Resolution.ContactSurface
open AlgebraicGeometry affineBlowUpAlgebra MvPolynomial
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k

/-- An explicit open of the surface which is smooth over k. The open is
given by a partial derivative nonzero at the distinguished rational point. -/
def SmoothPolynomialSurfaceOrigin (H : A) : Prop :=
  let q := Ideal.Quotient.mk (Ideal.span {H})
  ∃ ε : (A ⧸ Ideal.span {H}) →+* k, Function.Surjective ε ∧ ε.comp q=constantCoeff ∧
    (idealOfVars (Fin 3) k).map q=RingHom.ker ε ∧
    ∃ l : Fin 3, ε (q (pderiv l H))≠0 ∧ Algebra.Smooth k (Localization.Away (q (pderiv l H)))

theorem smooth_surface_origin [PerfectField k] (H : A) (zero : constantCoeff H=0)
    (smooth : ∃ l, constantCoeff (pderiv l H)≠0) : SmoothPolynomialSurfaceOrigin H := by
  let I := Ideal.span {H}
  let q := Ideal.Quotient.mk I
  let B := A ⧸ I
  have within : I≤RingHom.ker constantCoeff := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr zero)
  let ε := Ideal.Quotient.lift I constantCoeff (fun x hx => within hx)
  have onto : Function.Surjective ε := fun r => ⟨q (C r),by change constantCoeff (C r : A)=r; simp⟩
  have base : ε.comp q=constantCoeff := rfl
  have point : (RingHom.ker ε).comap q=idealOfVars (Fin 3) k := by
    rw [RingHom.comap_ker,base]; ext a; exact Singularity.mem_idealOfVars_iff.symm
  obtain ⟨l,hl⟩ := smooth
  let : Algebra.FinitePresentation k B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨ε,onto,base,by rw [← point,Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective],l,hl,?_⟩
  apply Algebra.basicOpen_subset_smoothLocus_iff_smooth.mp
  intro x hx
  let Q := x.asIdeal.comap q
  have : IsRegularLocalRing (Localization.AtPrime Q) := MvPolynomial.isRegularLocalRing_localization_atPrime Q
  have : IsRegularLocalRing (Localization.AtPrime x.asIdeal) := Resolution.ArtinSchreier.regular_of_derivation (pderiv l) H x.asIdeal hx
  exact Algebra.IsSmoothAt.of_isRegularLocalRing_of_perfectField x.asIdeal

/-- The ring of the selected chart of the point blowup of the surface
is precisely the quotient by its transformed equation. -/
def IsSurfacePointChart (j : Fin 3) (t : Fin 3 → k) (H H' : A) : Prop :=
  let q := Ideal.Quotient.mk (Ideal.span {H})
  let B := affineBlowUpAlgebra ((idealOfVars (Fin 3) k).map q) (q (X j))
  ∃ E : B ≃+* (A ⧸ Ideal.span {H'}), ∀ u : A,
    E (algebraMap _ B (q u))=Ideal.Quotient.mk _ (Singularity.pointChart j t u)

theorem surface_point_chart (j : Fin 3) (t : Fin 3 → k) (H H' : A)
    (div : Singularity.pointChart j t H=X j*H') (trans : ∃ l, l≠j ∧ constantCoeff (pderiv l H')≠0) :
    IsSurfacePointChart j t H H' := by
  obtain ⟨l,ne,nz⟩ := trans
  have primitive : ¬ X j ∣ H' := by
    rintro ⟨w,hw⟩; apply nz
    rw [hw,pderiv_mul,pderiv_X_of_ne ne.symm]; simp
  obtain ⟨E,base⟩ := point_chart_presentation j t
  have divided : Singularity.pointChart j t H=X j^1*H' := by rwa [pow_one]
  have result := Resolution.Lipman.polynomial_hypersurface_chart (coordinateIdeal k Set.univ) j
    (X_mem_coordinateIdeal k Set.univ (Set.mem_univ _)) (Singularity.pointChart j t)
    (Singularity.pointChart_X_self j t) E base H H' 1 divided primitive
  unfold IsSurfacePointChart
  rw [← show coordinateIdeal (σ := Fin 3) k Set.univ=idealOfVars (Fin 3) k by simp [coordinateIdeal,idealOfVars]]
  exact result

end Resolution.ContactSurface
