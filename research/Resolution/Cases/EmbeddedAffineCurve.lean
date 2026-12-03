import research.Resolution.FiniteBirationalBlowup
import research.Resolution.Cases.Singularity.Curves.Affine
import Hironaka.Algebra.RegularSmooth.RegularSmoothEquiv

/-! An integral affine curve in an affine variety can be replaced by its smooth
normalization inside a single ambient blowup supported at finitely many closed
points of the curve. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory PrimeSpectrum
universe u

private theorem finite_center_on_curve {R A : Type u} [CommRing R] [IsNoetherianRing R]
    [CommRing A] [IsDomain A] [Ring.DimensionLEOne A] (q : R →+* A) (sur : Function.Surjective q)
    (J : Ideal R) (ker : RingHom.ker q ≤ J) (nonzero : ¬ J ≤ RingHom.ker q) :
    (zeroLocus (J : Set R)).Finite ∧ ∀ x ∈ zeroLocus (J : Set R), x.asIdeal.IsMaximal := by
  have maximal (p : Ideal R) [hp : p.IsPrime] (contains : J ≤ p) : p.IsMaximal := by
    have pr := Ideal.map_isPrime_of_surjective sur (ker.trans contains)
    have ne : p.map q ≠ ⊥ := by
      intro zero
      apply nonzero
      intro a ha
      have mem := Ideal.mem_map_of_mem q (contains ha)
      rwa [zero,Ideal.mem_bot] at mem
    have := pr.isMaximal_of_ne_bot ne
    have eq : (p.map q).comap q = p := by
      rw [Ideal.comap_map_of_surjective _ sur,← RingHom.ker_eq_comap_bot,sup_eq_left.mpr (ker.trans contains)]
    exact eq ▸ Ideal.comap_isMaximal_of_surjective q sur
  refine ⟨?_,fun x hx => maximal x.asIdeal ((mem_zeroLocus _ _).mp hx)⟩
  have finite : (PrimeSpectrum.asIdeal ⁻¹' J.minimalPrimes).Finite :=
    Set.Finite.preimage (fun _ _ _ _ h => PrimeSpectrum.ext h) (Ideal.finite_minimalPrimes_of_isNoetherianRing R J)
  apply finite.subset
  intro x hx
  refine ⟨⟨x.isPrime,(mem_zeroLocus _ _).mp hx⟩,?_⟩
  intro p hp le
  have := hp.1
  exact ((maximal p hp.2).eq_of_le x.isPrime.ne_top le).symm.le

/-- For a closed integral affine curve over a perfect field, one blowup of
the ambient Noetherian affine scheme embeds its normalization. The normalized
curve is smooth over the field, and the blowup center is supported at finitely
many closed points of the original curve. -/
theorem exists_embedded_smooth_normalization_of_affine_curve (k R A : Type u)
    [Field k] [PerfectField k] [CommRing R] [IsNoetherianRing R] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Ring.DimensionLEOne A]
    (q : R →+* A) (sur : Function.Surjective q) :
    let B := integralClosure A (FractionRing A)
    ∃ (J : Ideal R) (j : Spec (.of B) ⟶ affineBlowUp J),
      RingHom.ker q ≤ J ∧ (zeroLocus (J : Set R)).Finite ∧
        (∀ x ∈ zeroLocus (J : Set R), x.asIdeal.IsMaximal) ∧ IsClosedImmersion j ∧
        Smooth (Spec.map (CommRingCat.ofHom (algebraMap k B))) ∧
        j ≫ affineBlowUp.π J = Spec.map (CommRingCat.ofHom ((algebraMap A B).comp q)) := by
  intro B
  let : Module.Finite A B := Singularity.Algebra.finite_integralClosure k A
  obtain ⟨J,j,ker,nz,closed,comp⟩ := exists_closedImmersion_into_ambient_blowup R A (FractionRing A) q sur B
  obtain ⟨finite,maximal⟩ := finite_center_on_curve q sur J ker nz
  let : IsRegularRing B := Singularity.Curves.isRegularRing_integralClosure k A
  let : IsRegular (Spec (.of B)) := ⟨fun x =>
    IsRegularLocalRing.of_ringEquiv (Spec.stalkIso (.of B) x).commRingCatIsoToRingEquiv.symm⟩
  let : Algebra.FiniteType k B := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) (inferInstance : Algebra.FiniteType A B)
  let π := Spec.map (CommRingCat.ofHom (algebraMap k B))
  have : LocallyOfFiniteType π := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact ⟨J,j,ker,finite,maximal,closed,(Scheme.smooth_iff_isRegular π).mpr inferInstance,comp⟩

end Resolution
