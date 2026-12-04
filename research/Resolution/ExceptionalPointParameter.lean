import research.Resolution.CompletedLocalHypersurface
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! Formal parameter and residue degree at an arbitrary closed point of
the affine exceptional line over a perfect field. -/
noncomputable section
namespace Resolution.ArtinSchreier
open IsLocalRing
variable {k : Type*} [Field k] [PerfectField k]

/-- At the point P, completion gives exactly the power series ring over
its residue field, with parameter P itself. The residue degree is deg P. -/
theorem exceptional_point_parameter (P : Polynomial k) (irr : Irreducible P) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    Module.finrank k I.ResidueField=P.natDegree ∧
      ∃ e : PowerSeries I.ResidueField ≃+* S,
        (∀ a : k, e (PowerSeries.C (algebraMap k I.ResidueField a))=algebraMap k S a) ∧
        e PowerSeries.X=algebraMap R S (algebraMap (Polynomial k) R P) := by
  intro I R S
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let : Algebra.FiniteType k I.ResidueField :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom k (Polynomial k) I.ResidueField) I.algebraMap_residueField_surjective
  let : FiniteDimensional k I.ResidueField := finite_of_finite_type_of_isJacobsonRing k I.ResidueField
  let residueEquiv := AlgEquiv.ofBijective (IsScalarTower.toAlgHom k (Polynomial k ⧸ I) I.ResidueField)
    I.bijective_algebraMap_quotient_residueField
  have dim : ringKrullDim R=1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height I R]
    rw [show I.height=1 from Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero irr.ne_zero) irr.not_isUnit]
    rfl
  let v : Fin 1 → R := fun _ => algebraMap (Polynomial k) R P
  have gen : Ideal.span (Set.range v)=maximalIdeal R := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I R]
    change Ideal.span (Set.range v)=(Ideal.span {P}).map _
    rw [Ideal.map_span,Set.image_singleton]
    congr 1
    ext y
    constructor
    · rintro ⟨_,rfl⟩; rfl
    · intro hy; exact ⟨0,hy.symm⟩
  obtain ⟨eqv,constants,_,var⟩ := Resolution.Lipman.completed_local_coordinates k R v gen (by simpa using dim)
  let re := (MvPowerSeries.renameEquiv I.ResidueField finOneEquiv.symm).toRingEquiv
  refine ⟨residueEquiv.toLinearEquiv.finrank_eq.symm.trans finrank_quotient_span_eq_natDegree,⟨re.trans eqv,?_,?_⟩⟩
  · intro a
    change eqv (MvPowerSeries.rename _ (MvPowerSeries.C _))=_
    rw [MvPowerSeries.rename_C]
    exact constants a
  · change eqv (MvPowerSeries.rename _ (MvPowerSeries.X ()))=_
    rw [MvPowerSeries.rename_X]
    exact var _

end Resolution.ArtinSchreier
