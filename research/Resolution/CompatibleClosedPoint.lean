import research.Resolution.CompatiblePointSequence

/-! Realization of the compatible sequence convention at every closed
point of the exceptional line, with polyhedron preparation. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
universe u

/-- All closed points are available as actual steps. At a linear point
the field and the parameter T−a are fixed. At a nonlinear point the
construction uses the residue field and the parameter P. In each case
the chosen equation is prepared. -/
theorem PointEquation.exists_step_at {p : ℕ} [Fact p.Prime] (s : PointEquation.{u} p)
    (om : ((p-1:ℕ):ℕ∞) ≤ s.M.order) (of' : (p:ℕ∞) ≤ s.F.order)
    (P : Polynomial s.K) (irr : Irreducible P) :
    ∃ s' : PointEquation p, s.Step s' P.natDegree ∧ IsPolyhedronPrepared p s'.M s'.F ∧
      IsMixedPointOver p s.M s.F s'.M s'.F (fun Q => Associated Q P) := by
  by_cases one : P.natDegree=1
  · have nz : P.degree ≠ 0 := Polynomial.degree_ne_of_natDegree_ne (by rw [one]; decide)
    obtain ⟨a,root⟩ := (Polynomial.Splits.of_natDegree_eq_one one).exists_eval_eq_zero nz
    have div : Polynomial.X-Polynomial.C a ∣ P := Polynomial.dvd_iff_isRoot.mpr root
    have assoc := associated_of_dvd_dvd div ((Polynomial.irreducible_X_sub_C a).dvd_symm irr div)
    obtain ⟨m,f,atPoint,prep⟩ := exists_rational_line_successor p a s.M s.F om of'
    refine ⟨s.withCoefficients m f,one ▸ PointEquation.Step.rational a m f atPoint,prep,?_⟩
    exact (rational_line_successor_over p a s.M s.F m f atPoint).mono (fun Q eq => eq ▸ assoc)
  · let I := Ideal.span {P}
    let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    let : Algebra.FiniteType s.K I.ResidueField :=
      Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom s.K (Polynomial s.K) I.ResidueField) I.algebraMap_residueField_surjective
    let : FiniteDimensional s.K I.ResidueField := finite_of_finite_type_of_isJacobsonRing s.K I.ResidueField
    let : PerfectField I.ResidueField := Algebra.IsAlgebraic.perfectField s.K
    let : CharP I.ResidueField p := charP_of_injective_algebraMap (algebraMap s.K I.ResidueField).injective p
    obtain ⟨_,c,_,_⟩ := exceptional_point_parameter P irr
    obtain ⟨g,lin⟩ := exists_exceptional_line_transform (p-1) s.M om
    obtain ⟨h,con⟩ := exists_exceptional_line_transform p s.F of'
    let φ := fun f : MvPowerSeries (Fin 2) (Polynomial s.K) => map (algebraMap R S) (map (algebraMap (Polynomial s.K) R) f)
    let eqv := pointSeriesEquiv c
    let m := eqv.symm (φ g)
    let f := eqv.symm (φ h)
    let t := preparingTranslation p m f
    let s' : PointEquation p := { K := I.ResidueField, M := m, F := translate p m f t }
    have realization : IsMixedPointOver p s.M s.F s'.M s'.F (fun Q => Q=P) :=
      ⟨g,h,P,irr,lin,con,rfl,c,t,eqv.apply_symm_apply _,rfl⟩
    have pos := irr.natDegree_pos
    exact ⟨s',.extension s' _ (by omega) (realization.mono (by intro Q eq; rw [eq])),
      preparingTranslation_prepared p m f,realization.mono (fun Q eq => eq ▸ Associated.refl _)⟩

end Resolution.ArtinSchreier
