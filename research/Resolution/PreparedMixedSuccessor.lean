import research.Resolution.ClosedPointRamification

/-! Construction of a prepared mixed successor at every closed point of
the exceptional line. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k k' : Type*} [Field k] [Field k']

/-- In a mixed point step the first ramification exponent is unchanged.
The third one survives exactly at the axis point, which has degree one. -/
theorem mixed_successor_ramification (p : ℕ) [PerfectField k] (M F : MvPowerSeries (Fin 3) k)
    (M' F' : MvPowerSeries (Fin 3) k') (deg : ℕ) (step : IsMixedPointSuccessor p M F M' F' deg)
    (b : Fin 3 →₀ ℕ) (bound : ∀ a, coeff a M ≠ 0 → (p-1) • b ≤ a)
    (vertex : coeff ((p-1) • b) M ≠ 0) (ord : ((p-1:ℕ):ℕ∞) ≤ M.order) :
    ∃ r : ℕ, (r=0 ∨ r=1 ∧ deg=1) ∧
      let b' := exceptionalBoundary b r
      (∀ a, coeff a M' ≠ 0 → (p-1) • b' ≤ a) ∧ coeff ((p-1) • b') M' ≠ 0 := by
  classical
  obtain ⟨g,h,P,irr,lin,_,rfl,c,t,mapped,_⟩ := step
  refine ⟨exceptionalAxisOrder P,?_,closed_point_ramification (p-1) M b bound vertex ord g lin P irr c M' mapped⟩
  by_cases onAxis : P ∣ Polynomial.X
  · have le := Polynomial.natDegree_le_of_dvd onAxis Polynomial.X_ne_zero
    rw [Polynomial.natDegree_X] at le
    exact Or.inr ⟨by simp [exceptionalAxisOrder,onAxis],le_antisymm le irr.natDegree_pos⟩
  · exact Or.inl (by simp [exceptionalAxisOrder,onAxis])

/-- Every closed exceptional point gives a mixed successor over its
actual residue field with prepared constant term and the prescribed
ramification monomial. -/
theorem exists_prepared_mixed_successor (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : MvPowerSeries (Fin 3) k) (b : Fin 3 →₀ ℕ) (bound : ∀ a, coeff a M ≠ 0 → (p-1) • b ≤ a)
    (vertex : coeff ((p-1) • b) M ≠ 0) (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (P : Polynomial k) (irr : Irreducible P) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let b' := exceptionalBoundary b (exceptionalAxisOrder P)
    ∃ M' F' : MvPowerSeries (Fin 3) I.ResidueField,
      (∀ a, coeff a M' ≠ 0 → (p-1) • b' ≤ a) ∧ coeff ((p-1) • b') M' ≠ 0 ∧ IsPrepared p b' F' ∧
        IsMixedPointSuccessor p M F M' F' (Module.finrank k I.ResidueField) := by
  intro I b'
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let R := Localization.AtPrime I
  let S := AdicCompletion (maximalIdeal R) R
  let : Algebra.FiniteType k I.ResidueField :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom k (Polynomial k) I.ResidueField) I.algebraMap_residueField_surjective
  let : FiniteDimensional k I.ResidueField := finite_of_finite_type_of_isJacobsonRing k I.ResidueField
  let : PerfectField I.ResidueField := Algebra.IsAlgebraic.perfectField k
  let : CharP I.ResidueField p := charP_of_injective_algebraMap (algebraMap k I.ResidueField).injective p
  let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
  obtain ⟨rank,c,_,_⟩ := exceptional_point_parameter P irr
  obtain ⟨g,lin⟩ := exists_exceptional_line_transform (p-1) M om
  obtain ⟨h,con⟩ := exists_exceptional_line_transform p F of'
  let eqv := pointSeriesEquiv c
  let M' := eqv.symm (φ g)
  let f := eqv.symm (φ h)
  have mapped : eqv M'=φ g := eqv.apply_symm_apply _
  obtain ⟨bound',vertex'⟩ := closed_point_ramification (p-1) M b bound vertex om g lin P irr c M' mapped
  obtain ⟨t,prepared⟩ := exists_prepared_translation p M' f b' bound'
  exact ⟨M',translate p M' f t,bound',vertex',prepared,g,h,P,irr,lin,con,rank.symm,c,t,mapped,rfl⟩

end Resolution.ArtinSchreier
