import research.Resolution.CompatibleClosedPoint

/-! The finite extension of coefficient fields induced by a completed
exceptional point, even when its coordinate parameter was arbitrary. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k k' L : Type*} [Field k] [Field k'] [Field L]

/-- Every embedding of a perfect field into an equicharacteristic
power series ring lands in its constant field. -/
theorem perfect_powerSeries_constant (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p]
    (h : k →+* PowerSeries k') (a : k) : h a=PowerSeries.C (PowerSeries.constantCoeff (h a)) := by
  let : CharP (PowerSeries k') p := charP_of_injective_ringHom PowerSeries.C_injective p
  let g := PowerSeries.C.comp (PowerSeries.constantCoeff.comp h)
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  obtain ⟨b,eq⟩ := (iterateFrobeniusEquiv k p n).surjective a
  change b^(p^n)=a at eq
  have divides : PowerSeries.X ∣ h b-g b := PowerSeries.X_dvd_iff.mpr (by simp [g])
  change PowerSeries.coeff n (h a-g a)=_
  rw [← eq,map_pow,map_pow,← sub_pow_char_pow]
  exact (PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd divides (p^n)) _ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)).trans (map_zero _).symm

/-- An isomorphism of power series rings in positive characteristic over
perfect fields induces an isomorphism on their actual constant fields. -/
theorem powerSeries_constant_equiv (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p] [PerfectField k']
    (θ : PowerSeries k ≃+* PowerSeries k') : ∃ f : k ≃+* k', ∀ a, θ (PowerSeries.C a)=PowerSeries.C (f a) := by
  let f := PowerSeries.constantCoeff.comp (θ.toRingHom.comp PowerSeries.C)
  let g := PowerSeries.constantCoeff.comp (θ.symm.toRingHom.comp PowerSeries.C)
  have f' (a) : θ (PowerSeries.C a)=PowerSeries.C (f a) := perfect_powerSeries_constant p (θ.toRingHom.comp PowerSeries.C) a
  have g' (a) : θ.symm (PowerSeries.C a)=PowerSeries.C (g a) := perfect_powerSeries_constant p (θ.symm.toRingHom.comp PowerSeries.C) a
  refine ⟨RingEquiv.ofRingHom f g ?_ ?_,f'⟩
  · apply RingHom.ext; intro a
    change f (g a)=a
    apply PowerSeries.C_injective
    rw [← f',← g',θ.apply_symm_apply]
  · apply RingHom.ext; intro a
    change g (f a)=a
    apply PowerSeries.C_injective
    rw [← g',← f',θ.symm_apply_apply]

/-- Every point coordinate equivalence induces a finite scalar extension
of degree deg(P). The embedded scalars remain constant power series. -/
theorem exceptional_scalar_embedding (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p] [PerfectField k']
    (P : Polynomial k) (irr : Irreducible P) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    ∀ c : PowerSeries k' ≃+* S, ∃ f : k →+* k', f.Finite ∧
      (∀ a, c.symm (algebraMap R S (algebraMap (Polynomial k) R (Polynomial.C a)))=PowerSeries.C (f a)) ∧
      letI := f.toAlgebra
      Module.finrank k k'=P.natDegree := by
  intro I R S c
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  obtain ⟨rank,e,ec,_⟩ := exceptional_point_parameter P irr
  let : FiniteDimensional k I.ResidueField := FiniteDimensional.of_finrank_pos (rank ▸ irr.natDegree_pos)
  let : PerfectField I.ResidueField := Algebra.IsAlgebraic.perfectField k
  let : CharP I.ResidueField p := charP_of_injective_algebraMap (algebraMap k I.ResidueField).injective p
  obtain ⟨θ,agree⟩ := powerSeries_constant_equiv p (e.trans c.symm)
  let f := θ.toRingHom.comp (algebraMap k I.ResidueField)
  let : Algebra k k' := f.toAlgebra
  let τ : I.ResidueField ≃ₐ[k] k' := AlgEquiv.ofRingEquiv (f := θ) (fun _ => rfl)
  have dim : Module.finrank k k'=P.natDegree := τ.toLinearEquiv.finrank_eq.symm.trans rank
  have fin : FiniteDimensional k k' := FiniteDimensional.of_finrank_pos (dim ▸ irr.natDegree_pos)
  refine ⟨f,fin,fun a => ?_,dim⟩
  have h := agree (algebraMap k I.ResidueField a)
  change c.symm (e (PowerSeries.C (algebraMap k I.ResidueField a)))=PowerSeries.C (f a) at h
  rw [ec] at h
  change c.symm (algebraMap k S a)=_ at h
  rw [IsScalarTower.algebraMap_apply k R S,IsScalarTower.algebraMap_apply k (Polynomial k) R] at h
  exact h

end Resolution.ArtinSchreier
