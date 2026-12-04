import research.Resolution.RationalExceptionalSpecialization
import research.Resolution.PreparedMixedSuccessor

/-! Identification of the actual completed point T=a with power series
over the original residue field. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing Resolution.PointTransform
variable {k : Type*} [Field k]

/-- At the rational point T=a the coordinate equivalence can be taken
over k itself and agrees on every polynomial with T↦W+a. -/
theorem rational_exceptional_completion [PerfectField k] (a : k) :
    let P := Polynomial.X-Polynomial.C a
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C a)
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    ∃ c : PowerSeries k ≃+* S, ∀ f : Polynomial k, c (rationalLineMap a f)=algebraMap R S (algebraMap (Polynomial k) R f) := by
  intro P I R S
  have irr : Irreducible P := Polynomial.irreducible_X_sub_C a
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  obtain ⟨rank,e,ec,ex⟩ := exceptional_point_parameter P irr
  have rankOne : Module.finrank k I.ResidueField=1 := rank.trans (Polynomial.natDegree_X_sub_C _)
  let κ := RingEquiv.ofBijective (algebraMap k I.ResidueField) (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp rankOne)
  let κs : PowerSeries k ≃+* PowerSeries I.ResidueField := RingEquiv.ofRingHom (map κ.toRingHom) (map κ.symm.toRingHom)
    (by apply RingHom.ext; intro F; apply MvPowerSeries.ext; intro d; exact κ.apply_symm_apply _)
    (by apply RingHom.ext; intro F; apply MvPowerSeries.ext; intro d; exact κ.symm_apply_apply _)
  let c := κs.trans e
  have constant (t : k) : c (PowerSeries.C t)=algebraMap R S (algebraMap (Polynomial k) R (Polynomial.C t)) := by
    change e ((map κ.toRingHom) (MvPowerSeries.C t))=_
    rw [map_C]
    change e (PowerSeries.C (algebraMap k I.ResidueField t))=_
    rw [ec]; change algebraMap k S t=_; rw [IsScalarTower.algebraMap_apply k R S,IsScalarTower.algebraMap_apply k (Polynomial k) R]; rfl
  have param : c PowerSeries.X=algebraMap R S (algebraMap (Polynomial k) R P) := by
    change e ((map κ.toRingHom) (X ()))=_
    rw [map_X]; exact ex
  have all : c.toRingHom.comp (rationalLineMap a)=(algebraMap R S).comp (algebraMap (Polynomial k) R) := by
    apply Polynomial.ringHom_ext
    · intro t
      change c (rationalLineMap a (Polynomial.C t))=_
      rw [show rationalLineMap a (Polynomial.C t)=PowerSeries.C t from Polynomial.eval₂_C _ _]
      exact constant t
    · change c (rationalLineMap a Polynomial.X)=_
      rw [show rationalLineMap a Polynomial.X=PowerSeries.X+PowerSeries.C a from Polynomial.eval₂_X _ _,map_add,param,constant]
      dsimp only [P,RingHom.comp_apply]
      rw [map_sub,map_sub,sub_add_cancel]
  exact ⟨c,RingHom.congr_fun all⟩

/-- At T=a, the polynomial-coefficient chart divided once by its
exceptional factor specializes to the exact fixed-field point division. -/
theorem rational_exceptional_division (s : ℕ) (a : k) (F : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables F=X 1^s*g) :
    subst (pointVariable 1 (lineDirection a)) F=X 1^s*collectThirdRingEquiv.symm (map (rationalLineMap a) g) := by
  apply collectThirdRingEquiv.injective
  rw [rational_chart_specialization,pull,map_mul,map_pow,map_X,map_mul,map_pow,collected_parameters.2,
    collectThirdRingEquiv.apply_symm_apply]
  rfl

end Resolution.ArtinSchreier
