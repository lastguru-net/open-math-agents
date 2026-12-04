import research.Resolution.RationalExceptionalCompletion
import research.Resolution.ArtinSchreierPolyhedron

/-! Rational successors with compatible base field and line coordinates.
The translation in the cover coordinate remains arbitrary. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing Resolution.PointTransform
variable {k : Type*} [Field k]

/-- At the rational point T=a, specialize the divided coefficients in the
coordinates U,V,W=T−a. -/
def IsRationalLineSuccessor (p : ℕ) (a : k) (M F M' F' : MvPowerSeries (Fin 3) k) : Prop :=
  ∃ (g h : MvPowerSeries (Fin 2) (Polynomial k)) (t : MvPowerSeries (Fin 3) k),
    subst exceptionalVariables M=X 1^(p-1)*g ∧ subst exceptionalVariables F=X 1^p*h ∧
    M'=collectThirdRingEquiv.symm (map (rationalLineMap a) g) ∧
    F'=translate p M' (collectThirdRingEquiv.symm (map (rationalLineMap a) h)) t

/-- At each rational direction one can realize the minimum polyhedron in
these compatible coordinates, including when the linear coefficient vanishes. -/
theorem exists_rational_line_successor (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] (a : k)
    (M F : MvPowerSeries (Fin 3) k) (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order) :
    ∃ M' F', IsRationalLineSuccessor p a M F M' F' ∧ IsPolyhedronPrepared p M' F' := by
  obtain ⟨g,lin⟩ := exists_exceptional_line_transform (p-1) M om
  obtain ⟨h,con⟩ := exists_exceptional_line_transform p F of'
  let M' := collectThirdRingEquiv.symm (map (rationalLineMap a) g)
  let f := collectThirdRingEquiv.symm (map (rationalLineMap a) h)
  let t := preparingTranslation p M' f
  exact ⟨M',translate p M' f t,⟨g,h,t,lin,con,rfl,rfl⟩,preparingTranslation_prepared p M' f⟩

/-- The fixed-field specialization is the completed closed-point chart of
residue degree one used in the ordinate descent. -/
theorem rational_line_successor_over (p : ℕ) [PerfectField k] (a : k) (M F M' F' : MvPowerSeries (Fin 3) k)
    (step : IsRationalLineSuccessor p a M F M' F') :
    IsMixedPointOver p M F M' F' (fun P => P=Polynomial.X-Polynomial.C a) := by
  obtain ⟨g,h,t,lin,con,first,second⟩ := step
  let P := Polynomial.X-Polynomial.C a
  let I := Ideal.span {P}
  have irr : Irreducible P := Polynomial.irreducible_X_sub_C a
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let R := Localization.AtPrime I
  let S := AdicCompletion (maximalIdeal R) R
  let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
  obtain ⟨c,compat⟩ := rational_exceptional_completion a
  let eqv := pointSeriesEquiv c
  have mapped (f : MvPowerSeries (Fin 2) (Polynomial k)) : eqv (collectThirdRingEquiv.symm (map (rationalLineMap a) f))=φ f := by
    change map c.toRingHom (collectThirdRingEquiv (collectThirdRingEquiv.symm _))=_
    rw [collectThirdRingEquiv.apply_symm_apply]
    apply MvPowerSeries.ext
    intro v
    exact compat (coeff v f)
  refine ⟨g,h,P,irr,lin,con,rfl,c,t,first ▸ mapped g,?_⟩
  have lift := congrArg eqv.symm (mapped h)
  rw [eqv.symm_apply_apply] at lift
  exact second.trans (congrArg (fun z => translate p M' z t) lift)

theorem rational_line_successor_is_mixed (p : ℕ) [PerfectField k] (a : k) (M F M' F' : MvPowerSeries (Fin 3) k)
    (step : IsRationalLineSuccessor p a M F M' F') : IsMixedPointSuccessor p M F M' F' 1 :=
  (rational_line_successor_over p a M F M' F' step).mono (fun _ eq => eq ▸ Polynomial.natDegree_X_sub_C a)

/-- The specialized equations satisfy the strict-transform identities on
the rational point chart with exactly the chosen cover translation. -/
theorem rational_line_successor_divisions (p : ℕ) (a : k) (M F M' F' : MvPowerSeries (Fin 3) k)
    (step : IsRationalLineSuccessor p a M F M' F') :
    ∃ t : MvPowerSeries (Fin 3) k,
      subst (pointVariable 1 (lineDirection a)) M=X 1^(p-1)*M' ∧
      subst (pointVariable 1 (lineDirection a)) F=X 1^p*(F'+t^p-M'*t) := by
  obtain ⟨g,h,t,lin,con,first,second⟩ := step
  refine ⟨t,first ▸ rational_exceptional_division (p-1) a M g lin,?_⟩
  rw [rational_exceptional_division p a F h con,second,translate]
  ring

end Resolution.ArtinSchreier
