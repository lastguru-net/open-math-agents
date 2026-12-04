import research.Resolution.CompletionOfQuotient
import research.Resolution.FormalPointChartCompletion
import research.Resolution.NoetherianCompletion
import research.Resolution.FormalDoublePointRegularity
import research.Resolution.PolynomialHasseCenter

/-! Regularity of an algebraic curve germ detected by its actual
polynomial-to-formal completion at the rational origin. -/
noncomputable section
namespace Resolution
open MvPowerSeries IsLocalRing
variable {k σ : Type*} [Field k] [Fintype σ]
local notation "A" => MvPolynomial σ k
local notation "S" => MvPowerSeries σ k

/-- The closed origin of the algebraic quotient has a one-dimensional
regular local ring when the completed ideal cuts out a formal line. -/
theorem regular_polynomial_curve_origin (I : Ideal A) (atOrigin : I ≤ RingHom.ker MvPolynomial.constantCoeff)
    (line : Nonempty ((S ⧸ I.map (algebraMap A S)) ≃+* PowerSeries k)) :
    ∃ (q : Ideal (A ⧸ I)) (_ : q.IsMaximal), q.comap (Ideal.Quotient.mk I)=RingHom.ker MvPolynomial.constantCoeff ∧
      IsRegularLocalRing (Localization.AtPrime q) ∧ ringKrullDim (Localization.AtPrime q)=1 := by
  let m := MvPolynomial.idealOfVars σ k
  let ε := Ideal.Quotient.lift I MvPolynomial.constantCoeff (fun x hx => atOrigin hx)
  let q := RingHom.ker ε
  have sur : Function.Surjective ε := fun r => ⟨Ideal.Quotient.mk I (MvPolynomial.C r),by change MvPolynomial.constantCoeff (MvPolynomial.C r : A)=r; simp⟩
  let : q.IsMaximal := RingHom.ker_isMaximal_of_surjective _ sur
  have under : q.comap (Ideal.Quotient.mk I)=RingHom.ker MvPolynomial.constantCoeff := by ext x; rfl
  have polynomialOrigin : m=RingHom.ker MvPolynomial.constantCoeff := by
    ext x; exact Singularity.mem_idealOfVars_iff
  have image : m.map (Ideal.Quotient.mk I)=q := by
    rw [polynomialOrigin,← under,Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  obtain ⟨graph⟩ := line
  let E := MvPowerSeries.toAdicCompletionAlgEquiv σ k
  have eq : E.toRingHom.comp (algebraMap A S)=algebraMap A (AdicCompletion m A) :=
    RingHom.ext fun x => MvPowerSeries.toAdicCompletion_coe x
  have ideal : I.map (algebraMap A (AdicCompletion m A))=(I.map (algebraMap A S)).map E.toRingHom := by
    rw [Ideal.map_map,eq]
  let φ := Ideal.quotientEquiv _ _ E.toRingEquiv ideal
  let ψ := Lipman.adicCompletionQuotientRingEquiv m I
  obtain ⟨l,_⟩ := Lipman.completion_equiv_at_maximal q
  let L := Localization.AtPrime q
  have aligned : Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* PowerSeries k) := by
    refine ⟨l.symm.trans ?_⟩
    rw [← image]
    exact ψ.symm.trans (φ.symm.trans graph)
  obtain ⟨e⟩ := aligned
  let : IsNoetherianRing (AdicCompletion (R := L) (maximalIdeal L) L) := Lipman.isNoetherianRing_adicCompletion _
  have dim := IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries k)
  have ps : IsRegularLocalRing (PowerSeries k) :=
    (Singularity.Algebra.isRegularLocalRing_iff_isDiscreteValuationRing dim).mpr inferInstance
  refine ⟨q,inferInstance,under,(Lipman.FormalPointChart.regular_completion_iff L).mp
    (IsRegularLocalRing.of_ringEquiv e.symm),?_⟩
  rw [← Lipman.FormalPointChart.ringKrullDim_adicCompletion L,ringKrullDim_eq_of_ringEquiv e,dim]

end Resolution
