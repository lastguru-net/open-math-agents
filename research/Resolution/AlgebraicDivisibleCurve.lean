import research.Resolution.PolynomialHasseCenter
import research.Resolution.DivisibleOrderPointOrCurve
import research.Resolution.AlgebraicOrderPCurve

/-! Algebraization of the improving formal curve for a polynomial pure
cover in any positive p-divisible prepared order. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Matrix PointTransform
open scoped Matrix
universe u v
variable {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- If point charts do not already lower the prepared order, one smooth
curve in the base does. It has polynomial equations and a translated
ordinate regular on a principal open neighborhood of the origin. -/
theorem algebraic_divisible_point_or_curve {m : ℕ} (pos : 0 < m) (hm : p ∣ m)
    (F : MvPolynomial (Fin 3) k) (ord : (prepared p (F : TernarySeries k)).order = m) :
    (∃ j, FiniteDividedPointImprovement.{u,v} p m j (F : TernarySeries k)) ∨
    ∃ (j : Fin 3) (e : TernarySeries k ≃ₐ[k] TernarySeries k) (P Q d b : MvPolynomial (Fin 3) k),
      DividedCurveCoordinates.{u,v} p m (F : TernarySeries k) j e ∧
      linearRow (P : TernarySeries k) ⨯₃ linearRow (Q : TernarySeries k) ≠ 0 ∧
      Ideal.span {(P : TernarySeries k),(Q : TernarySeries k)} =
        (Ideal.span (X '' (other j : Set (Fin 3)))).map e.symm.toRingHom ∧
      MvPolynomial.constantCoeff d ≠ 0 ∧ d^p*F-b^p ∈ Ideal.span {P,Q}^m := by
  obtain done | ⟨j,e,good⟩ := divisible_order_point_or_curve.{u,v} p hm (F : TernarySeries k) ord
  · exact Or.inl done
  obtain ⟨P,Q,ind,identify⟩ := divisible_polynomial_equimultiple_ideal p pos hm F ord
  obtain ⟨a,b,t,ca,cb,image,high⟩ := formal_curve_equimultiple_data p m (F : TernarySeries k) j e good.1
  have exactI := identify a b t ca cb high
  have gen : (Ideal.span {P,Q}^m).map MvPolynomial.coeToMvPowerSeries.ringHom = Ideal.span {a,b}^m := by
    rw [Ideal.map_pow,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    exact congrArg (·^m) exactI
  obtain ⟨d,b',unit,certificate⟩ := polynomial_ordinate_descent p _ F t (gen.symm ▸ high)
  exact Or.inr ⟨j,e,P,Q,d,b',good,ind,exactI.trans image.symm,unit,certificate⟩

end Resolution.Inseparable
