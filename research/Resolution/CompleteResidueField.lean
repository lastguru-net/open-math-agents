import research.Resolution.CompleteLocalParameters
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.Tower

/-! Lift a finite separable residue field into the complete local algebra
and obtain power series coordinates over the actual residue field. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing Polynomial
universe u v
variable (k : Type u) [Field k] (A : Type v) [CommRing A] [IsLocalRing A]
    [Algebra k A] [IsAdicComplete (maximalIdeal A) A]
    [FiniteDimensional k (ResidueField A)] [Algebra.IsSeparable k (ResidueField A)]

/-- A complete local algebra with finite separable residue extension admits
a coefficient field over its original base field. -/
theorem finite_separable_residue_section :
    ∃ j : ResidueField A →ₐ[k] A, ∀ b, residue A (j b) = b := by
  let pb := Field.powerBasisOfFiniteOfSeparable k (ResidueField A)
  let p := minpoly k pb.gen
  have int : IsIntegral k pb.gen := Algebra.IsSeparable.isIntegral k _
  have orig : aeval pb.gen p = 0 := minpoly.aeval k _
  have der : aeval pb.gen p.derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k pb.gen).aeval_derivative_ne_zero orig
  let : HenselianLocalRing A := {
    is_henselian := fun f hf a h₁ h₂ =>
      HenselianRing.is_henselian f hf a h₁ (h₂.map (Ideal.Quotient.mk (maximalIdeal A))) }
  let P := p.map (algebraMap k A)
  have root : aeval pb.gen P = 0 := by
    simpa only [P,aeval_map_algebraMap] using orig
  have simple : aeval pb.gen P.derivative ≠ 0 := by
    simpa only [P,derivative_map,aeval_map_algebraMap] using der
  have lift : ∀ f : Polynomial A, f.Monic → ∀ b : ResidueField A, aeval b f = 0 →
      aeval b f.derivative ≠ 0 → ∃ a : A, f.IsRoot a ∧ residue A a = b :=
    ((HenselianLocalRing.TFAE A).out 0 1).mp (inferInstance : HenselianLocalRing A)
  obtain ⟨a,ha,red⟩ := lift P ((minpoly.monic int).map _) pb.gen root simple
  have zero : aeval a p = 0 := by
    simpa only [P,IsRoot.def,eval_map_algebraMap] using ha
  let j := pb.lift a zero
  let π := Ideal.Quotient.mkₐ k (maximalIdeal A)
  have sec : π.comp j = AlgHom.id k (ResidueField A) := by
    apply pb.algHom_ext
    change residue A (pb.lift a zero pb.gen) = pb.gen
    rw [pb.lift_gen,red]
  exact ⟨j,fun b => DFunLike.congr_fun sec b⟩

/-- At a closed point with separable residue field, n generators of the
maximal ideal give formal coordinates whenever the dimension is n. -/
theorem complete_local_residue_coordinates {n : ℕ} (x : Fin n → A)
    (gen : Ideal.span (Set.range x) = maximalIdeal A) (dim : ringKrullDim A = n) :
    ∃ e : MvPowerSeries (Fin n) (ResidueField A) ≃+* A,
      (∀ b, residue A (e (MvPowerSeries.C b)) = b) ∧
      (∀ a : k, e (MvPowerSeries.C (algebraMap k (ResidueField A) a)) = algebraMap k A a) ∧
      ∀ i, e (MvPowerSeries.X i) = x i := by
  obtain ⟨j,hj⟩ := finite_separable_residue_section k A
  let := j.toRingHom.toAlgebra
  have sur : Function.Surjective ((residue A).comp (algebraMap (ResidueField A) A)) :=
    fun b => ⟨b,hj b⟩
  obtain ⟨e,coef,vars⟩ := complete_local_parameter_equiv (ResidueField A) A x gen sur dim
  exact ⟨e,fun b => (congrArg (residue A) (coef b)).trans (hj b),
    fun a => (coef _).trans (j.commutes a),vars⟩

end Resolution.Lipman
