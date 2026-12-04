import research.Resolution.MixedCoordinatePersistence
import research.Resolution.CurveArcPreparation
import research.Resolution.ScaledCoverNormality
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! A normal mixed cover cannot have an infinite succession of equimultiple
curve transforms in a fixed base chart. The rational direction and the
translation of the ordinate may change at every step. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform

/-- Translation of the cover coordinate preserves the actual quotient ring. -/
def coverTranslationEquiv {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (M F b : R) : AdjoinRoot (coverPolynomial p M F) ≃+*
      AdjoinRoot (coverPolynomial p M (F+b^p-M*b)) := by
  let e := (Polynomial.taylorEquiv b).toRingEquiv
  apply Ideal.quotientEquiv _ _ e
  rw [Ideal.map_span,Set.image_singleton]
  congr 2
  change _ = Polynomial.taylor b (coverPolynomial p M F)
  simp only [coverPolynomial,map_add,map_sub,Polynomial.taylor_X_pow,Polynomial.taylor_mul,
    Polynomial.taylor_C,Polynomial.taylor_X,add_pow_char,map_mul,map_pow]
  ring

/-- Even after an arbitrary translation, a regular nonunit cannot divide
the two coefficients to exponents p−1 and p in a normal mixed cover. -/
theorem normal_mixed_excludes_translated_scaling {R : Type*} [CommRing R] [Nontrivial R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (a b M F : R) (reg : a ∈ nonZeroDivisors R)
    (nonunit : ¬ IsUnit a) [IsDomain (AdjoinRoot (coverPolynomial p M F))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p M F))] :
    ¬ (a^(p-1) ∣ M ∧ a^p ∣ F+b^p-M*b) := by
  let E := coverTranslationEquiv p M F b
  let : IsDomain (AdjoinRoot (coverPolynomial p M (F+b^p-M*b))) := E.symm.injective.isDomain E.symm.toRingHom
  let : IsIntegrallyClosed (AdjoinRoot (coverPolynomial p M (F+b^p-M*b))) := IsIntegrallyClosed.of_equiv E
  exact normal_mixed_cover_excludes_scaling p (Fact.out : p.Prime).one_lt a M _ reg nonunit

open MvPowerSeries
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- An infinite translated mixed curve sequence produces a full common
scaling of the initial cover by a smooth nonunit base parameter. -/
theorem repeated_mixed_curve_scaling (p : ℕ) [Fact p.Prime] [CharP k p] (i j : σ) (ij : i ≠ j)
    (a : ℕ → k) (M F t : ℕ → MvPowerSeries σ k)
    (linear : ∀ n, subst (centerVariable {i} j (fun _ => a n)) (M n)=X j^(p-1)*M (n+1))
    (constant : ∀ n, subst (centerVariable {i} j (fun _ => a n)) (F n)=
      X j^p*(F (n+1)+(t n)^p-M (n+1)*t n)) :
    let e := arcEquiv i j ij (directionTail a 0)
    ∃ b : MvPowerSeries σ k, (e.symm (X i))^(p-1) ∣ M 0 ∧
      (e.symm (X i))^p ∣ F 0+b^p-M 0*b := by
  let e n := arcEquiv i j ij (directionTail a n)
  have fixed (n : ℕ) : e n (X j)=X j := by
    rw [arcEquiv_apply,subst_X (arc_hasSubst i j _),arcVariable,if_neg ij.symm]
  have commute (n : ℕ) (g : MvPowerSeries σ k) : subst (chartVariable {i} j) (e n g)=
      e (n+1) (subst (centerVariable {i} j (fun _ => a n)) g) := by
    simp only [e,arcEquiv_apply,arc_chart i j ij a n]
  have ml (n : ℕ) : subst (chartVariable {i} j) (e n (M n))=X j^(p-1)*e (n+1) (M (n+1)) := by
    rw [commute,linear,map_mul,map_pow,fixed]
  have fc (n : ℕ) : subst (chartVariable {i} j) (e n (F n))=
      X j^p*(e (n+1) (F (n+1))+(e (n+1) (t n))^p-e (n+1) (M (n+1))*e (n+1) (t n)) := by
    rw [commute,constant,map_mul,map_pow,fixed,map_sub,map_add,map_pow,map_mul]
  obtain ⟨b,all⟩ := mixed_coordinate_persistence p {i} (Finset.singleton_nonempty i) j
    (by simpa using ij.symm) _ _ _ ml fc
  obtain ⟨_,mh,fh⟩ := all 0
  simp only [Finset.coe_singleton,Set.image_singleton,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at mh fh
  refine ⟨(e 0).symm (b 0),?_,?_⟩
  · simpa only [map_pow,AlgEquiv.symm_apply_apply] using map_dvd (e 0).symm mh
  · simpa only [map_pow,map_sub,map_add,map_mul,AlgEquiv.symm_apply_apply] using map_dvd (e 0).symm fh

/-- For a normal initial power-series cover the two exceptional divisions
cannot continue forever, even with arbitrary rational slopes and arbitrary
ordinate translations in the successive charts. -/
theorem normal_mixed_curve_termination (p : ℕ) [Fact p.Prime] [CharP k p] (i j : σ) (ij : i ≠ j)
    (a : ℕ → k) (M F t : ℕ → MvPowerSeries σ k)
    [IsDomain (AdjoinRoot (coverPolynomial p (M 0) (F 0)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M 0) (F 0)))] :
    ¬ (∀ n, subst (centerVariable {i} j (fun _ => a n)) (M n)=X j^(p-1)*M (n+1) ∧
      subst (centerVariable {i} j (fun _ => a n)) (F n)=X j^p*(F (n+1)+(t n)^p-M (n+1)*t n)) := by
  intro steps
  let e := arcEquiv i j ij (directionTail a 0)
  obtain ⟨b,linear,constant⟩ := repeated_mixed_curve_scaling p i j ij a M F t (fun n => (steps n).1) (fun n => (steps n).2)
  have nz : (X i : MvPowerSeries σ k) ≠ 0 := by
    intro z
    have := congrArg (coeff (Finsupp.single i 1) : MvPowerSeries σ k → k) z
    simp at this
  have reg : e.symm (X i) ∈ nonZeroDivisors _ := mem_nonZeroDivisors_of_ne_zero (fun eq => nz (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  have nu : ¬ IsUnit (e.symm (X i)) := by
    intro unit
    have val := unit.map e.toRingHom
    change IsUnit (e (e.symm (X i))) at val
    rw [e.apply_symm_apply,isUnit_iff_constantCoeff,constantCoeff_X] at val
    exact not_isUnit_zero val
  let : CharP (MvPowerSeries σ k) p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  exact normal_mixed_excludes_translated_scaling p _ b (M 0) (F 0) reg nu ⟨linear,constant⟩

end Resolution.ArtinSchreier
