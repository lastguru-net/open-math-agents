import research.Resolution.NormalMixedCurveTermination
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Termination of a curve chart can be tested after localization at a
prime containing the two transverse parameters. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries

/-- No nonzero element of the ideal divides both translated coefficients
to the exponents needed to scale the cover coordinate. -/
def NoMixedScalingOn {R : Type*} [CommRing R] (p : ℕ) (I : Ideal R) (M F : R) : Prop :=
  ∀ d ∈ I, d ≠ 0 → ∀ b : R, ¬ (d^(p-1) ∣ M ∧ d^p ∣ F+b^p-M*b)

theorem noMixedScalingOn_of_normal {R : Type*} [CommRing R] [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (I : Ideal R) (proper : I ≠ ⊤) (M F : R)
    [IsDomain (AdjoinRoot (coverPolynomial p M F))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p M F))] :
    NoMixedScalingOn p I M F := by
  intro d hd nz b
  exact normal_mixed_excludes_translated_scaling p d b M F (mem_nonZeroDivisors_of_ne_zero nz)
    (fun unit => proper (I.eq_top_of_isUnit_mem hd unit))

theorem noMixedScalingOn_of_local_normal {R : Type*} [CommRing R] [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (P : Ideal R) [P.IsPrime] (M F : R)
    [IsDomain (AdjoinRoot (coverPolynomial p (algebraMap R (Localization.AtPrime P) M)
      (algebraMap R (Localization.AtPrime P) F)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (algebraMap R (Localization.AtPrime P) M)
      (algebraMap R (Localization.AtPrime P) F)))] : NoMixedScalingOn p P M F := by
  let L := Localization.AtPrime P
  let φ := algebraMap R L
  have inj : Function.Injective φ := IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
  let : CharP L p := charP_of_injective_ringHom inj p
  intro d mem nz b div
  have nonunit : ¬ IsUnit (φ d) := fun unit => (IsLocalization.AtPrime.isUnit_to_map_iff L P d).mp unit mem
  apply normal_mixed_excludes_translated_scaling p (φ d) (φ b) (φ M) (φ F)
    (mem_nonZeroDivisors_of_ne_zero (fun eq => nz (inj (eq.trans (map_zero φ).symm)))) nonunit
  exact ⟨by simpa only [map_pow] using map_dvd φ div.1,
    by simpa only [map_pow,map_sub,map_add,map_mul] using map_dvd φ div.2⟩

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k

omit [Fintype σ] [DecidableEq σ] in
/-- The maximal ideal supplies the obstruction for a normal formal cover. -/
theorem normal_curve_scaling_obstruction (p : ℕ) [Fact p.Prime] [CharP k p] (M F : S)
    [IsDomain (AdjoinRoot (coverPolynomial p M F))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p M F))] :
    ∃ I : Ideal S, (∀ l : σ, X l ∈ I) ∧ NoMixedScalingOn p I M F := by
  let : IsDomain S := NoZeroDivisors.to_isDomain _
  let : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  refine ⟨IsLocalRing.maximalIdeal S,fun l => ?_,
    noMixedScalingOn_of_normal p _ (IsLocalRing.maximalIdeal.isMaximal S).ne_top M F⟩
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,constantCoeff_X]
  exact not_isUnit_zero

/-- In a fixed chart the smooth parameter extracted from an infinite
run belongs to every ideal containing the two transverse variables. -/
theorem curve_termination_of_no_scaling (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : σ) (ij : i ≠ j) (a : ℕ → k) (M F t : ℕ → S)
    (I : Ideal S) (xi : X i ∈ I) (xj : X j ∈ I) (excludes : NoMixedScalingOn p I (M 0) (F 0)) :
    ¬ (∀ n, subst (centerVariable {i} j (fun _ => a n)) (M n)=X j^(p-1)*M (n+1) ∧
      subst (centerVariable {i} j (fun _ => a n)) (F n)=X j^p*(F (n+1)+(t n)^p-M (n+1)*t n)) := by
  intro steps
  let q := directionTail a 0
  let e := arcEquiv i j ij q
  obtain ⟨b,hm,hf⟩ := repeated_mixed_curve_scaling p i j ij a M F t (fun n => (steps n).1) (fun n => (steps n).2)
  have mem : e.symm (X i) ∈ I := by
    change substAlgHom (R := k) (arc_hasSubst i j (-q)) (X i) ∈ I
    rw [substAlgHom_apply,subst_X (arc_hasSubst i j _),arcVariable,if_pos rfl]
    exact I.add_mem xi (I.mul_mem_right _ xj)
  have nz : (X i : S) ≠ 0 := by
    intro z
    have := congrArg (coeff (Finsupp.single i 1) : S → k) z
    simp at this
  exact excludes _ mem (fun eq => nz (e.symm.injective (eq.trans (map_zero e.symm).symm))) b ⟨hm,hf⟩

end Resolution.ArtinSchreier
