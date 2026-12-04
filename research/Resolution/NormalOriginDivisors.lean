import research.Resolution.DivisorialScalingDescent
import research.Resolution.LocalizedMonicCover

/-! Normality of the initial complete cover excludes all full-order
algebraic divisors passing through its closed point. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable IsLocalRing MvPowerSeries
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => TernarySeries k

theorem formal_origin_under : (maximalIdeal S).under A = RingHom.ker (MvPolynomial.constantCoeff : A →+* k) := by
  ext f
  change (f:S) ∈ maximalIdeal S ↔ MvPolynomial.constantCoeff f=0
  rw [mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not,
    ← coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe]
  rfl

/-- Every height-one polynomial prime through the closed point has
order below p for a normal mixed cover over the completed base. -/
theorem normal_formal_origin_excludes_divisors (p : ℕ) [Fact p.Prime] [CharP k p] (M F : A)
    [IsDomain (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    (Q : Ideal A) [Q.IsPrime] (atOrigin : Q ≤ RingHom.ker (MvPolynomial.constantCoeff : A →+* k))
    (one : Q.height=1) : ¬ HasMixedOrderAt p M F Q := by
  let : IsDomain S := NoZeroDivisors.to_isDomain _
  let : Module.Flat A S := Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv (Fin 3) k).toLinearEquiv
  rw [← formal_origin_under] at atOrigin
  obtain ⟨P,_,prime,lies⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Q) (q := (maximalIdeal S).under A) (maximalIdeal S) atOrigin
  let L := Localization.AtPrime Q
  let T := Localization.AtPrime P
  let i := algebraMap A S
  let l := algebraMap A L
  let r := algebraMap S T
  let h := Localization.localRingHom Q P i lies.over
  have hb (a : A) : h (l a)=r (i a) := Localization.localRingHom_to_map _ _ _ _ _
  have inj : Function.Injective h := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq Q.primeCompl h).mpr
    intro x y
    refine ⟨congrArg h,fun eq => ?_⟩
    change h (l x)=h (l y) at eq
    rw [hb,hb] at eq
    exact congrArg l (MvPolynomial.coe_inj.mp ((IsLocalization.injective T P.primeCompl_le_nonZeroDivisors) eq))
  let : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  let : CharP T p := charP_of_injective_ringHom (IsLocalization.injective T P.primeCompl_le_nonZeroDivisors) p
  let G := coverPolynomial p (M:S) (F:S)
  let : IsDomain (AdjoinRoot G) := ‹IsDomain (AdjoinRoot (coverPolynomial p (M:S) (F:S)))›
  let : IsIntegrallyClosed (AdjoinRoot G) := ‹IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:S) (F:S)))›
  have degree : G.degree ≠ 0 := by
    rw [(monic_coverPolynomial p (Fact.out : p.Prime).one_lt _ _).2]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have loc := normal_adjoinRoot_localize G (AdjoinRoot.of.injective_of_degree_ne_zero degree) P
  have poly : G.map r=coverPolynomial p (r (i M)) (r (i F)) := by simp [G,coverPolynomial]; rfl
  change IsDomain (AdjoinRoot (G.map r)) ∧ IsIntegrallyClosed (AdjoinRoot (G.map r)) at loc
  rw [poly] at loc
  let : IsDomain (AdjoinRoot (coverPolynomial p (r (i M)) (r (i F)))) := loc.1
  let : IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (r (i M)) (r (i F)))) := loc.2
  have good := noMixedScalingOn_of_normal p (maximalIdeal T) (maximalIdeal.isMaximal T).ne_top (r (i M)) (r (i F))
  apply not_hasMixedOrderAt_of_divisor_obstruction p M F Q one
  intro d hd nz b div
  change d^(p-1) ∣ l M ∧ d^p ∣ l F+b^p-l M*b at div
  apply good (h d) (map_nonunit h _ hd) (fun eq => nz (inj (eq.trans (map_zero h).symm))) (h b)
  exact ⟨by simpa only [map_pow,hb] using map_dvd h div.1,
    by simpa only [map_pow,map_sub,map_add,map_mul,hb] using map_dvd h div.2⟩

end Resolution.ArtinSchreier
