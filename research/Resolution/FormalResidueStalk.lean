import research.Resolution.FormalChartCoefficientExtension
import research.Resolution.ExceptionalResidueFinite
import research.Resolution.ResiduePointTransport
import research.Resolution.NoetherianCompletion

/-! A closed exceptional point on a formal surface chart can be tested at
its own direction over its residue field, with the same completed stalk. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
open scoped TensorProduct
set_option maxHeartbeats 650000

private def stalkToLocalization (k : Type*) [Field k] (F : Series k) (p : PrimeSpectrum (surfaceChart k F)) :
    chartStalk k F p ≃+* Localization.AtPrime p.asIdeal :=
  let π := surfaceProjection k F
  let J := (maximalIdeal (Series k)).map π
  let a : J := ⟨π (X 0),Ideal.mem_map_of_mem π (variable_mem k 0)⟩
  openChartStalk (B := surfaceChart k F) (affineBlowUp.chart J a) p

private theorem regular_iff_of_completed_equiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    (e : AdicCompletion (maximalIdeal R) R ≃+* AdicCompletion (maximalIdeal S) S) :
    IsRegularLocalRing R ↔ IsRegularLocalRing S := by
  let := isNoetherianRing_adicCompletion (maximalIdeal R)
  let := isNoetherianRing_adicCompletion (maximalIdeal S)
  rw [← regular_completion_iff R,← regular_completion_iff S]
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e,fun _ => IsRegularLocalRing.of_ringEquiv e.symm⟩

private theorem transport_stalk_comparison {A B R S : Type*}
    [CommRing A] [CommRing B] [CommRing R] [CommRing S]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing R] [IsLocalRing S]
    [IsNoetherianRing R] [IsNoetherianRing S]
    (s : A ≃+* R) (t : B ≃+* S)
    (E : AdicCompletion (maximalIdeal R) R ≃+* AdicCompletion (maximalIdeal S) S) :
    Nonempty (AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B) ∧
      (IsRegularLocalRing A ↔ IsRegularLocalRing B) := by
  obtain ⟨a⟩ := completion_local_equiv s
  obtain ⟨b⟩ := completion_local_equiv t
  have reg := regular_iff_of_completed_equiv E
  refine ⟨⟨(a.trans E).trans b.symm⟩, ?_⟩
  constructor
  · intro _
    let := reg.mp (IsRegularLocalRing.of_ringEquiv s)
    exact IsRegularLocalRing.of_ringEquiv t.symm
  · intro _
    let := reg.mpr (IsRegularLocalRing.of_ringEquiv t)
    exact IsRegularLocalRing.of_ringEquiv s.symm

private theorem noetherian_chart_localization (k : Type*) [Field k] (F : Series k)
    (p : Ideal (surfaceChart k F)) [p.IsPrime] : IsNoetherianRing (Localization.AtPrime p) := by
  let : IsNoetherianRing (surfaceChart k F) := isNoetherianRing_affineBlowUpAlgebra _ _
  exact IsLocalization.isNoetherianRing p.primeCompl _ inferInstance

private theorem compare_chart_stalks {k K : Type*} [Field k] [Field K] (F : Series k) (G : Series K)
    (p : PrimeSpectrum (surfaceChart k F)) (z : PrimeSpectrum (surfaceChart K G))
    (E : AdicCompletion (R := Localization.AtPrime p.asIdeal) (maximalIdeal (Localization.AtPrime p.asIdeal)) (Localization.AtPrime p.asIdeal) ≃+*
      AdicCompletion (R := Localization.AtPrime z.asIdeal) (maximalIdeal (Localization.AtPrime z.asIdeal)) (Localization.AtPrime z.asIdeal)) :
    Nonempty (AdicCompletion (maximalIdeal (chartStalk k F p)) (chartStalk k F p) ≃+*
      AdicCompletion (maximalIdeal (chartStalk K G z)) (chartStalk K G z)) ∧
      (IsRegularLocalRing (chartStalk k F p) ↔ IsRegularLocalRing (chartStalk K G z)) := by
  let := noetherian_chart_localization k F p.asIdeal
  let := noetherian_chart_localization K G z.asIdeal
  exact transport_stalk_comparison (stalkToLocalization k F p) (stalkToLocalization K G z) E

/-- The structural map to the residue field, using the algebra structure
on the surface chart induced by the hypersurface. -/
def residueCoefficientMap (k : Type*) [Field k] (F : Series k) (p : Ideal (surfaceChart k F))
    [p.IsPrime] : k →+* p.ResidueField :=
  letI := chartAlgebra k F
  algebraMap k p.ResidueField

theorem chartFieldMap_eq_residueCoefficientMap (k : Type*) [Field k] (F : Series k)
    (p : Ideal (surfaceChart k F)) [p.IsPrime] : chartFieldMap k F p = residueCoefficientMap k F p := by
  let D := surfaceChart k F
  let : Algebra k D := chartAlgebra k F
  apply RingHom.ext
  intro a
  change algebraMap D p.ResidueField (surfaceChartMap k F (coeffMap k (C a))) = algebraMap k p.ResidueField a
  rw [surfaceChartMap_coeff,IsScalarTower.algebraMap_apply k D p.ResidueField]
  rfl

/-- There is a closed point at the specified direction on the extended
chart with the same completed stalk and the same regularity as the source. -/
def HasLiftAtDirection {k K : Type*} [Field k] [Field K] (F : Series k) (G : Series K)
    (p : PrimeSpectrum (surfaceChart k F)) (r s : K) : Prop :=
  ∃ z : PrimeSpectrum (surfaceChart K G), z.asIdeal.IsMaximal ∧
    z.asIdeal.comap (surfaceChartMap K G) = centerAt K r s ∧
    Nonempty (AdicCompletion (maximalIdeal (chartStalk k F p)) (chartStalk k F p) ≃+*
      AdicCompletion (maximalIdeal (chartStalk K G z)) (chartStalk K G z)) ∧
    (IsRegularLocalRing (chartStalk k F p) ↔ IsRegularLocalRing (chartStalk K G z))

private theorem lift_of_residue_prime {k K : Type*} [Field k] [Field K] (F : Series k) (G : Series K)
    (p : PrimeSpectrum (surfaceChart k F)) (r s : K) (Q : Ideal (surfaceChart K G)) (hQ : Q.IsMaximal)
    (above : Q.comap (surfaceChartMap K G) = centerAt K r s)
    (E : AdicCompletion (R := Localization.AtPrime p.asIdeal) (maximalIdeal (Localization.AtPrime p.asIdeal)) (Localization.AtPrime p.asIdeal) ≃+*
      AdicCompletion (R := Localization.AtPrime Q) (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)) :
    HasLiftAtDirection F G p r s := by
  let z : PrimeSpectrum (surfaceChart K G) := ⟨Q,hQ.isPrime⟩
  exact ⟨z,hQ,above,compare_chart_stalks F G p z E⟩

/-- A closed exceptional point of any formal double point over a perfect
field has a rational lift to the chart of the extended equation over its
residue field. Both completed scheme stalks and their regularity agree. -/
theorem closed_exceptional_stalk_over_residue (k : Type*) [Field k] [PerfectField k] (F : Series k)
    (q : TernaryConicCoefficients k) (tangent : truncTotal 3 F = q.equation)
    (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0)
    (p : PrimeSpectrum (surfaceChart k F)) [p.asIdeal.IsMaximal]
    (through : surfaceChartMap k F (parameter k) ∈ p.asIdeal) :
    HasLiftAtDirection F (MvPowerSeries.map (chartFieldMap k F p.asIdeal) F) p
      (chartValue k F p.asIdeal (ratio k 1)) (chartValue k F p.asIdeal (ratio k 2)) := by
  let D := surfaceChart k F
  let K := p.asIdeal.ResidueField
  let : Algebra k D := chartAlgebra k F
  let ρ := algebraMap k K
  let v := chartValue k F p.asIdeal
  have rho : chartFieldMap k F p.asIdeal = ρ := chartFieldMap_eq_residueCoefficientMap k F p.asIdeal
  have fin := (finite_exceptional_residue k F q tangent nz p.asIdeal through).2
  rw [rho] at fin
  let dimK : FiniteDimensional k K := RingHom.finite_algebraMap.mp fin
  let F' := MvPowerSeries.map ρ F
  let T := surfaceChart K F'
  let j := surfaceChartMap k F
  let j' := surfaceChartMap K F'
  have extension := @finite_surface_chart_extension k K _ _ _ dimK F
  let e := extension.choose
  have hs := extension.choose_spec.1
  have hr := extension.choose_spec.2.1
  have hc := extension.choose_spec.2.2
  have lift := residue_point_on_extension k D T p.asIdeal e
  let w := lift.choose
  have hw := lift.choose_spec.1
  have point := lift.choose_spec.2
  let Q := point.choose
  let hQ : Q.IsMaximal := point.choose_spec.choose
  have ker : Q = RingHom.ker w := point.choose_spec.choose_spec.1
  let E := Classical.choice point.choose_spec.choose_spec.2
  let u := w.comp j'
  have coeff (c : K) : u (coeffMap K (C c)) = c := by
    exact (congrArg w (hc c).symm).trans ((hw 1 c).trans (by rw [map_one,one_mul]))
  have ratioVal (i : Fin 3) : u (ratio K i) = v (ratio k i) := by
    exact (congrArg w (hr i).symm).trans ((hw _ 1).trans (mul_one _))
  have exc : u (parameter K) = 0 := by
    have eq : e (j (parameter k) ⊗ₜ[k] 1) = j' (parameter K) := by simpa [parameter] using hs (X 0)
    exact (congrArg w eq.symm).trans ((hw _ 1).trans
      ((mul_one _).trans (Ideal.algebraMap_residueField_eq_zero.mpr through)))
  have center := kernel_at_direction K u exc coeff
  have coords := congrArg₂ (centerAt K) (ratioVal 1) (ratioVal 2)
  have above : Q.comap j' = centerAt K (v (ratio k 1)) (v (ratio k 2)) := by
    exact (congrArg (Ideal.comap j') ker).trans (center.trans coords)
  have H := @lift_of_residue_prime k K _ _ F F' p _ _ Q hQ above E
  let liftFor (φ : k →+* K) := HasLiftAtDirection F (MvPowerSeries.map φ F) p (v (ratio k 1)) (v (ratio k 2))
  exact (congrArg liftFor rho).mpr H

end Resolution.Lipman.FormalPointChart
