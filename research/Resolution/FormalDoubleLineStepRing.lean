import research.Resolution.FormalDoubleLineSequence
import research.Resolution.CompletedArcKernel

/-! The structural ring map of a finite-direction formal double-line step. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
set_option maxHeartbeats 650000
universe u
variable (k : Type u) [Field k]

abbrev Surface (F : Series k) := Series k ⧸ Ideal.span {F}

private theorem transport_completed_chart {A D B : Type u} [CommRing A] [CommRing D] [CommRing B]
    {I : Ideal A} {t : A} (d : affineBlowUpAlgebra I t ≃+* D)
    (p : Ideal D) [p.IsPrime] [IsNoetherianRing D]
    (e : AdicCompletion (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) ≃+* B) :
    ∃ φ : A →+* B, IsCompletedBlowupChart φ I t ∧ ∀ a,
      φ a = e (AdicCompletion.of _ _ (algebraMap D (Localization.AtPrime p) (d (algebraMap _ _ a)))) := by
  let C := affineBlowUpAlgebra I t
  let L := Localization.AtPrime p
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing p.primeCompl L inferInstance
  let p₀ := p.comap d.toRingHom
  let l := Localization.localRingEquiv p₀ p d rfl
  let j := ((algebraMap D L).comp d.toRingHom).comp (algebraMap A C)
  let ψ := e.toRingHom.comp (algebraMap L (AdicCompletion (maximalIdeal L) L))
  refine ⟨ψ.comp j,⟨L,inferInstance,inferInstance,inferInstance,j,e,⟨p₀,inferInstance,l,RingHom.ext fun a => ?_⟩,rfl⟩,fun _ => rfl⟩
  exact Localization.localRingHom_to_map p₀ p d.toRingHom rfl (algebraMap _ C a)

/-- The substitution at a finite rational direction realizes the next normalized
hypersurface as the completion of a localized point-blowup chart. Its structural
map on arbitrary power series includes both changes of coordinates. -/
theorem finite_step_ring {F G : Series k} [IsLocalRing (Surface k F)]
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2) {r : k}
    (step : IsDoubleLineStep k F G (some r)) :
    ∃ (s : k) (φ : Surface k F →+* Surface k G),
      IsCompletedBlowupChart φ (maximalIdeal (Surface k F)) (surfaceProjection k F (X 0)) ∧
      ∀ f : Series k, φ (surfaceProjection k F f) =
        surfaceProjection k G (shear k 0 s (formalBlowupSubstitution k (shear k r 0 f))) := by
  obtain ⟨H,_,s,chart,_,_,rfl⟩ := step
  let T := shear k r 0
  let Q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have base : truncTotal 3 F = Q.equation := by simpa [Q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic Q.xx Q.xy Q.xz Q.yy Q.yz Q.zz ≠ 0 := by simp [Q,planeConic,MvPolynomial.X_ne_zero]
  have same : shiftedConic k Q r 0 = Q := by simp [Q,shiftedConic,TernaryConicCoefficients.form,ternaryConic_apply]
  have shifted := trunc_shear_of_tangent k F Q r 0 base
  rw [same] at shifted
  obtain ⟨H',p,hp,_,eq,_,E,hE⟩ := completed_double_point_chart_at_center k (T F) Q shifted nz rfl
  change formalBlowupSubstitution k (T F) = X 0^2*H at chart
  have xnz : (X 0 : Series k) ≠ 0 := by
    intro h
    have := congrArg (coeff (Finsupp.single (0 : Fin 3) 1) : Series k → k) h
    simp at this
  obtain rfl : H' = H := mul_left_cancel₀ (pow_ne_zero 2 xnz) (eq.symm.trans chart)
  let D' := surfaceChart k (T F)
  let := hp.isPrime
  let := chart_noetherian k
  let : IsNoetherianRing D' := isNoetherianRing_of_surjective _ _ (surfaceChartMap k (T F))
    (surfaceChartMap_surjective_of_double_point k (T F) Q shifted nz)
  obtain ⟨φ,hφ,values⟩ := transport_completed_chart (shearedChartEquiv k F r 0) p
    (E.trans (surfaceShear k H' 0 s))
  refine ⟨s,φ,?_,fun f => ?_⟩
  · rw [← map_maximalIdeal_of_surjective (surfaceProjection k F) Ideal.Quotient.mk_surjective]
    exact hφ
  · rw [values,shearedChartEquiv_coeff]
    exact (congrArg (surfaceShear k H' 0 s) (hE (T f))).trans
      (surfaceShear_coeff k H' 0 s (formalBlowupSubstitution k (T f)))

/-- The first coordinate stays fixed and the residue field map is onto. -/
theorem finite_step_local_map {F G : Series k} [IsLocalRing (Surface k F)] [IsLocalRing (Surface k G)]
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2) {r : k}
    (step : IsDoubleLineStep k F G (some r)) :
    ∃ (φ : Surface k F →+* Surface k G) (_ : IsLocalHom φ),
      IsCompletedBlowupChart φ (maximalIdeal (Surface k F)) (surfaceProjection k F (X 0)) ∧
      φ (surfaceProjection k F (X 0)) = surfaceProjection k G (X 0) ∧
      Function.Surjective (ResidueField.map φ) := by
  obtain ⟨s,φ,chart,values⟩ := finite_step_ring k initial step
  have keep : φ (surfaceProjection k F (X 0)) = surfaceProjection k G (X 0) := by
    simpa [shear_X,formalBlowupSubstitution_X] using values (X 0)
  have mem (A : Series k) [IsLocalRing (Surface k A)] :
      surfaceProjection k A (X 0) ∈ maximalIdeal (Surface k A) := by
    rw [← map_maximalIdeal_of_surjective (surfaceProjection k A) Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ (variable_mem k 0)
  have localMap : IsLocalHom φ := by
    apply ((local_hom_TFAE φ).out 2 0).mp
    rw [chart.exceptional (mem F),keep,Ideal.span_singleton_le_iff_mem]
    exact mem G
  refine ⟨φ,localMap,chart,keep,?_⟩
  intro b
  obtain ⟨a,rfl⟩ := residue_surjective (R := Surface k G) b
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  let c := constantCoeff f
  have scal : φ (surfaceProjection k F (C c)) = surfaceProjection k G (C c) := by
    have eqc : algebraMap k (Series k) c = C c := by simp [MvPowerSeries.algebraMap_apply]
    rw [← eqc]
    simpa only [(shear k r 0).commutes c,(formalBlowupSubstitution k).commutes c,
      (shear k 0 s).commutes c] using values (algebraMap k (Series k) c)
  refine ⟨residue _ (surfaceProjection k F (C c)),?_⟩
  rw [ResidueField.map_residue,scal]
  apply sub_eq_zero.mp
  rw [← map_sub,← map_sub,residue_eq_zero_iff,← map_maximalIdeal_of_surjective
    (surfaceProjection k G) Ideal.Quotient.mk_surjective]
  apply Ideal.mem_map_of_mem
  rw [mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff]
  simp [c]

end Resolution.Lipman.FormalPointChart
