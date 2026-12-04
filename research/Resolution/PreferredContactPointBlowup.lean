import research.Resolution.TwoContactPreferredChart
import research.Resolution.TwoDirectionPointBlowup
import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Membership

/-! The preferred chart is an open in the actual blowup containing all
full-order exceptional primes. On it one rational point is possible,
and the two transverse contact equations persist. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.ContactSurface IsLocalRing AlgebraicGeometry MvPolynomial
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => MvPowerSeries (Fin 3) k

/-- Two polynomial contacts with normalized independent transverse derivatives. -/
def HasTransverseContacts (p : ℕ) (g : A) (H : Fin 2 → A) : Prop :=
  (∀ i, H i∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g})) ∧
  ∀ i l : Fin 2, constantCoeff (pderiv l.castSucc (H i))=if i=l then 1 else 0

def contactSlopes (H : Fin 2 → A) : Fin 3 → k := Fin.lastCases 0 fun i => -constantCoeff (pderiv 2 (H i))

/-- The point ideal generator coming from the i-th base coordinate. -/
abbrev coverPointGenerator (p : ℕ) (g F : A) (r : k) (i : Fin 3) :
    (ordinateCurveIdeal (idealOfVars (Fin 3) k) 1 (-C r)).map (AdjoinRoot.mk (coverPolynomial p g F)) :=
  ⟨_,Ideal.mem_map_of_mem _ ((le_sup_left : (idealOfVars (Fin 3) k).map Polynomial.C≤
    ordinateCurveIdeal (idealOfVars (Fin 3) k) 1 (-C r)) (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i))))⟩

/-- Every full-order exceptional point seen in any base chart belongs to
the open of the third chart in the blowup of the cover itself. -/
theorem full_order_in_preferred_open (p : ℕ) [Fact p.Prime] [CharP k p] (g F : A) (r : k)
    (H : Fin 2 → A) (frame : HasTransverseContacts p g H)
    (along : g∈(idealOfVars (Fin 3) k)^(p-1)) (j : Fin 3) (t : Fin 3 → k) (g' F' : A)
    (div : Singularity.pointChart j t g=X j^(p-1)*g') (model : IsTranslatedPolynomialPointChart p g F r j t g' F') :
    let a := coverPointGenerator p g F r
    let J := (ordinateCurveIdeal (idealOfVars (Fin 3) k) 1 (-C r)).map (AdjoinRoot.mk (coverPolynomial p g F))
    let f' := coverPolynomial p g' F'
    let f := coverPolynomial p g F
    let β := algebraMap (AdjoinRoot f) (affineBlowUpAlgebra J (a j))
    ∃ E : affineBlowUpAlgebra J (a j) ≃+* AdjoinRoot f',
      (∀ w : A, E (β (AdjoinRoot.of f w))=AdjoinRoot.of f' (Singularity.pointChart j t w)) ∧
      E (β (AdjoinRoot.mk f (Polynomial.X-Polynomial.C (C r))))=AdjoinRoot.of f' (X j)*AdjoinRoot.root f' ∧
      ∀ q : PrimeSpectrum (AdjoinRoot f'),
      let Q := q.asIdeal.comap (AdjoinRoot.mk f')
      Polynomial.C (X j)∈Q →
      algebraMap _ (Localization.AtPrime Q) f'∈(maximalIdeal (Localization.AtPrime Q))^p →
      affineBlowUp.chart J (a j) (PrimeSpectrum.comap E.toRingHom q)∈(affineBlowUp.chart J (a 2)).opensRange := by
  intro a J f' f γ
  obtain ⟨E₀,coeff,ord⟩ := model
  let E : affineBlowUpAlgebra J (a j) ≃+* AdjoinRoot f' := E₀
  refine ⟨E,coeff,ord,?_⟩
  intro q Q exc high
  let B := affineBlowUpAlgebra J (a j)
  let β := algebraMap (AdjoinRoot (coverPolynomial p g F)) B
  let b := affineBlowUpAlgebra.ratio J (a j) (a 2)
  have gen (i : Fin 3) : E (β (a i))=AdjoinRoot.of f' (Singularity.pointChart j t (X i)) := coeff _
  have pivot : E (β (a j))=AdjoinRoot.of f' (X j) := (gen j).trans (congrArg _ (Singularity.pointChart_X_self j t))
  have ratio : E b=AdjoinRoot.of f' (directionCoordinate j t 2) := by
    apply E.symm.injective
    rw [E.symm_apply_apply]
    apply (mul_cancel_left_mem_nonZeroDivisors (affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors (I := J) (a := (a j).val))).mp
    change β (a j)*b=β (a j)*E.symm _
    rw [← algebraMap_eq_mul_ratio J (a j) (a 2)]
    apply E.injective
    rw [gen,map_mul,pivot,E.apply_symm_apply,← map_mul]
    congr 1
    by_cases h : (2:Fin 3)=j
    · subst j; simp [directionCoordinate,Singularity.pointChart_X_self]
    · simp [directionCoordinate,h,Singularity.pointChart_X_of_ne _ h]
  have inside : PrimeSpectrum.comap E.toRingHom q∈PrimeSpectrum.basicOpen b := by
    change E b∉q.asIdeal
    rw [ratio]
    exact (two_contact_preferred_chart p j t g g' F' H along frame.1 frame.2 div Q exc high).1
  let x : Spec (.of B) := PrimeSpectrum.comap E.toRingHom q
  change x∈(affineBlowUp.chart J (a j)) ⁻¹ᵁ (affineBlowUp.chart J (a 2)).opensRange
  rw [affineBlowUp.chart_preimage_chart]
  exact inside

/-- In coordinates centered at the forced base slope the two transformed
contacts remain transverse. Every full-order exceptional prime in that
chart is the specified rational point. -/
theorem preferred_point_successor [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (g F : A) (r : k)
    (H : Fin 2 → A) (frame : HasTransverseContacts p g H)
    (power : coverPolynomial p (g:S) (F:S)∈(LocalPolynomialOrder.center (maximalIdeal S) (MvPowerSeries.C r))^p) :
    let t := contactSlopes H
    ∃ (g' F' : A) (H' : Fin 2 → A), IsTranslatedPolynomialPointChart p g F r 2 t g' F' ∧
      Singularity.pointChart 2 t g=X 2^(p-1)*g' ∧
      Singularity.pointChart 2 t (F-(-C r)^p+g*(-C r))=X 2^p*F' ∧
      (∀ i, Singularity.pointChart 2 t (H i)=X 2*H' i) ∧ HasTransverseContacts p g' H' ∧
      ∀ (Q : Ideal (Polynomial A)) [Q.IsPrime], Polynomial.C (X (2:Fin 3))∈Q →
        algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g' F')∈(maximalIdeal (Localization.AtPrime Q))^p →
        let b := (frobeniusEquiv k p).symm (-constantCoeff F')
        Q=RingHom.ker (constantCoeff.comp (Polynomial.evalRingHom (C b : A))) := by
  intro t
  obtain ⟨g',F',div,con,model⟩ := translated_polynomial_point_chart_model p g F r 2 t power
  have hp := (Fact.out : p.Prime).one_lt
  have along : g∈(idealOfVars (Fin 3) k)^(p-1) := by simpa using (point_order_coefficients p g F r power).1
  choose H' pull cert using fun i => polynomial_point_contact (p-1) (by omega) 2 t g (H i) g' along (frame.1 i) div
  refine ⟨g',F',H',model,div,con,pull,⟨cert,fun i l => ?_⟩,fun Q _ exc high => ?_⟩
  · exact ((point_surface_jet 2 t _ _ (pull i)).2 _ (Fin.castSucc_ne_last l)).trans (frame.2 i l)
  · let P := Q.comap Polynomial.C
    have hits := (two_contact_preferred_chart p 2 t g g' F' H along frame.1 frame.2 div Q exc high).2
    apply prime_at_rational_origin p g' F' Q (Ideal.span_le.mpr ?_) high
    rintro _ ⟨i,rfl⟩
    refine Fin.lastCases exc (fun l => ?_) i
    have h := hits l
    have ne : l.castSucc≠(2:Fin 3) := Fin.castSucc_ne_last l
    change directionCoordinate 2 t l.castSucc+directionCoordinate 2 t 2*C (constantCoeff (pderiv 2 (H l)))∈P at h
    change X l.castSucc∈P
    simpa [directionCoordinate,ne,contactSlopes,t,add_assoc] using h

end Resolution.ArtinSchreier
