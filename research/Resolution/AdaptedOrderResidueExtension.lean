import research.Resolution.AdaptedOrderPointBlowup

/-! Residue field extension in purely inseparable point charts. The
prepared coefficient, boundary factor, and adapted order commute with
extension of the perfect residue field. This compares invariants even
when an exceptional direction is defined over a larger field. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform
variable {σ k K : Type*} [Field k] [Field K] (φ : k →+* K)

theorem order_map_field (f : MvPowerSeries σ k) : (map φ f).order = f.order := by
  refine le_antisymm (le_order fun d lt => ?_) (le_order_map φ)
  exact (map_eq_zero φ).mp ((coeff_map φ d f).symm.trans (coeff_of_lt_order lt))

theorem boundaryExponent_map_field (E : Finset σ) (f : MvPowerSeries σ k) :
    boundaryExponent E (map φ f) = boundaryExponent E f := by
  have supp : (map φ f).support = f.support := by
    ext d
    change φ (coeff d f) ≠ 0 ↔ coeff d f ≠ 0
    exact map_ne_zero φ
  simp only [boundaryExponent,supp]

theorem stripBoundary_map_field (E : Finset σ) (f : MvPowerSeries σ k) :
    stripBoundary E (map φ f) = map φ (stripBoundary E f) := by
  ext d
  change coeff (boundaryExponent E (map φ f)+d) (map φ f) = φ (coeff (boundaryExponent E f+d) f)
  rw [boundaryExponent_map_field,coeff_map]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] [PerfectField k] [PerfectField K]

theorem prepared_map_field (f : MvPowerSeries σ k) : prepared p (map φ f) = map φ (prepared p f) := by
  ext d
  rw [coeff_map]
  by_cases mult : d ∈ Set.range (fun e : σ →₀ ℕ => p • e)
  · obtain ⟨e,rfl⟩ := mult
    simp
  · rw [coeff_prepared_off_multiples p _ _ mult,coeff_prepared_off_multiples p _ _ mult,coeff_map]

theorem formalResidualOrder_map_field (E : Finset σ) (f : MvPowerSeries σ k) :
    formalResidualOrder p E (map φ f) = formalResidualOrder p E f := by
  change (stripBoundary E (prepared p (map φ f))).order = (stripBoundary E (prepared p f)).order
  rw [prepared_map_field,stripBoundary_map_field,order_map_field]

variable [Fintype σ]

omit [PerfectField k] [PerfectField K] in
theorem initialPolynomial_map_field (f : MvPowerSeries σ k) :
    initialPolynomial (map φ f) = MvPolynomial.map φ (initialPolynomial f) := by
  ext d
  rw [MvPolynomial.coeff_map,coeff_initialPolynomial,coeff_initialPolynomial,order_map_field,coeff_map]
  split_ifs <;> simp

variable [DecidableEq σ]

theorem formalOmega_map_field (E : Finset σ) (f : MvPowerSeries σ k) :
    formalOmega p E (map φ f) = formalOmega p E f := by
  classical
  let P := initialPolynomial (prepared p f)
  let Q := initialPolynomial (prepared p (map φ f))
  have q : Q = MvPolynomial.map φ P := by dsimp only [Q,P]; rw [prepared_map_field,initialPolynomial_map_field]
  have der (i : σ) : MvPolynomial.pderiv i Q ≠ 0 ↔ MvPolynomial.pderiv i P ≠ 0 := by
    rw [q,MvPolynomial.pderiv_map]
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective φ φ.injective))
  change (if ∃ i ∉ E, MvPolynomial.pderiv i Q ≠ 0 then formalResidualOrder p E (map φ f)-1
    else formalResidualOrder p E (map φ f)) =
    (if ∃ i ∉ E, MvPolynomial.pderiv i P ≠ 0 then formalResidualOrder p E f-1 else formalResidualOrder p E f)
  simp only [der,formalResidualOrder_map_field]

variable [DecidableEq K]

/-- At a point direction over an arbitrary perfect extension, the new
adapted order is at most the order in the original residue field. -/
theorem formalOmega_pointChart_extension (E : Finset σ) (j : σ) (a : σ → K)
    (f : MvPowerSeries σ k) (g t : MvPowerSeries σ K) (m : ℕ)
    (ord : (prepared p f).order = m) (hp : p ≤ m)
    (pull : subst (pointVariable j a) (map φ (prepared p f)) = X j^p*(g+t^p)) :
    formalOmega p (Singularity.blowupDivisor E j a) g ≤ formalOmega p E f := by
  rw [← formalOmega_map_field φ p E f]
  exact formalOmega_pointChart p E j a (map φ f) g t m
    (by rwa [prepared_map_field,order_map_field]) hp (by rwa [prepared_map_field])

/-- Moh's two bounds, measured against the coefficient before extending
the residue field of the original point. -/
theorem formalResidualOrder_pointChart_extension (E : Finset σ) (j : σ) (a : σ → K)
    (f : MvPowerSeries σ k) (g t : MvPowerSeries σ K) (m : ℕ)
    (ord : (prepared p f).order = m) (hp : p ≤ m)
    (pull : subst (pointVariable j a) (map φ (prepared p f)) = X j^p*(g+t^p)) :
    let E' := Singularity.blowupDivisor E j a
    formalResidualOrder p E' g ≤ formalResidualOrder p E f+1 ∧
      (¬ p ∣ m → formalResidualOrder p E' g ≤ formalResidualOrder p E f) := by
  have h := formalResidualOrder_pointChart p E j a (map φ f) g t m
    (by rwa [prepared_map_field,order_map_field]) hp (by rwa [prepared_map_field])
  simpa only [formalResidualOrder_map_field] using h

end Resolution.Inseparable
