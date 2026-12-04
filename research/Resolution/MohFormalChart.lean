import research.Resolution.Cases.Singularity.Threefold.Moh.Bound
import research.Resolution.InseparablePointTransform

/-! Comparison of Moh's polynomial residual order with preparation in
the completed local ring of a rational point blowup chart. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

theorem point_hasSubst (j : σ) (a : σ → k) : HasSubst (pointVariable j a) :=
  ⟨fun i => by by_cases hi : i = j <;> simp [pointVariable,hi], fun _ => Set.toFinite _⟩

theorem coe_pointChart (j : σ) (a : σ → k) (F : MvPolynomial σ k) :
    ((Singularity.pointChart j a F : MvPolynomial σ k) : MvPowerSeries σ k) =
      subst (pointVariable j a) (F : MvPowerSeries σ k) := by
  have hs := point_hasSubst j a
  induction F using MvPolynomial.induction_on with
  | C c => simp [Singularity.pointChart,subst_C]
  | add f g hf hg => rw [map_add,MvPolynomial.coe_add,MvPolynomial.coe_add,subst_add hs,hf,hg]
  | mul_X f i ih =>
    rw [map_mul,MvPolynomial.coe_mul,MvPolynomial.coe_mul,subst_mul hs,ih,MvPolynomial.coe_X,subst_X hs]
    congr 1
    by_cases hi : i=j <;> simp [Singularity.pointChart,pointVariable,hi,mul_comm]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

omit [Fintype σ] [DecidableEq σ] in
theorem prepared_coe (F : MvPolynomial σ k) :
    prepared p (F : MvPowerSeries σ k) = (Singularity.cleanPart p F : MvPowerSeries σ k) := by
  classical
  ext d
  rw [MvPolynomial.coeff_coe,Singularity.coeff_cleanPart]
  by_cases inRange : d ∈ Set.range (fun e : σ →₀ ℕ => p • e)
  · obtain ⟨e,rfl⟩ := inRange
    rw [if_pos ((multiple_iff p _).mp ⟨e,rfl⟩),coeff_prepared_multiple]
  · have nd : ¬ ∀ i, p ∣ d i := by
      intro dvd
      obtain ⟨e,he⟩ := (multiple_iff p _).mpr dvd
      exact inRange ⟨e,he.symm⟩
    rw [if_neg nd,coeff_prepared_off_multiples p _ _ inRange,MvPolynomial.coeff_coe]

/-- Exponents of the common exceptional monomial of a coefficient. -/
def boundaryExponent (E : Finset σ) (f : MvPowerSeries σ k) : σ →₀ ℕ :=
  ∑ i ∈ E, Finsupp.single i (sInf ((fun d : σ →₀ ℕ => d i) '' f.support))

/-- Order after removing the boundary monomial from the prepared coefficient. -/
def formalResidualOrder (E : Finset σ) (f : MvPowerSeries σ k) : ℕ∞ :=
  let g := prepared p f
  MvPowerSeries.order (σ := σ) (R := k) (fun d => coeff (boundaryExponent E g + d) g)

omit [Fintype σ] [DecidableEq σ] in
theorem formalResidualOrder_coe (E : Finset σ) (F : MvPolynomial σ k) :
    formalResidualOrder p E (F : MvPowerSeries σ k) = Singularity.residualOrderAlong E p F := by
  let G := Singularity.cleanPart p F
  have supp : (G : MvPowerSeries σ k).support = (G.support : Set (σ →₀ ℕ)) := by
    ext d
    exact MvPolynomial.mem_support_iff.symm
  have m : boundaryExponent E (G : MvPowerSeries σ k) = Singularity.divisorExponent E G := by
    rw [boundaryExponent,Singularity.divisorExponent,supp]
  rw [formalResidualOrder,prepared_coe,Singularity.residualOrderAlong,Singularity.ord]
  apply congrArg MvPowerSeries.order
  ext d
  change MvPowerSeries.coeff (boundaryExponent E (G : MvPowerSeries σ k)+d) (G : MvPowerSeries σ k) =
    MvPowerSeries.coeff d ((Singularity.residualFactor E G : MvPolynomial σ k) : MvPowerSeries σ k)
  rw [m,MvPolynomial.coeff_coe,MvPolynomial.coeff_coe,Singularity.residualFactor,MvPolynomial.coeff_divMonomial]

/-- For a polynomial coefficient of a degree-p purely inseparable cover,
Moh's one-step bound continues to hold after an arbitrary formal
translation in the divided point chart. If p does not divide the old
prepared order, even an increase by one is excluded. -/
theorem formalResidualOrder_pointChart_polynomial [DecidableEq k]
    (E : Finset σ) (j : σ) (a : σ → k) (F : MvPolynomial σ k) (g t : MvPowerSeries σ k)
    (m : ℕ) (ord : (prepared p (F : MvPowerSeries σ k)).order = m) (hp : p ≤ m)
    (pull : subst (pointVariable j a) (prepared p (F : MvPowerSeries σ k)) = X j^p*(g+t^p)) :
    let E' := Singularity.blowupDivisor E j a
    formalResidualOrder p E' g ≤ formalResidualOrder p E (F : MvPowerSeries σ k) + 1 ∧
      (¬ p ∣ m → formalResidualOrder p E' g ≤ formalResidualOrder p E (F : MvPowerSeries σ k)) := by
  let H := Singularity.cleanPart p F
  have hm : Singularity.ord H = m := by simpa only [prepared_coe,Singularity.ord,H] using ord
  have hq : (p : ℕ∞) ≤ Singularity.ord H := hm ▸ (by exact_mod_cast hp)
  let G := Singularity.chartTransform j a p H
  have poly : Singularity.pointChart j a H = MvPolynomial.X j^p*G :=
    Singularity.pointChart_eq_X_pow_mul_chartTransform j a hq
  have series : (G : MvPowerSeries σ k) = g+t^p := by
    have nz : (X j : MvPowerSeries σ k) ≠ 0 := by
      intro zero
      have no := congrArg (coeff (Finsupp.single j 1)) zero
      simp [coeff_X] at no
    apply mul_left_cancel₀ (pow_ne_zero p nz)
    rw [prepared_coe,← coe_pointChart,poly,MvPolynomial.coe_mul,MvPolynomial.coe_pow,MvPolynomial.coe_X] at pull
    exact pull
  let E' := Singularity.blowupDivisor E j a
  have old : formalResidualOrder p E (F : MvPowerSeries σ k) = Singularity.residualOrderAlong E p H := by
    rw [formalResidualOrder_coe]
    change Singularity.ord (Singularity.residualFactor E H) =
      Singularity.ord (Singularity.residualFactor E (Singularity.cleanPart p H))
    rw [Singularity.cleanPart_eq_self (Singularity.isClean_cleanPart p F)]
  have prep : prepared p g = prepared p (G : MvPowerSeries σ k) := by
    have tr := prepared_translate p (G : MvPowerSeries σ k) t
    simpa only [series,add_sub_cancel_right] using tr
  have new' : formalResidualOrder p E' g = Singularity.residualOrderAlong E' p G := by
    rw [← formalResidualOrder_coe,formalResidualOrder,formalResidualOrder,prep]
  change formalResidualOrder p E' g ≤ _ ∧ (¬ _ → formalResidualOrder p E' g ≤ _)
  rw [new',old]
  have clean : Singularity.IsClean (p^1) H := by simpa using Singularity.isClean_cleanPart p F
  have perm : ((p^1 : ℕ) : ℕ∞) ≤ Singularity.ord H := by simpa using hq
  have hπ : Singularity.pointChart j a H = MvPolynomial.X j^(p^1)*G := by simpa using poly
  constructor
  · simpa using (Singularity.residualOrderAlong_pointChart_le p E j a (e := 1) clean perm hπ)
  · intro nd
    simpa using (Singularity.residualOrderAlong_pointChart_le_of_not_dvd p E j a (e := 1)
      clean perm hm (by simpa using nd) hπ)

end Resolution.Inseparable
