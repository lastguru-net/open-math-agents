import research.Resolution.MixedExceptionalSuccessor

/-! Transforming the ramification monomial at an arbitrary closed point
of the affine exceptional line. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp IsLocalRing
variable {k k' : Type*} [Field k] [Field k']

/-- If the exceptional-line variable has order r after specialization,
the three exponents of the divided linear term are respectively the old
first exponent, the old total degree minus s, and r times the old third
exponent. The corner coefficient is nonzero even after completion. -/
theorem specialized_ramification_corner (s : ℕ) (M : MvPowerSeries (Fin 3) k) (a : Fin 3 →₀ ℕ)
    (bound : ∀ v, coeff v M ≠ 0 → a ≤ v) (vertex : coeff a M ≠ 0)
    (fit : s ≤ a.degree) (g : MvPowerSeries (Fin 2) (Polynomial k))
    (pull : subst exceptionalVariables M=X 1^s*g) (ψ : Polynomial k →+* PowerSeries k')
    (r : ℕ) (u : PowerSeries k') (unit : IsUnit u) (var : ψ Polynomial.X=PowerSeries.X^r*u)
    (M' : MvPowerSeries (Fin 3) k') (eq : collectThirdVariable M'=map ψ g) :
    let b := spaceIndex (a 0) (a.degree-s) (r*a 2)
    (∀ v, coeff v M' ≠ 0 → b ≤ v) ∧ coeff b M' ≠ 0 := by
  intro b
  have sm (v : Fin 3 →₀ ℕ) : v.degree=v 0+v 1+v 2 := by rw [degree_eq_sum,Fin.sum_univ_three]
  have entry (i m t : ℕ) : coeff (spaceIndex i m t) M'=PowerSeries.coeff t (ψ (coeff (planeIndex i m) g)) := by
    have e := congrArg (fun G : MvPowerSeries (Fin 2) (PowerSeries k') => PowerSeries.coeff t (coeff (planeIndex i m) G)) eq
    change PowerSeries.coeff t (PowerSeries.mk (fun n => coeff (spaceIndex i m n) M')) =
      PowerSeries.coeff t (coeff (planeIndex i m) (map ψ g)) at e
    simpa only [PowerSeries.coeff_mk,coeff_map] using e
  have atIdx (v : Fin 3 →₀ ℕ) : spaceIndex (v 0) (v 1) (v 2)=v := by ext j; fin_cases j <;> rfl
  constructor
  · intro v nz
    rw [← atIdx v,entry] at nz
    let d := planeIndex (v 0) (v 1)
    have gn : coeff d g ≠ 0 := fun z => nz (by change PowerSeries.coeff _ (ψ (coeff d g))=0; rw [z,map_zero,map_zero])
    obtain ⟨w,active,first,deg⟩ := exceptional_source_exponent s M g pull d gn
    have h0 := bound w active 0
    have total := degree_mono (bound w active)
    change w 0=v 0 at first
    change w.degree=s+v 1 at deg
    obtain ⟨H,fac,_⟩ := factor_exceptional_slice s M g pull (v 0) (v 1) (a 2) (a 1) (fun j t _ non =>
      ⟨bound _ non 2,bound _ non 1⟩)
    have divides : PowerSeries.X^(r*a 2) ∣ ψ (coeff d g) := by
      change _ ∣ ψ (coeff (planeIndex (v 0) (v 1)) g)
      rw [fac,map_mul,map_pow,var,mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have ht : r*a 2 ≤ v 2 := le_of_not_gt fun lt => nz (PowerSeries.X_pow_dvd_iff.mp divides _ lt)
    intro j
    fin_cases j
    · exact first ▸ h0
    · change a.degree-s ≤ v 1; omega
    · exact ht
  · let t := a 2
    have isolated (j h : ℕ) (sum : j+h=a 1+a 2) (diff : h ≠ a 2) :
        coeff (spaceIndex (a 0) j h) M=0 := by
      by_contra active
      have hj : a 1 ≤ j := bound _ active 1
      have ht : a 2 ≤ h := bound _ active 2
      omega
    have fac := exceptional_monomial_slice s M g pull (a 0) (a 1) (a 2) ((sm a) ▸ fit) isolated
    rw [← sm a,atIdx] at fac
    let c := ψ (Polynomial.C (coeff a M))*u^t
    have uc : IsUnit c := (((isUnit_iff_ne_zero.mpr vertex).map Polynomial.C).map ψ).mul (unit.pow _)
    change coeff (spaceIndex (a 0) (a.degree-s) (r*t)) M' ≠ 0
    rw [entry,fac,map_mul,map_pow,var,mul_pow,← pow_mul]
    have product : ψ (Polynomial.C (coeff a M))*(PowerSeries.X^(r*t)*u^t)=PowerSeries.X^(r*t)*c := by dsimp [c]; ring
    rw [product,PowerSeries.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (uc.map PowerSeries.constantCoeff).ne_zero

end Resolution.ArtinSchreier
