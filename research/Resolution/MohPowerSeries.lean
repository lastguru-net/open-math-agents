import research.Resolution.FormalResidualOrderJets

/-! Moh's one-step bound for arbitrary purely inseparable formal
equations of degree p in completed rational point charts. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

private theorem chart_jet (j : σ) (a : σ → k) (q n : ℕ) (h u : MvPowerSeries σ k)
    (G : MvPolynomial σ k)
    (pull : subst (pointVariable j a) h = X j^q*u)
    (poly : Singularity.pointChart j a (truncTotal (q+n) h) = MvPolynomial.X j^q*G)
    (d : σ →₀ ℕ) (hd : d.degree < n) : coeff d (G : MvPowerSeries σ k) = coeff d u := by
  let H := truncTotal (q+n) h
  have tail : (q+n : ℕ) ≤ (h-(H : MvPowerSeries σ k)).order := by
    apply nat_le_order
    intro b hb
    rw [map_sub,MvPolynomial.coeff_coe,coeff_truncTotal h hb,sub_self]
  obtain ⟨r,eq⟩ := exists_point_transform j a _ (q+n) tail
  have pG : subst (pointVariable j a) (H : MvPowerSeries σ k) = X j^q*(G : MvPowerSeries σ k) := by
    rw [← coe_pointChart,show Singularity.pointChart j a H = _ from poly,MvPolynomial.coe_mul,
      MvPolynomial.coe_pow,MvPolynomial.coe_X]
  rw [subst_sub (point_hasSubst j a),pull,pG,← mul_sub,pow_add,mul_assoc] at eq
  have nz : (X j : MvPowerSeries σ k) ≠ 0 := by
    intro b
    have bad := congrArg (coeff (Finsupp.single j 1)) b
    simp [coeff_X] at bad
  have div : (X j)^n ∣ u - (G : MvPowerSeries σ k) := ⟨r,mul_left_cancel₀ (pow_ne_zero _ nz) eq⟩
  have zero := X_pow_dvd_iff.mp div d ((Finsupp.le_degree _ _).trans_lt hd)
  rw [map_sub,sub_eq_zero] at zero
  exact zero.symm

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

omit [Fintype σ] [DecidableEq σ] in
private theorem prepared_coeff_congr (f g : MvPowerSeries σ k) (d : σ →₀ ℕ)
    (eq : coeff d f = coeff d g) : coeff d (prepared p f) = coeff d (prepared p g) := by
  by_cases hit : d ∈ Set.range (fun e : σ →₀ ℕ => p • e)
  · obtain ⟨e,rfl⟩ := hit
    rw [coeff_prepared_multiple,coeff_prepared_multiple]
  · rwa [coeff_prepared_off_multiples p _ _ hit,coeff_prepared_off_multiples p _ _ hit]

omit [Fintype σ] [DecidableEq σ] in
private theorem prepared_add_power (g t : MvPowerSeries σ k) :
    prepared p (g+t^p) = prepared p g := by
  simpa only [add_sub_cancel_right] using (prepared_translate p (g+t^p) t).symm

/-- A polynomial point chart approximating the prepared source and target
through a specified degree, with the residual-order inequalities needed
to pass one-step bounds to the completed local rings. -/
structure PointChartApproximation [DecidableEq k] (E : Finset σ) (j : σ) (a : σ → k)
    (f g : MvPowerSeries σ k) (N : ℕ) where
  source : MvPolynomial σ k
  target : MvPolynomial σ k
  clean : Singularity.IsClean p source
  pull : Singularity.pointChart j a source = MvPolynomial.X j ^ p * target
  sourceOrder : Singularity.ord source = (prepared p f).order
  targetOrder : (prepared p (target : MvPowerSeries σ k)).order = (prepared p g).order
  sourceJet : ∀ d : σ →₀ ℕ, d.degree < N → coeff d (source : MvPowerSeries σ k) = coeff d (prepared p f)
  targetJet : ∀ d : σ →₀ ℕ, d.degree < N →
    coeff d (prepared p (target : MvPowerSeries σ k)) = coeff d (prepared p g)
  sourceResidual : formalResidualOrder p E (source : MvPowerSeries σ k) ≤ formalResidualOrder p E f
  targetResidual : let E' := Singularity.blowupDivisor E j a
    formalResidualOrder p E' g ≤ formalResidualOrder p E' (target : MvPowerSeries σ k)

/-- Approximate the prepared input by total-degree truncation. Dividing
by the exceptional pth power loses at most p degrees of precision. -/
theorem exists_pointChartApproximation [DecidableEq k] (E : Finset σ) (j : σ) (a : σ → k)
    (f g t : MvPowerSeries σ k) (m : ℕ) (ord : (prepared p f).order = m) (hp : p ≤ m)
    (pull : subst (pointVariable j a) (prepared p f) = X j^p*(g+t^p))  (N : ℕ) :
    Nonempty (PointChartApproximation p E j a f g N) := by
  classical
  let h := prepared p f
  let u := g+t^p
  let v := prepared p g
  let E' := Singularity.blowupDivisor E j a
  have hh : prepared p h = h := prepared_translate p f (rootPart p f)
  have hn : h ≠ 0 := by
    intro z
    have bad : (0 : MvPowerSeries σ k).order = m := z ▸ ord
    simp at bad
  have vn : v ≠ 0 := by
    obtain ⟨r,eq,bnd,_⟩ := prepared_point_residual p j a h u m (by rw [hh]; exact ord) hp pull
    intro z
    have vz : prepared p u = 0 := (prepared_add_power p g t).trans z
    rw [vz] at eq
    have nz : (X j : MvPowerSeries σ k) ≠ 0 := by
      intro zero
      have bad := congrArg (coeff (Finsupp.single j 1)) zero
      simp [coeff_X] at bad
    have rzero := (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ nz)
    simp [rzero] at bnd
  obtain ⟨A,source⟩ := exists_order_boundary_jet E h hn
  obtain ⟨B,target⟩ := exists_order_boundary_jet E' v vn
  let n := A+B+N+1
  let H := truncTotal (p+n) h
  have oldJet (d : σ →₀ ℕ) (hd : d.degree < p+n) : coeff d (H : MvPowerSeries σ k) = coeff d h := by
    rw [MvPolynomial.coeff_coe,coeff_truncTotal h hd]
  obtain ⟨hord,_⟩ := source (H : MvPowerSeries σ k) (fun d hd => oldJet d (by dsimp [n]; omega))
  have hor : Singularity.ord H = m := hord.trans ord
  have perm : (p : ℕ∞) ≤ Singularity.ord H := hor ▸ (by exact_mod_cast hp)
  have sub : (H : MvPowerSeries σ k).support ⊆ h.support := by
    intro d hd
    change coeff d (H : MvPowerSeries σ k) ≠ 0 at hd
    rw [MvPolynomial.coeff_coe,coeff_truncTotal_eq_ite] at hd
    split_ifs at hd
    · exact hd
    · exact (hd rfl).elim
  have non : (H : MvPowerSeries σ k).support.Nonempty := by
    obtain ⟨d,hd,_⟩ := exists_coeff_ne_zero_and_order (f := (H : MvPowerSeries σ k))
      ((ne_zero_iff_order_finite).mp fun zero => hn (order_eq_top_iff.mp (hord.symm.trans (by simp [zero]))))
    exact ⟨d,hd⟩
  have Hclean : Singularity.IsClean p H := by
    intro d hd div
    obtain ⟨e,rfl⟩ := (multiple_iff p d).mpr div
    have hit : p • e ∈ (H : MvPowerSeries σ k).support := MvPolynomial.mem_support_iff.mp hd
    exact sub hit (coeff_prepared_multiple p f e)
  have cleanEq : prepared p (H : MvPowerSeries σ k) = (H : MvPowerSeries σ k) := by
    rw [prepared_coe,Singularity.cleanPart_eq_self Hclean]
  have oldB : formalResidualOrder p E (H : MvPowerSeries σ k) ≤ formalResidualOrder p E f := by
    change (stripBoundary E (prepared p (H : MvPowerSeries σ k))).order ≤ (stripBoundary E h).order
    rw [cleanEq]
    exact strip_order_mono E hord (boundaryExponent_antitone_support E non sub)
  let G := Singularity.chartTransform j a p H
  have poly : Singularity.pointChart j a H = MvPolynomial.X j^p*G :=
    Singularity.pointChart_eq_X_pow_mul_chartTransform j a perm
  have newJet (d : σ →₀ ℕ) (hd : d.degree < n) :
      coeff d (prepared p (G : MvPowerSeries σ k)) = coeff d v := by
    rw [show v = prepared p u from (prepared_add_power p g t).symm]
    apply prepared_coeff_congr
    exact chart_jet j a p n h u G pull poly d hd
  obtain ⟨go,gb⟩ := target _ (fun d hd => newJet d (by dsimp [n]; omega))
  have newB : formalResidualOrder p E' g ≤ formalResidualOrder p E' (G : MvPowerSeries σ k) :=
    strip_order_mono E' go.symm gb
  exact ⟨⟨H,G,Hclean,poly,hord,go,(fun d hd => oldJet d (by dsimp [n]; omega)),
    (fun d hd => newJet d (by dsimp [n]; omega)),oldB,newB⟩⟩

/-- In any number of variables over a perfect field, a single point
blowup can raise the residual order of a degree-p purely inseparable
formal equation by at most one. It cannot raise it when p does not
divide the prepared coefficient's order. The new coordinate may be
translated by an arbitrary formal series. -/
theorem formalResidualOrder_pointChart [DecidableEq k] (E : Finset σ) (j : σ) (a : σ → k)
    (f g t : MvPowerSeries σ k) (m : ℕ) (ord : (prepared p f).order = m) (hp : p ≤ m)
    (pull : subst (pointVariable j a) (prepared p f) = X j^p*(g+t^p)) :
    let E' := Singularity.blowupDivisor E j a
    formalResidualOrder p E' g ≤ formalResidualOrder p E f + 1 ∧
      (¬ p ∣ m → formalResidualOrder p E' g ≤ formalResidualOrder p E f) := by
  obtain ⟨P⟩ := exists_pointChartApproximation p E j a f g t m ord hp pull 0
  have cleanEq : prepared p (P.source : MvPowerSeries σ k) = (P.source : MvPowerSeries σ k) := by
    rw [prepared_coe,Singularity.cleanPart_eq_self P.clean]
  have chartH : subst (pointVariable j a) (prepared p (P.source : MvPowerSeries σ k)) =
      X j^p*((P.target : MvPowerSeries σ k)+(0 : MvPowerSeries σ k)^p) := by
    rw [cleanEq,← coe_pointChart,P.pull,MvPolynomial.coe_mul,MvPolynomial.coe_pow,MvPolynomial.coe_X,
      zero_pow (Fact.out : p.Prime).ne_zero,add_zero]
  obtain ⟨b1,b0⟩ := formalResidualOrder_pointChart_polynomial p E j a P.source (P.target : MvPowerSeries σ k)
    0 m (by rw [cleanEq]; exact P.sourceOrder.trans ord) hp chartH
  exact ⟨P.targetResidual.trans (b1.trans (add_le_add_left P.sourceResidual 1)),
    fun nd => P.targetResidual.trans ((b0 nd).trans P.sourceResidual)⟩

end Resolution.Inseparable
