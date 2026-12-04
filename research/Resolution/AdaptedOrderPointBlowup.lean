import research.Resolution.MohPowerSeries
import research.Resolution.Cases.Singularity.Threefold.Polyhedron.CossartPiltantOmega

/-! The Cossart–Piltant adapted order for purely inseparable formal
hypersurfaces, and its behavior at a rational point of a point blowup. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

def initialPolynomial (f : MvPowerSeries σ k) : MvPolynomial σ k :=
  MvPolynomial.homogeneousComponent f.order.toNat (truncTotal (f.order.toNat+1) f)

omit [DecidableEq σ] in
theorem coeff_initialPolynomial (f : MvPowerSeries σ k) (d : σ →₀ ℕ) :
    MvPolynomial.coeff d (initialPolynomial f) =
      if d.degree = f.order.toNat then coeff d f else 0 := by
  rw [initialPolynomial,MvPolynomial.coeff_homogeneousComponent]
  split_ifs with eq
  · exact coeff_truncTotal f (by omega)
  · rfl

omit [DecidableEq σ] in
theorem initialPolynomial_coe (F : MvPolynomial σ k) :
    initialPolynomial (F : MvPowerSeries σ k) =
      MvPolynomial.homogeneousComponent (Singularity.ord F).toNat F := by
  ext d
  rw [coeff_initialPolynomial,MvPolynomial.coeff_homogeneousComponent,MvPolynomial.coeff_coe]
  rfl

omit [DecidableEq σ] in
theorem initialPolynomial_eq_of_jet {f g : MvPowerSeries σ k} (order : f.order = g.order)
    {n : ℕ} (lt : g.order.toNat < n)
    (jets : ∀ d : σ →₀ ℕ, d.degree < n → coeff d f = coeff d g) :
    initialPolynomial f = initialPolynomial g := by
  ext d
  rw [coeff_initialPolynomial,coeff_initialPolynomial,order]
  split_ifs with h
  · exact jets d (h ▸ lt)
  · rfl

open Classical in
private def omegaValue (E : Finset σ) (H : MvPolynomial σ k) (r : ℕ∞) : ℕ∞ :=
  if ∃ i ∉ E, MvPolynomial.pderiv i H ≠ 0 then r-1 else r

private theorem omegaValue_mono (E : Finset σ) (H : MvPolynomial σ k) : Monotone (omegaValue E H) := by
  intro a b le
  unfold omegaValue
  split_ifs
  · exact tsub_le_tsub_right le _
  · exact le

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- The adapted order ω in the purely inseparable case of CP19,
Definition 2.68. The initial form is taken after preparation. -/
def formalOmega (E : Finset σ) (f : MvPowerSeries σ k) : ℕ∞ :=
  omegaValue E (initialPolynomial (prepared p f)) (formalResidualOrder p E f)

theorem formalOmega_coe (E : Finset σ) (F : MvPolynomial σ k) :
    formalOmega p E (F : MvPowerSeries σ k) = Singularity.cpOmega E (Singularity.cleanPart p F) := by
  classical
  rw [formalOmega,prepared_coe,initialPolynomial_coe,formalResidualOrder_coe]
  unfold omegaValue Singularity.cpOmega Singularity.residualOrderAlong
  split_ifs <;> rfl

/-- The adapted order does not increase at any rational direction in
the point blowup of a purely inseparable formal hypersurface. Arbitrary
formal translations of the divided coefficient are allowed. -/
theorem formalOmega_pointChart [DecidableEq k] (E : Finset σ) (j : σ) (a : σ → k)
    (f g t : MvPowerSeries σ k) (m : ℕ) (ord : (prepared p f).order = m) (hp : p ≤ m)
    (pull : subst (pointVariable j a) (prepared p f) = X j^p*(g+t^p)) :
    formalOmega p (Singularity.blowupDivisor E j a) g ≤ formalOmega p E f := by
  let h := prepared p f
  let v := prepared p g
  let E' := Singularity.blowupDivisor E j a
  let N := max h.order.toNat v.order.toNat + 1
  obtain ⟨P⟩ := exists_pointChartApproximation p E j a f g t m ord hp pull N
  have src : initialPolynomial (P.source : MvPowerSeries σ k) = initialPolynomial h :=
    initialPolynomial_eq_of_jet P.sourceOrder (by dsimp [N]; omega) P.sourceJet
  have tgt : initialPolynomial (prepared p (P.target : MvPowerSeries σ k)) = initialPolynomial v :=
    initialPolynomial_eq_of_jet P.targetOrder (by dsimp [N]; omega) P.targetJet
  have eq : Singularity.cleanPart p P.source = P.source := Singularity.cleanPart_eq_self P.clean
  have cleanEq : prepared p (P.source : MvPowerSeries σ k) = (P.source : MvPowerSeries σ k) := by
    rw [prepared_coe,eq]
  have ns : P.source ≠ 0 := by
    intro zero
    have bad := P.sourceOrder.trans ord
    rw [zero,Singularity.ord_zero] at bad
    exact ENat.top_ne_natCast m bad
  have perm : (p : ℕ∞) ≤ Singularity.ord P.source := (P.sourceOrder.trans ord) ▸ (by exact_mod_cast hp)
  calc
    formalOmega p E' g ≤ formalOmega p E' (P.target : MvPowerSeries σ k) := by
      change omegaValue E' (initialPolynomial v) _ ≤ omegaValue E' _ _
      rw [tgt]
      exact omegaValue_mono _ _ P.targetResidual
    _ ≤ formalOmega p E (P.source : MvPowerSeries σ k) := by
      rw [formalOmega_coe,formalOmega_coe,eq]
      exact Singularity.cpOmega_cleanPart_le p ns P.clean perm P.pull
    _ ≤ formalOmega p E f := by
      change omegaValue E (initialPolynomial (prepared p (P.source : MvPowerSeries σ k))) _ ≤
        omegaValue E (initialPolynomial h) _
      rw [cleanEq,src]
      exact omegaValue_mono _ _ P.sourceResidual

end Resolution.Inseparable
