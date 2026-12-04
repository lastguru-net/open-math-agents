import research.Resolution.PersistentPointArc
import research.Resolution.CurveCenterResidue

/-! In three base variables a persistent point sequence in one chart
can supply a different center. Blowing up the resulting formal curve
gives a strict residual drop at every exceptional direction if the
original residual order is divisible by the characteristic. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform
variable {σ k K : Type*} [Fintype σ] [DecidableEq σ] [Field k] [Field K]
variable (φ : k →+* K) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP K p] [PerfectField K]

/-- An equimultiple curve admits the divided coefficient over every
perfect extension of the residue field. It has strictly lower residual
order away from the only possible base-field slope. -/
theorem exists_improving_curve_chart (i l : σ) (il : i ≠ l) (v : σ → K) (m : ℕ) (pm : p ≤ m)
    (f : MvPowerSeries σ k) (ord : (prepared p f).order = m)
    (along : CenterOrderAtLeast (insert l {i}) m (prepared p f)) :
    ∃ g : MvPowerSeries σ K, subst (centerVariable {i} l v) (map φ (prepared p f)) = X l^p*g ∧
      formalOmega p {l} g ≤ formalOmega p ∅ f ∧ formalResidualOrder p {l} g ≤ m ∧
      ((p ∣ m ∨ v i ≠ φ (curveSlope i l m (initialPolynomial (prepared p f)))) →
        formalResidualOrder p {l} g < m) := by
  have hl : l ∉ ({i} : Finset σ) := by simpa using il.symm
  let H := map φ (prepared p f)
  have test : CenterOrderAtLeast (insert l {i}) m H := by
    intro d hd
    apply along d
    rwa [show coeff d H = φ (coeff d (prepared p f)) from coeff_map φ d _,map_ne_zero] at hd
  obtain ⟨u,div,_⟩ := rational_center_transform {i} l hl v m H ((order_map_field φ _).trans ord)
    ((centerOrder_iff_ideal_power {i} l hl m _).mp test)
  let g := X l^(m-p)*u
  have pull : subst (centerVariable {i} l v) H = X l^p*g := by
    rw [div,show g = _ from rfl,← mul_assoc,← pow_add,Nat.add_sub_of_le pm]
  have along' := (centerOrder_iff_ideal_power {i} l hl m _).mp along
  exact ⟨g,pull,prepared_curve_center_extension φ p i l il v m f g 0 ord (by simpa using along')
    (by simpa only [zero_pow (Fact.out : p.Prime).ne_zero,add_zero] using pull)⟩

private theorem three_normal_pair (j i l : Fin 3) (ji : i ≠ j) (jl : l ≠ j) (il : i ≠ l) :
    insert l ({i} : Finset (Fin 3)) = other j := by decide +revert

/-- Starting without an old boundary, either a finite stage improves the
residual order, or the original point has an equimultiple smooth formal
curve. Its blowup has divided charts in both normal directions and over
every perfect field extension, with strict decrease everywhere when
p divides the order. -/
theorem threefold_point_run_curve_improvement (j : Fin 3) (a : ℕ → Fin 3 → k) (m : ℕ)
    (pm : p ≤ m) (f t : ℕ → MvPowerSeries (Fin 3) k) (ord : (prepared p (f 0)).order = m)
    (step : ∀ r, subst (pointVariable j (a r)) (prepared p (f r)) = X j^p*(f (r+1)+(t r)^p)) :
    let E (r : ℕ) : Finset (Fin 3) := if r = 0 then ∅ else {j}
    let e := branchEquiv (other j) j (Finset.notMem_erase _ _) (tails a 0)
    (∃ r, formalResidualOrder p (E r) (f r) < m) ∨
      (CenterOrderAtLeast (other j) m (prepared p (e (f 0))) ∧
        ∀ (i l : Fin 3), i ≠ j → l ≠ j → i ≠ l → ∀ v : Fin 3 → K,
          ∃ g : MvPowerSeries (Fin 3) K, subst (centerVariable {i} l v) (map φ (prepared p (e (f 0)))) =
            X l^p*g ∧ formalOmega p {l} g ≤ formalOmega p ∅ (f 0) ∧ formalResidualOrder p {l} g ≤ m ∧
            ((p ∣ m ∨ v i ≠ φ (curveSlope i l m (initialPolynomial (prepared p (e (f 0)))))) →
              formalResidualOrder p {l} g < m)) := by
  let E (r : ℕ) : Finset (Fin 3) := if r = 0 then ∅ else {j}
  let e := branchEquiv (other j) j (Finset.notMem_erase _ _) (tails a 0)
  have init : E 0 = ∅ := by simp [E]
  have nxt (r : ℕ) : E (r+1) = insert j (E r) := by cases r <;> simp [E]
  have start : formalResidualOrder p (E 0) (f 0) = m := by
    change (stripBoundary (E 0) (prepared p (f 0))).order = m
    rwa [init,stripBoundary_empty]
  rcases persistent_point_arc p j a m E f t (by simp [E]) nxt start step with drop | ⟨eq,along⟩
  · exact Or.inl drop
  · change (stripBoundary (E 0) (prepared p (e (f 0)))).order = m at eq
    change CenterOrderAtLeast (other j) m (stripBoundary (E 0) (prepared p (e (f 0)))) at along
    rw [init,stripBoundary_empty] at eq along
    refine Or.inr ⟨along,fun i l ji jl il v => ?_⟩
    obtain ⟨g,pull,ad,smaller,strict⟩ := exists_improving_curve_chart φ p i l il v m pm _ eq
      (by rwa [three_normal_pair j i l ji jl il])
    have same := (formalOmega_empty p _ eq).trans (formalOmega_empty p _ ord).symm
    exact ⟨g,pull,ad.trans_eq same,smaller,strict⟩

end Resolution.Inseparable
