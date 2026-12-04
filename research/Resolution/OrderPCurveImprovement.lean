import research.Resolution.PointRunCurveImprovement
import research.Resolution.LocalPolynomialOrder
import research.Resolution.FormalDoublePointRegularity

/-! For a prepared coefficient of order exactly p, an equimultiple
curve blowup strictly lowers the actual order of the cover equation at
every direction. In characteristic two this gives regular closed
stalks of the divided cover. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform IsLocalRing
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- When the initial order equals the inseparability degree, a strict
transform in a codimension-two chart has prepared order strictly below
p. A single surviving tangent term would have to be a pure pth power. -/
theorem divisible_curve_strict {m : ℕ} (div : p ∣ m) (i j : σ) (ij : i ≠ j) (a : σ → k) (f g t : MvPowerSeries σ k)
    (ord : (prepared p f).order = m)
    (pull : subst (centerVariable {i} j a) (prepared p f) = X j^m*(g+t^p)) :
    (prepared p g).order < m := by
  let b := centerDirection {i} a
  let F := subst (shearVariable j b) (prepared p f)
  let H := prepared p F
  have hj : j ∉ ({i} : Finset σ) := by simpa using ij.symm
  have eq : prepared p (prepared p f) = prepared p f := prepared_translate p f (rootPart p f)
  have ho : H.order = m := (prepared_order_shear p j b (prepared p f)).trans (by rwa [eq])
  rw [center_pullback {i} j hj] at pull
  have tr := prepared_divisible_transform p {i} j hj div F (g+t^p) pull
  have clean : prepared p (g+t^p) = prepared p g := by
    simpa only [add_sub_cancel_right] using (prepared_translate p (g+t^p) t).symm
  rw [clean] at tr
  obtain ⟨bd,tangent⟩ := center_transform_order {i} j hj m H (prepared p g) ho tr
  apply lt_of_le_of_ne bd
  intro same
  obtain ⟨⟨d,hd,deg⟩,_⟩ := order_eq_nat.mp ho
  have pure := single_of_degree i deg (by simpa using (tangent same d hd deg).1)
  obtain ⟨n,eq⟩ := div
  have mult : d = p • Finsupp.single i n := by
    rw [pure,eq]
    ext l
    by_cases li : l = i <;> simp [li,Finsupp.single_eq_of_ne]
  exact hd (mult ▸ coeff_prepared_multiple p F _)


/-- Strict improvement at order p for the ordinary curve blowup. -/
theorem order_p_curve_strict (i j : σ) (ij : i ≠ j) (a : σ → k) (f g t : MvPowerSeries σ k)
    (ord : (prepared p f).order = p)
    (pull : subst (centerVariable {i} j a) (prepared p f) = X j^p*(g+t^p)) :
    (prepared p g).order < p :=
  divisible_curve_strict p (dvd_refl _) i j ij a f g t ord pull

omit [DecidableEq σ] in
/-- Strict prepared order is detected in the ambient localized
polynomial ring at every lift of the closed fiber coordinate. -/
theorem cover_ambient_order_drop (g : MvPowerSeries σ k) (lower : (prepared p g).order < p)
    (a : MvPowerSeries σ k) :
    let A := MvPowerSeries σ k
    let Q := LocalPolynomialOrder.center (maximalIdeal A) a
    algebraMap (Polynomial A) (Localization.AtPrime Q) (ArtinSchreier.coverPolynomial p 0 g) ∉
      maximalIdeal (Localization.AtPrime Q)^p := by
  let A := MvPowerSeries σ k
  let : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  dsimp only
  intro big
  have high := ((LocalPolynomialOrder.cover_order_iff p (0 : A) g a p).mp big).2.2
  simp only [zero_mul,sub_zero] at high
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at high
  have clean : prepared p (a^p+g) = prepared p g := by
    simpa only [add_comm (a^p) g,add_sub_cancel_right] using (prepared_translate p (g+a^p) a).symm
  have best := weightedOrder_translate_le_prepared p (a^p+g) 0 (fun _ => 1)
  rw [zero_pow (Fact.out : p.Prime).ne_zero,sub_zero,clean] at best
  exact lower.not_ge (high.trans best)

/-- Over every closed point of the divided characteristic-two cover
the stalk is regular once the prepared order drops below two. -/
theorem order_two_cover_regular {k : Type*} [Field k] [CharP k 2] [PerfectField k] {n : ℕ}
    (g : MvPowerSeries (Fin n) k) (lower : (prepared 2 g).order < 2)
    (P : Ideal (AdjoinRoot (ArtinSchreier.coverPolynomial 2 0 g))) [P.IsMaximal] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  let A := MvPowerSeries (Fin n) k
  let : IsRegularLocalRing A := Lipman.FormalPointChart.isRegularLocalRing_mvPowerSeries k n
  let : CharP A 2 := charP_of_injective_algebraMap (algebraMap k A).injective 2
  by_contra singular
  obtain ⟨a,_,_,high⟩ := (LocalPolynomialOrder.singular_iff_translated_coefficients 2 (0 : A) g P).mp singular
  apply cover_ambient_order_drop 2 g lower a
  exact (LocalPolynomialOrder.cover_order_iff 2 (0 : A) g a 2).mpr ⟨le_rfl,Ideal.zero_mem _,high⟩

variable {K : Type*} [Field K] [CharP K p] [PerfectField K]

/-- A persistent point run divided at the full p-divisible order gives a curve
whose equally divided charts have strictly smaller prepared order. -/
theorem divisible_point_run_improves {m : ℕ} (hm : p ∣ m) (φ : k →+* K) (j : Fin 3) (a : ℕ → Fin 3 → k)
    (f t : ℕ → MvPowerSeries (Fin 3) k) (ord : (prepared p (f 0)).order = m)
    (step : ∀ r, subst (pointVariable j (a r)) (prepared p (f r)) = X j^m*(f (r+1)+(t r)^p)) :
    let e := branchEquiv (other j) j (Finset.notMem_erase _ _) (tails a 0)
    let h := prepared p (e (f 0))
    CenterOrderAtLeast (other j) m h ∧ ∀ (i l : Fin 3), i ≠ j → l ≠ j → i ≠ l → ∀ v : Fin 3 → K,
      ∃ g : MvPowerSeries (Fin 3) K, subst (centerVariable {i} l v) (map φ h) = X l^m*g ∧
        (prepared p g).order < m := by
  let e := branchEquiv (other j) j (Finset.notMem_erase _ _) (tails a 0)
  have along := divided_run_curve_center p hm j a f t step
  have ho : (prepared p (e (f 0))).order = m := by
    dsimp only [e]
    rw [branchEquiv_apply]
    exact (branch_prepared_invariants p ∅ _ _ (Finset.notMem_erase _ _) (by simp) _ _).1.trans ord
  refine ⟨along,fun i l ji jl il v => ?_⟩
  have normals (J I L : Fin 3) (_ : I ≠ J) (_ : L ≠ J) (_ : I ≠ L) : insert L ({I} : Finset (Fin 3)) = other J := by decide +revert
  have pair := normals j i l ji jl il
  have hl : l ∉ ({i} : Finset (Fin 3)) := by simpa using il.symm
  let H := prepared p (e (f 0))
  have extAlong : CenterOrderAtLeast (insert l {i}) m (map φ H) := by
    intro d hd
    rw [pair]
    apply along d
    rwa [coeff_map,map_ne_zero] at hd
  obtain ⟨g,div,_⟩ := rational_center_transform {i} l hl v m (map φ H)
    ((order_map_field φ H).trans ho) ((centerOrder_iff_ideal_power {i} l hl m _).mp extAlong)
  have low := divisible_curve_strict p hm i l il v (map φ (e (f 0))) g 0
    (by rwa [prepared_map_field,order_map_field])
    (by simpa only [prepared_map_field,zero_pow (Fact.out : p.Prime).ne_zero,add_zero] using div)
  exact ⟨g,div,low⟩

/-- A persistent sequence of point blowups with initial prepared order
p can be replaced in the completed three-dimensional base by one curve
blowup that lowers the ambient hypersurface order at every direction. -/
theorem order_p_point_run_improves (φ : k →+* K) (j : Fin 3) (a : ℕ → Fin 3 → k)
    (f t : ℕ → MvPowerSeries (Fin 3) k) (ord : (prepared p (f 0)).order = p)
    (step : ∀ r, subst (pointVariable j (a r)) (prepared p (f r)) = X j^p*(f (r+1)+(t r)^p)) :
    let e := branchEquiv (other j) j (Finset.notMem_erase _ _) (tails a 0)
    let h := prepared p (e (f 0))
    CenterOrderAtLeast (other j) p h ∧ ∀ (i l : Fin 3), i ≠ j → l ≠ j → i ≠ l → ∀ v : Fin 3 → K,
      ∃ g : MvPowerSeries (Fin 3) K, subst (centerVariable {i} l v) (map φ h) = X l^p*g ∧
        (prepared p g).order < p ∧ ∀ b : MvPowerSeries (Fin 3) K,
          let A := MvPowerSeries (Fin 3) K
          let Q := LocalPolynomialOrder.center (maximalIdeal A) b
          algebraMap (Polynomial A) (Localization.AtPrime Q) (ArtinSchreier.coverPolynomial p 0 g) ∉
            maximalIdeal (Localization.AtPrime Q)^p  := by
  obtain ⟨along,charts⟩ := divisible_point_run_improves p (dvd_refl _) φ j a f t ord step
  refine ⟨along,fun i l ij lj il v => ?_⟩
  obtain ⟨g,div,low⟩ := charts i l ij lj il v
  exact ⟨g,div,low,cover_ambient_order_drop p g low⟩

end Resolution.Inseparable
