import research.Resolution.FormalChartSupport

/-! Completed point-blowup charts centered at a rational exceptional
direction. The order of a strict transform cannot exceed the old order.
Equality forces the tangent form, after a linear shear toward the
chosen direction, to be independent of the exceptional variable. -/

noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable
variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- A linear change sending the jth axis to the direction (1,a). -/
def shearVariable (j : σ) (a : σ → k) (i : σ) : MvPowerSeries σ k :=
  if i = j then X j else X i + C (a i) * X j

omit [Fintype σ] in
private theorem shear_const (j : σ) (a : σ → k) (i : σ) :
    constantCoeff (shearVariable j a i) = 0 := by
  by_cases h : i = j <;> simp [shearVariable,h]

theorem shear_hasSubst (j : σ) (a : σ → k) : HasSubst (shearVariable j a) :=
  ⟨fun i => shear_const j a i ▸ IsNilpotent.zero,fun _ => Set.toFinite _⟩

/-- Local coordinates centered at the chosen rational point of the exceptional divisor. -/
def pointVariable (j : σ) (a : σ → k) (i : σ) : MvPowerSeries σ k :=
  if i = j then X j else (X i + C (a i))*X j

abbrev other (j : σ) := Finset.univ.erase j

theorem point_pullback (j : σ) (a : σ → k) (f : MvPowerSeries σ k) :
    subst (pointVariable j a) f =
      subst (chartVariable (k := k) (other j) j) (subst (shearVariable j a) f) := by
  let b := chartVariable (k := k) (other j) j
  have hb : HasSubst b := chart_hasSubst _ _
  rw [subst_comp_subst_apply (shear_hasSubst j a) hb]
  congr 1
  ext1 i
  by_cases hi : i = j
  · subst i
    simp [shearVariable,pointVariable,subst_X hb,b,chartVariable]
  · rw [pointVariable,if_neg hi,shearVariable,if_neg hi,subst_add hb,subst_mul hb,subst_C,subst_X hb,subst_X hb]
    simp [b,chartVariable,hi,add_mul]

theorem shear_inverse (j : σ) (a : σ → k) (f : MvPowerSeries σ k) :
    subst (shearVariable j (-a)) (subst (shearVariable j a) f) = f := by
  have hb := shear_hasSubst j (-a)
  rw [subst_comp_subst_apply (shear_hasSubst j a) hb]
  have eq : (fun i => subst (shearVariable j (-a)) (shearVariable j a i)) =
      (X : σ → MvPowerSeries σ k) := by
    ext1 i
    by_cases hi : i = j
    · subst i
      simp [shearVariable,subst_X hb]
    · rw [shearVariable,if_neg hi,subst_add hb,subst_mul hb,subst_C,subst_X hb,subst_X hb]
      simp [shearVariable,hi]
  rw [eq,subst_self]
  rfl

theorem order_shear (j : σ) (a : σ → k) (f : MvPowerSeries σ k) :
    (subst (shearVariable j a) f).order = f.order := by
  have le (b : σ → k) (g : MvPowerSeries σ k) : g.order ≤ (subst (shearVariable j b) g).order := by
    have h : 1 ≤ ⨅ i, (shearVariable j b i).order :=
      le_iInf fun i => one_le_order_iff_constCoeff_eq_zero.mpr (shear_const j b i)
    exact (le_mul_of_one_le_left' h).trans (le_order_subst (shear_hasSubst j b) g)
  have back := le (-a) (subst (shearVariable j a) f)
  rw [shear_inverse] at back
  exact le_antisymm back (le a f)

private theorem degree_split (j : σ) (d : σ →₀ ℕ) :
    (∑ i ∈ other j, d i) + d j = d.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ _)

private theorem exceptional_degree (j : σ) (d : σ →₀ ℕ) :
    chartExponent (other j) j d j = d.degree := by
  simp [chartExponent,← degree_split j d,add_comm]

/-- Dividing by the original order gives a strict transform at each
rational direction, including directions distinct from the chart origin. -/
theorem exists_point_transform (j : σ) (a : σ → k) (f : MvPowerSeries σ k) (m : ℕ)
    (hm : m ≤ f.order) : ∃ g : MvPowerSeries σ k, subst (pointVariable j a) f = (X j)^m*g := by
  rw [point_pullback]
  apply X_pow_dvd_iff.mpr
  intro d hd
  by_contra nz
  let F := subst (shearVariable j a) f
  let g := subst (chartVariable (k := k) (other j) j) F
  have base : subst (chartVariable (k := k) (other j) j) F = (X j)^0*g := by simp [g]
  obtain ⟨v,hv,eq⟩ := (strict_support (other j) j (Finset.notMem_erase _ _) 0 F g base d).mp nz
  have deg : v.degree = d j := by
    rw [← exceptional_degree j v,eq]
    simp
  have ord : (m : ℕ∞) ≤ F.order := (order_shear j a f).symm ▸ hm
  exact hv (coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast (deg ▸ hd : v.degree < m)) ord))

private theorem degree_transform (j : σ) (m : ℕ) {d e : σ →₀ ℕ}
    (eq : chartExponent (other j) j d = Finsupp.single j m + e) :
    m + e.degree + d j = 2*d.degree := by
  have h := congrArg Finsupp.degree eq
  simp only [chartExponent,map_add,Finsupp.degree_single] at h
  have s := degree_split j d
  omega

/-- The degree of each term of the strict transform is determined by the
degree and exceptional exponent of its unique source after the shear. -/
theorem order_point_transform_iff (j : σ) (a : σ → k) (f g : MvPowerSeries σ k) (m n : ℕ)
    (pull : subst (pointVariable j a) f = (X j)^m*g) :
    n ≤ g.order ↔ ∀ d : σ →₀ ℕ, coeff d (subst (shearVariable j a) f) ≠ 0 →
      m+n+d j ≤ 2*d.degree := by
  rw [point_pullback] at pull
  constructor
  · intro hg d hd
    obtain ⟨e,he,eq⟩ := exponent_has_strict_transform (other j) j (Finset.notMem_erase _ _) m _ _ pull d hd
    have h : n ≤ e.degree := by exact_mod_cast hg.trans (order_le he)
    have rel := degree_transform j m eq
    omega
  · intro bound
    apply nat_le_order
    intro e he
    by_contra ne
    obtain ⟨d,hd,eq⟩ := (strict_support (other j) j (Finset.notMem_erase _ _) m _ _ pull e).mp ne
    have h := bound d hd
    have rel := degree_transform j m eq
    omega

/-- Point blowing up does not increase the order at any rational
exceptional direction, over fields of arbitrary characteristic. -/
theorem order_point_transform_le (j : σ) (a : σ → k) (f g : MvPowerSeries σ k) (m : ℕ)
    (ord : f.order = m) (pull : subst (pointVariable j a) f = (X j)^m*g) : g.order ≤ m := by
  rw [point_pullback] at pull
  obtain ⟨⟨d,hd,deg⟩,_⟩ := (order_eq_nat.mp ((order_shear j a f).trans ord))
  obtain ⟨e,he,eq⟩ := exponent_has_strict_transform (other j) j (Finset.notMem_erase _ _) m _ _ pull d hd
  have rel := degree_transform j m eq
  exact (order_le he).trans (by exact_mod_cast (show e.degree ≤ m by omega))

/-- Every degree-m term of the sheared tangent form is independent of X_j
if the strict transform retains order m. -/
theorem tangent_independent_of_persistence (j : σ) (a : σ → k) (f g : MvPowerSeries σ k) (m : ℕ)
    (pull : subst (pointVariable j a) f = (X j)^m*g) (same : m ≤ g.order)
    (d : σ →₀ ℕ) (deg : d.degree = m) (pos : 0 < d j) : coeff d (subst (shearVariable j a) f) = 0 := by
  by_contra nz
  have h := (order_point_transform_iff j a f g m m pull).mp same d nz
  omega

end Resolution.PointTransform
