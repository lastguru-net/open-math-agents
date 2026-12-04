import research.Resolution.FormalChartSupport
import research.Resolution.ArtinSchreierPolyhedron

/-! The affine transform of the characteristic polyhedron in an
unshifted formal coordinate chart. A prepared Artin–Schreier coordinate
remains minimal at this chart origin. -/

noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable
variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- Add the other center coordinates to the exceptional coordinate and
subtract one, corresponding to division of the coefficient by its
prescribed exceptional power. -/
def chartPoint (T : Finset σ) (j : σ) (x : σ → ℝ) : σ → ℝ :=
  fun i => x i + if i = j then (∑ s ∈ T, x s)-1 else 0

omit [Fintype σ] in
private theorem chartPoint_monotone (T : Finset σ) (j : σ) : Monotone (chartPoint T j) := by
  intro x y le i
  apply add_le_add (le i)
  by_cases hi : i = j
  · simp [hi]
    exact Finset.sum_le_sum fun a _ => le a
  · simp [hi]

omit [Fintype σ] in
private theorem convex_preimage_chartPoint (T : Finset σ) (j : σ) (C : Set (σ → ℝ)) (hC : Convex ℝ C) :
    Convex ℝ (chartPoint T j ⁻¹' C) := by
  intro x hx y hy a b ha hb hab
  change chartPoint T j (a • x + b • y) ∈ C
  have eq : chartPoint T j (a • x + b • y) = a • chartPoint T j x + b • chartPoint T j y := by
    ext i
    simp only [chartPoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    by_cases h : i = j
    · simp [h]
      linarith
    · simp [h]
  rw [eq]
  exact hC hx hy ha hb hab

omit [Fintype σ] in
theorem chartPoint_scaled (T : Finset σ) (j : σ) (n : ℕ) (hn : 0 < n) {d e : σ →₀ ℕ}
    (eq : chartExponent T j d = Finsupp.single j n + e) :
    chartPoint T j (exponentPoint n d) = exponentPoint n e := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  ext i
  by_cases hi : i = j
  · subst i
    have h : d j + ∑ i ∈ T, d i = n + e j := by simpa [chartExponent] using DFunLike.congr_fun eq j
    have h' : (d j:ℝ) + ∑ i ∈ T, (d i:ℝ) = (n:ℝ) + (e j:ℝ) := by exact_mod_cast h
    simp only [chartPoint,exponentPoint,ite_true,← Finset.sum_div,eq_self]
    field_simp [hn']
    linarith
  · have h : d i = e i := by simpa [chartExponent,Finsupp.single_eq_of_ne hi] using DFunLike.congr_fun eq i
    simp [chartPoint,hi,exponentPoint,h]

/-- A convex upper set contains the scaled support of a transformed
coefficient exactly when its affine preimage contains the original one. -/
theorem support_chart_iff (T : Finset σ) (j : σ) (hj : j ∉ T) (n : ℕ) (hn : 0 < n)
    (f g : MvPowerSeries σ k) (pull : subst (chartVariable (k := k) T j) f = (X j)^n*g)
    (C : Set (σ → ℝ)) :
    (∀ e, coeff e g ≠ 0 → exponentPoint n e ∈ C) ↔
      ∀ d, coeff d f ≠ 0 → chartPoint T j (exponentPoint n d) ∈ C := by
  constructor
  · intro h d hd
    obtain ⟨e,he,eq⟩ := exponent_has_strict_transform T j hj n f g pull d hd
    rw [chartPoint_scaled T j n hn eq]
    exact h e he
  · intro h e he
    obtain ⟨d,hd,eq⟩ := (strict_support T j hj n f g pull e).mp he
    exact chartPoint_scaled T j n hn eq ▸ h d hd

/-- The characteristic polyhedron of the new equation is precisely the
convex upper hull of the affine image of the old characteristic polyhedron. -/
theorem polyhedron_strict_transform (T : Finset σ) (j : σ) (hj : j ∉ T) (p : ℕ) (hp : 1 < p)
    (M F M' F' : MvPowerSeries σ k)
    (lin : subst (chartVariable (k := k) T j) M = (X j)^(p-1)*M')
    (con : subst (chartVariable (k := k) T j) F = (X j)^p*F') :
    polyhedron p M' F' = {y | ∀ C : Set (σ → ℝ), Convex ℝ C → IsUpperSet C →
      (∀ x ∈ polyhedron p M F, chartPoint T j x ∈ C) → y ∈ C} := by
  ext y
  constructor
  · intro hy C conv upper img
    apply hy C conv upper
    · apply (support_chart_iff T j hj (p-1) (by omega) M M' lin C).mpr
      exact fun a ha => img _ (fun _ _ _ hM _ => hM a ha)
    · apply (support_chart_iff T j hj p (by omega) F F' con C).mpr
      exact fun d hd => img _ (fun _ _ _ _ hF => hF d hd)
  · intro hy C conv upper hM hF
    apply hy C conv upper
    intro x hx
    exact hx (chartPoint T j ⁻¹' C) (convex_preimage_chartPoint T j C conv)
      (upper.preimage (chartPoint_monotone T j))
      ((support_chart_iff T j hj (p-1) (by omega) M M' lin C).mp hM)
      ((support_chart_iff T j hj p (by omega) F F' con C).mp hF)

variable (p : ℕ) [Fact p.Prime] [CharP k p]

omit [CharP k p] in
/-- Every p-divisible surviving exponent in the new chart still lies in
the polyhedron of its linear coefficient. -/
theorem prepared_strict_transform (T : Finset σ) (j : σ) (hj : j ∉ T) (M F M' F' : MvPowerSeries σ k)
    (lin : subst (chartVariable (k := k) T j) M = (X j)^(p-1)*M')
    (con : subst (chartVariable (k := k) T j) F = (X j)^p*F') (prep : IsPolyhedronPrepared p M F) :
    IsPolyhedronPrepared p M' F' := by
  have hp := (Fact.out : p.Prime).pos
  have hpp := (Fact.out : p.Prime).one_lt
  intro e he C conv upper hM _
  obtain ⟨d,hd,eq⟩ := (strict_support T j hj p F F' con (p • e)).mp he
  have mul : chartExponent T j d = p • (Finsupp.single j 1 + e) := by
    rw [eq,nsmul_add]
    simp
  obtain ⟨v,rfl⟩ := reflect_multiple T j hj p d _ mul
  have points := chartPoint_scaled T j p hp eq
  have pm (u : σ →₀ ℕ) : exponentPoint p (p • u) = latticePoint u := by
    ext i
    simp [exponentPoint,latticePoint,hp.ne']
  rw [pm,pm] at points
  rw [← points]
  exact prep v hd (chartPoint T j ⁻¹' C) (convex_preimage_chartPoint T j C conv)
    (upper.preimage (chartPoint_monotone T j))
    ((support_chart_iff T j hj (p-1) (by omega) M M' lin C).mp hM) (by simp)

/-- Minimality over all translations persists at the unshifted origin of
every permissible coordinate chart of a prepared Artin–Schreier equation. -/
theorem minimal_strict_transform (T : Finset σ) (j : σ) (hj : j ∉ T) (M F M' F' : MvPowerSeries σ k)
    (lin : subst (chartVariable (k := k) T j) M = (X j)^(p-1)*M')
    (con : subst (chartVariable (k := k) T j) F = (X j)^p*F') (prep : IsPolyhedronPrepared p M F)
    (s : MvPowerSeries σ k) :
    polyhedron p M' F' ⊆ polyhedron p M' (translate p M' F' s) :=
  polyhedron_subset_of_prepared p M' F' s (prepared_strict_transform p T j hj M F M' F' lin con prep)

/-- A permissible center and a prepared input produce a minimal output
without assuming the divided coefficients have already been constructed. -/
theorem exists_minimal_strict_transform (T : Finset σ) (j : σ) (hj : j ∉ T) (M F : MvPowerSeries σ k)
    (hM : M ∈ Ideal.span (X '' (insert j (T : Set σ))) ^ (p-1))
    (hF : F ∈ Ideal.span (X '' (insert j (T : Set σ))) ^ p) (prep : IsPolyhedronPrepared p M F) :
    ∃ M' F' : MvPowerSeries σ k,
      subst (chartVariable (k := k) T j) M = (X j)^(p-1)*M' ∧
      subst (chartVariable (k := k) T j) F = (X j)^p*F' ∧
      IsPolyhedronPrepared p M' F' ∧
      ∀ s, polyhedron p M' F' ⊆ polyhedron p M' (translate p M' F' s) := by
  obtain ⟨M',lin⟩ := exists_chart_division T j hj (p-1) M hM
  obtain ⟨F',con⟩ := exists_chart_division T j hj p F hF
  have hp := prepared_strict_transform p T j hj M F M' F' lin con prep
  exact ⟨M',F',lin,con,hp,fun s => polyhedron_subset_of_prepared p M' F' s hp⟩

end Resolution.ArtinSchreier
