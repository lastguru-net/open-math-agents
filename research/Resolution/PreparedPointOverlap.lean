import research.Resolution.PreparedPointTangent

/-! Changing the chosen nonzero projective coordinate at a rational
exceptional point preserves the prepared order on formal pure covers. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries PointTransform
variable {σ : Type} {k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
private abbrev S (σ : Type) (k : Type*) [Field k] := MvPowerSeries σ k

/-- Coordinate substitution from the l-chart at a to the j-chart at b
over the same projective point. The exceptional parameters differ by a unit. -/
private theorem overlap_subst (l j : σ) (a b : σ → k) (nz : direction j b l ≠ 0)
    (same : ∀ i, direction l a i * direction j b l = direction j b i) :
    ∃ (u : (S σ k)ˣ) (v : σ → S σ k), (∀ i, constantCoeff (v i) = 0) ∧
      v l = (u : S σ k)*X j ∧ ∀ i, subst v (pointVariable l a i) = pointVariable j b i := by
  let V (i : σ) : S σ k := if i = j then 1 else X i+C (b i)
  have cV (i : σ) : constantCoeff (V i) = direction j b i := by by_cases h : i = j <;> simp [V,direction,h]
  obtain ⟨u,hu⟩ := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ((cV l).trans_ne nz))
  let v (i : σ) : S σ k := if i = l then (u : S σ k)*X j else V i*(↑u⁻¹ : S σ k)-C (a i)
  have cc (i : σ) : constantCoeff (v i) = 0 := by
    by_cases il : i = l
    · simp [v,il]
    · have eq := same i
      rw [direction,if_neg il,← cV l,← hu] at eq
      have inverse : constantCoeff (↑u : S σ k)*constantCoeff (↑u⁻¹ : S σ k) = 1 := by
        rw [← map_mul,Units.mul_inv,map_one]
      simp only [v,if_neg il,map_sub,map_mul,cV,constantCoeff_C,sub_eq_zero]
      rw [← eq,mul_assoc,inverse,mul_one]
  have hv : HasSubst v := ⟨fun i => cc i ▸ IsNilpotent.zero,fun _ => Set.toFinite _⟩
  have pv (i : σ) : pointVariable j b i = V i*X j := by by_cases ij : i = j <;> simp [pointVariable,V,ij]
  refine ⟨u,v,cc,by simp [v],fun i => ?_⟩
  rw [pv,pointVariable]
  split_ifs with il
  · rw [subst_X hv]
    simp [v,il,hu]
  · rw [subst_mul hv,subst_add hv,subst_X hv,subst_C,subst_X hv]
    simp [v,il,← mul_assoc]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- Normalizing the same projective direction by another nonzero
coordinate can only increase the prepared order. The reverse comparison
follows by interchanging the two charts. -/
theorem overlap_divisible_order_le {m : ℕ} (div : p ∣ m) (l j : σ) (a b : σ → k) (nz : direction j b l ≠ 0)
    (same : ∀ i, direction l a i * direction j b l = direction j b i)
    (f g h : S σ k) (left : subst (pointVariable l a) f = X l^m*g)
    (right : subst (pointVariable j b) f = X j^m*h) : (prepared p g).order ≤ (prepared p h).order := by
  obtain ⟨u,v,cc,vl,eq⟩ := overlap_subst l j a b nz same
  have hv : HasSubst v := ⟨fun i => cc i ▸ IsNilpotent.zero,fun _ => Set.toFinite _⟩
  have comp := congrArg (subst v) left
  rw [subst_comp_subst_apply (point_hasSubst l a) hv,show (fun i => subst v (pointVariable l a i)) = _ from funext eq,
    right,subst_mul hv,subst_pow hv,subst_X hv,vl,mul_pow] at comp
  have xx : (X j : S σ k) ≠ 0 := by
    intro bad
    have eq := congrArg (coeff (Finsupp.single j 1)) bad
    simp [coeff_X] at eq
  have rep : h = (u : S σ k)^m*subst v g := by
    apply mul_left_cancel₀ (pow_ne_zero m xx)
    rw [comp]
    ring
  obtain ⟨n,hn⟩ := div
  have factor : ((u : S σ k)^n)^p = (u : S σ k)^m := by rw [← pow_mul, mul_comm n p,← hn]
  have shifted : h-((u : S σ k)^n*subst v (rootPart p g))^p = (u : S σ k)^m*subst v (prepared p g) := by
    rw [rep,mul_pow,factor,prepared,subst_sub hv,subst_pow hv,mul_sub]
  have one : 1 ≤ ⨅ i, (v i).order := le_iInf fun i => one_le_order_iff_constCoeff_eq_zero.mpr (cc i)
  have bound : (prepared p g).order ≤ (subst v (prepared p g)).order :=
    (le_mul_of_one_le_left' one).trans (le_order_subst hv _)
  have last := weightedOrder_translate_le_prepared p h ((u : S σ k)^n*subst v (rootPart p g)) (fun _ => 1)
  rw [shifted] at last
  exact bound.trans ((le_add_self.trans le_order_mul).trans last)

/-- Overlap comparison for the ordinary point blowup. -/
theorem overlap_prepared_order_le (l j : σ) (a b : σ → k) (nz : direction j b l ≠ 0)
    (same : ∀ i, direction l a i * direction j b l = direction j b i)
    (f g h : S σ k) (left : subst (pointVariable l a) f = X l^p*g)
    (right : subst (pointVariable j b) f = X j^p*h) : (prepared p g).order ≤ (prepared p h).order :=
  overlap_divisible_order_le p (dvd_refl _) l j a b nz same f g h left right

/-- The prepared order is intrinsic to the projective direction, including
when the two affine descriptions use different exceptional parameters. -/
theorem overlap_prepared_order (l j : σ) (a b : σ → k) (nz : direction j b l ≠ 0)
    (same : ∀ i, direction l a i * direction j b l = direction j b i)
    (f g h : S σ k) (left : subst (pointVariable l a) f = X l^p*g)
    (right : subst (pointVariable j b) f = X j^p*h) : (prepared p g).order = (prepared p h).order := by
  apply le_antisymm (overlap_prepared_order_le p l j a b nz same f g h left right)
  have inverse : direction l a j * direction j b l = 1 := (same j).trans (by simp [direction])
  have non : direction l a j ≠ 0 := fun eq => zero_ne_one ((zero_mul _).symm.trans (eq ▸ inverse))
  apply overlap_prepared_order_le p j l b a non _ f h g right left
  intro i
  rw [← same i,mul_assoc,mul_comm (direction j b l),inverse,mul_one]

end Resolution.Inseparable
