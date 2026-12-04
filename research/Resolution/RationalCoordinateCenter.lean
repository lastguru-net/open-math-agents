import research.Resolution.EquimultipleCoordinateChart

/-! Completed blowup charts of coordinate centers at arbitrary rational
points of the exceptional fiber. Only the coordinates in the center
participate in the change of direction. -/

noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable
variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]

def centerDirection (T : Finset σ) (a : σ → k) (i : σ) : k := if i ∈ T then a i else 0

def centerVariable (T : Finset σ) (j : σ) (a : σ → k) (i : σ) : MvPowerSeries σ k :=
  if i ∈ T then (X i+C (a i))*X j else X i

theorem center_pullback (T : Finset σ) (j : σ) (hj : j ∉ T) (a : σ → k) (f : MvPowerSeries σ k) :
    subst (centerVariable T j a) f =
      subst (chartVariable T j) (subst (shearVariable j (centerDirection T a)) f) := by
  have hb := chart_hasSubst (k := k) T j
  rw [subst_comp_subst_apply (shear_hasSubst j _) hb]
  congr 1
  ext1 i
  by_cases ij : i = j
  · subst i
    simp [shearVariable,centerVariable,subst_X hb,chartVariable,hj]
  · rw [shearVariable,if_neg ij,subst_add hb,subst_mul hb,subst_C,subst_X hb,subst_X hb]
    by_cases hi : i ∈ T <;> simp [chartVariable,centerVariable,centerDirection,hj,hi,mul_comm,mul_add]

/-- A shear toward a point over the center preserves every ordinary
power of the ideal defining that center. -/
theorem center_shear_mem (T : Finset σ) (j : σ) (a : σ → k) (m : ℕ) (f : MvPowerSeries σ k)
    (h : f ∈ Ideal.span (X '' (insert j (T : Set σ)))^m) :
    subst (shearVariable j a) f ∈ Ideal.span (X '' (insert j (T : Set σ)))^m := by
  let I := Ideal.span (X '' (insert j (T : Set σ))) (α := MvPowerSeries σ k)
  let φ := (substAlgHom (R := k) (shear_hasSubst j a)).toRingHom
  have xi (i : σ) (hi : i ∈ insert j (T : Set σ)) : X i ∈ I := Ideal.subset_span ⟨i,hi,rfl⟩
  have stable : I.map φ ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change substAlgHom (R := k) (shear_hasSubst j a) (X i) ∈ I
    rw [substAlgHom_apply]
    rw [subst_X (shear_hasSubst j a),shearVariable]
    split
    · exact xi j (Set.mem_insert _ _)
    · exact I.add_mem (xi i hi) (I.mul_mem_left _ (xi j (Set.mem_insert _ _)))
  have high : (I^m).map φ ≤ I^m := by rw [Ideal.map_pow]; gcongr
  have image := high (Ideal.mem_map_of_mem φ h)
  simpa only [φ,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,substAlgHom_apply] using image

/-- Every rational point of the fiber admits the strict transform of an
equimultiple equation. Retaining its order forces the sheared tangent
form to involve only the nonexceptional center coordinates. -/
theorem rational_center_transform (T : Finset σ) (j : σ) (hj : j ∉ T) (a : σ → k)
    (m : ℕ) (f : MvPowerSeries σ k) (ord : f.order = m)
    (along : f ∈ Ideal.span (X '' (insert j (T : Set σ)))^m) :
    ∃ g : MvPowerSeries σ k, subst (centerVariable T j a) f = X j^m*g ∧ g.order ≤ m ∧
      (g.order = m → ∀ d : σ →₀ ℕ, coeff d (subst (shearVariable j (centerDirection T a)) f) ≠ 0 →
        d.degree = m → ∑ i ∈ T, d i = m ∧ d j = 0 ∧
          coeff d g = coeff d (subst (shearVariable j (centerDirection T a)) f)) := by
  rw [center_pullback T j hj]
  let F := subst (shearVariable j (centerDirection T a)) f
  have mem := center_shear_mem T j (centerDirection T a) m f along
  obtain ⟨g,div⟩ := exists_chart_division T j hj m F mem
  exact ⟨g,div,center_transform_order T j hj m F g ((order_shear j _ f).trans ord) div⟩

end Resolution.PointTransform
