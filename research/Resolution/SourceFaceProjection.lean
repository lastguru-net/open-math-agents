import research.Resolution.MixedSourceWeights

/-! A supporting source weight gives the actual minimum projected sum
on the original Artin–Schreier characteristic polyhedron. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp
variable {k : Type*} [Field k]

private def sourceLinearForm (w : Fin 2 → ℕ) (x : Fin 3 → ℝ) :=
  ((w 0:ℝ)+w 1)*x 0 + w 1*(x 1+x 2)

private theorem sourceLinearForm_exponent (w : Fin 2 → ℕ) (q : ℕ) (v : Fin 3 →₀ ℕ) :
    sourceLinearForm w (exponentPoint q v) = (sourcePointWeight w v:ℝ)/q := by
  rw [sourcePointWeight,degree_eq_sum,Fin.sum_univ_three]
  simp only [sourceLinearForm,exponentPoint,Nat.cast_add,Nat.cast_mul]
  ring

/-- The projected slope read from a balanced supporting weight. -/
theorem balanced_source_slope (p : ℕ) (hp : 0 < p) (w : Fin 2 → ℕ) (pw : 0 < w 1)
    (v : Fin 3 →₀ ℕ) (D d e : ℝ) (front : 0 < (p:ℝ)*D-v 0)
    (balance : ((w 0:ℝ)+w 1)*D+w 1*(d+e) = (sourcePointWeight w v:ℝ)/p) :
    ((v 1:ℝ)+v 2-p*(d+e))/((p:ℝ)*D-v 0) = ((w 0:ℝ)+w 1)/w 1 := by
  let H : ℝ := (sourcePointWeight w v:ℝ)/p
  let s : ℝ := w 1
  let r : ℝ := (w 0:ℝ)+w 1
  let B := r/s
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have sp : 0 < s := by dsimp [s]; exact_mod_cast pw
  have norm : B*s=r := div_mul_cancel₀ _ sp.ne'
  change r*D+s*(d+e)=H at balance
  change _ = B
  have eq := sourceLinearForm_exponent w p v
  change r*((v 0:ℝ)/p)+s*((v 1:ℝ)/p+(v 2:ℝ)/p)=H at eq
  rw [← balance] at eq
  field_simp [pp.ne'] at eq
  apply (div_eq_iff front.ne').mpr
  apply (mul_left_inj' sp.ne').mp
  calc _ = s*((v 1:ℝ)+v 2-p*(d+e)) := mul_comm _ _
       _ = r*((p:ℝ)*D-v 0) := by linarith only [eq]
       _ = B*((p:ℝ)*D-v 0)*s := by rw [mul_right_comm,norm]

/-- The source exponent selected by the supporting coefficients attains
the minimum of y₂+y₃ on the projected polygon. -/
theorem projected_face_of_source_weights (p : ℕ) (hp : 1 < p) (w : Fin 2 → ℕ) (pw : 0 < w 1)
    (M F : MvPowerSeries (Fin 3) k) (v : Fin 3 →₀ ℕ) (active : coeff v F ≠ 0)
    (lin : ∀ b, coeff b M ≠ 0 → (p-1)*sourcePointWeight w v ≤ p*sourcePointWeight w b)
    (con : ∀ b, coeff b F ≠ 0 → sourcePointWeight w v ≤ sourcePointWeight w b)
    (D d e : ℝ) (front : 0 < (p:ℝ)*D-v 0)
    (balance : ((w 0:ℝ)+w 1)*D+w 1*(d+e) = (sourcePointWeight w v:ℝ)/p) :
    IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' projectedRegion (polyhedron p M F) D d e)
      (((v 1:ℝ)+v 2-p*(d+e))/((p:ℝ)*D-v 0)) := by
  let H : ℝ := (sourcePointWeight w v:ℝ)/p
  let s : ℝ := w 1
  let r : ℝ := (w 0:ℝ)+w 1
  have sp : 0 < s := by dsimp [s]; exact_mod_cast pw
  have pp : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have qp : 0 < ((p-1 : ℕ):ℝ) := by exact_mod_cast (show 0<p-1 by omega)
  have support (x) (hx : x ∈ polyhedron p M F) : H ≤ sourceLinearForm w x := by
    apply hx {z | H ≤ sourceLinearForm w z}
    · intro y hy z hz a b ha hb sum
      have form : sourceLinearForm w (a • y+b • z) = a*sourceLinearForm w y+b*sourceLinearForm w z := by
        change r*(a*y 0+b*z 0)+s*((a*y 1+b*z 1)+(a*y 2+b*z 2)) =
          a*(r*y 0+s*(y 1+y 2))+b*(r*z 0+s*(z 1+z 2))
        ring
      change H ≤ sourceLinearForm w (a • y+b • z)
      rw [form]
      calc H = a*H+b*H := by rw [← add_mul,sum,one_mul]
           _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)
    · intro y z yz hy
      change H ≤ sourceLinearForm w y at hy
      change H ≤ sourceLinearForm w z
      apply hy.trans
      exact add_le_add (mul_le_mul_of_nonneg_left (yz 0) (by dsimp [r]; positivity : 0 ≤ r))
        (mul_le_mul_of_nonneg_left (add_le_add (yz 1) (yz 2)) sp.le)
    · intro b hb
      change _ ≤ sourceLinearForm w _
      rw [sourceLinearForm_exponent]
      change (sourcePointWeight w v:ℝ)/p ≤ _
      apply (div_le_div_iff₀ pp qp).mpr
      simpa only [mul_comm] using (show ((p-1 : ℕ):ℝ)*(sourcePointWeight w v:ℝ) ≤
        (p:ℝ)*(sourcePointWeight w b:ℝ) by exact_mod_cast lin b hb)
    · intro b hb
      change _ ≤ sourceLinearForm w _
      rw [sourceLinearForm_exponent]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (con b hb)) pp.le
  let B := r/s
  have norm : B*s=r := div_mul_cancel₀ _ sp.ne'
  change r*D+s*(d+e)=H at balance
  have estimate (x : Fin 3 → ℝ) (hz : H ≤ sourceLinearForm w x) (small : x 0 < D) :
      B ≤ (x 1-d)/(D-x 0)+(x 2-e)/(D-x 0) := by
    rw [← add_div]
    apply (le_div_iff₀ (sub_pos.mpr small)).mpr
    apply le_of_mul_le_mul_right _ sp
    change H ≤ r*x 0+s*(x 1+x 2) at hz
    calc B*(D-x 0)*s = r*(D-x 0) := by rw [mul_right_comm,norm]
         _ ≤ _ := by linarith only [hz,balance]
  have exactFace := balanced_source_slope p (by omega) w pw v D d e front balance
  have idx : spaceIndex (v 0) (v 1) (v 2)=v := by ext j; fin_cases j <;> rfl
  have atv := coefficient_projected_point p (by omega) M F D d e (v 0) (v 1) (v 2) front (idx ▸ active)
  refine ⟨⟨_,atv,?_⟩,?_⟩
  · change _/_+_/_=_
    rw [← add_div]; congr 1; ring
  · rintro _ ⟨u,⟨z,hz,small,h1,h2⟩,rfl⟩
    exact exactFace.le.trans ((estimate z (support z hz) small).trans (add_le_add h1 h2))

end Resolution.ArtinSchreier
