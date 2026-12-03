import research.Resolution.FormalDoubleLineStalk

/-! When a double tangent line persists, a translation of z by a multiple of x
puts the new tangent equation back into the form z² while preserving x and y. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

private theorem double_line_shift (q : TernaryConicCoefficients k)
    (yy : q.yy = 0) (yz : q.yz = 0) (zz : q.zz = 1) (double : q.IsDoubleLine) :
    ∃ s : k, (shiftedConic k q 0 s).equation = (MvPolynomial.X 2)^2 ∧
      ∀ t : k, q.form ![1,0,t] = 0 ↔ t = s := by
  obtain ⟨j,l,hl⟩ := double
  let e := (![1,0,0] : Fin 3 → k)
  let v := (![0,0,1] : Fin 3 → k)
  have one : (1:k) = j*(l v)^2 := by
    simpa [v,TernaryConicCoefficients.form,ternaryConic_apply,zz] using hl v
  have nj : j ≠ 0 := by intro h; simp [h] at one
  have nv : l v ≠ 0 := by intro h; simp [h] at one
  let s := -l e / l v
  have root (t : k) : q.form ![1,0,t] = 0 ↔ t = s := by
    have vec : (![1,0,t] : Fin 3 → k) = e + t • v := by
      ext i
      fin_cases i <;> simp [e,v]
    rw [hl,vec,map_add,map_smul,smul_eq_mul]
    simp only [pow_two,mul_eq_zero,nj,false_or,or_self]
    change l e + t*l v = 0 ↔ t = -l e / l v
    rw [eq_div_iff nv]
    constructor <;> intro h <;> linear_combination h
  have zero := (root s).2 rfl
  have double' : q.IsDoubleLine := ⟨j,l,hl⟩
  have y := q.doubleLine_add_of_zero double' zero (![0,1,0] : Fin 3 → k)
  have z := q.doubleLine_add_of_zero double' zero v
  have o := zero
  simp [v,TernaryConicCoefficients.form,ternaryConic_apply,yy,yz,zz,Matrix.vecHead,Matrix.vecTail] at y z o
  have xy : q.xy = 0 := by linear_combination y-o
  have xz : q.xz + 2*s = 0 := by linear_combination z-o
  refine ⟨s,?_,root⟩
  simp [shiftedConic,TernaryConicCoefficients.equation,zero,yy,yz,zz,xy,xz]

/-- A new double tangent line admits a unique shift of the normal coordinate.
The induced isomorphism of complete hypersurfaces fixes the exceptional parameter
and the other chart coordinate. -/
theorem normalize_persistent_double_line (H : Series k) (q : TernaryConicCoefficients k)
    (tangent : truncTotal 3 H = q.equation) (yy : q.yy = 0) (yz : q.yz = 0)
    (zz : q.zz = 1) (double : q.IsDoubleLine) :
    ∃ s : k, truncTotal 3 (shear k 0 s H) = (MvPolynomial.X 2)^2 ∧
      (∀ t : k, q.form ![1,0,t] = 0 ↔ t = s) ∧
      ∃ E : (Series k ⧸ Ideal.span {H}) ≃+* (Series k ⧸ Ideal.span {shear k 0 s H}),
        E (surfaceProjection k H (X 0)) = surfaceProjection k (shear k 0 s H) (X 0) ∧
        E (surfaceProjection k H (X 1)) = surfaceProjection k (shear k 0 s H) (X 1) := by
  obtain ⟨s,eq,unique⟩ := double_line_shift k q yy yz zz double
  refine ⟨s,(trunc_shear_of_tangent k H q 0 s tangent).trans eq,unique,surfaceShear k H 0 s,?_⟩
  simp [surfaceShear_coeff]

end Resolution.Lipman.FormalPointChart
