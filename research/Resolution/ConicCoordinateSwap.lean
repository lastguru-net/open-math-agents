import research.Resolution.FormalCoordinateCharts

/-! The tangent form, its radical, and its equation under a coordinate exchange. -/

noncomputable section
namespace Resolution.Lipman.TernaryConicCoefficients
open MvPowerSeries FormalPointChart
variable {k : Type*} [Field k]

def swapFirst (q : TernaryConicCoefficients k) (i : Fin 3) : TernaryConicCoefficients k :=
  ![q,⟨q.yy,q.xy,q.yz,q.xx,q.xz,q.zz⟩,⟨q.zz,q.yz,q.xz,q.yy,q.xy,q.xx⟩] i

def swapVector (i : Fin 3) : (Fin 3 → k) →ₗ[k] (Fin 3 → k) :=
  LinearMap.pi fun j => LinearMap.proj (Equiv.swap 0 i j)

theorem swapVector_invol (i : Fin 3) (v : Fin 3 → k) : swapVector i (swapVector i v) = v := by
  ext j
  change v (Equiv.swap 0 i (Equiv.swap 0 i j)) = v j
  rw [Equiv.swap_apply_self]

theorem swapFirst_apply (q : TernaryConicCoefficients k) (i : Fin 3) (v : Fin 3 → k) :
    (q.swapFirst i).form (swapVector i v) = q.form v := by
  fin_cases i <;> simp [form,ternaryConic_apply,swapFirst,swapVector,Equiv.swap_apply_def] <;> ring

theorem swapFirst_nondouble (q : TernaryConicCoefficients k) (i : Fin 3) (nd : ¬ q.IsDoubleLine) :
    ¬ (q.swapFirst i).IsDoubleLine := by
  rintro ⟨j,l,eq⟩
  exact nd ⟨j,l.comp (swapVector i),fun v => (q.swapFirst_apply i v).symm.trans (eq _)⟩

theorem radical_of_swapFirst (q : TernaryConicCoefficients k) (i : Fin 3) (v : Fin 3 → k)
    (rad : v ∈ (q.swapFirst i).form.radical) : swapVector i v ∈ q.form.radical := by
  obtain ⟨zero,add⟩ := QuadraticMap.mem_radical_iff'.mp rad
  apply QuadraticMap.mem_radical_iff'.mpr
  constructor
  · rw [← q.swapFirst_apply i,swapVector_invol]
    exact zero
  · intro y
    rw [← q.swapFirst_apply i (swapVector i v + y),map_add,swapVector_invol,add,q.swapFirst_apply]

theorem swapFirst_tangent (q : TernaryConicCoefficients k) (i : Fin 3) (F : Series k)
    (tangent : truncTotal 3 F = q.equation) :
    truncTotal 3 (swappedEquation k i F) = (q.swapFirst i).equation := by
  rw [swappedEquation,trunc_rename,tangent]
  fin_cases i <;> simp [equation,swapFirst,Equiv.swap_apply_def] <;> ring

theorem planeConic_ne_zero_of_nondouble (q : TernaryConicCoefficients k) (nd : ¬ q.IsDoubleLine) :
    planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by
  intro zero
  obtain ⟨a,b,c,d,e,f⟩ := planeConic_coefficients (A := (0 : k)) (B := 0) (C' := 0)
    (D := 0) (E := 0) (F := 0) (zero.trans (by simp [planeConic]))
  exact nd ⟨0,0,fun w => by simp [form,ternaryConic_apply,a,b,c,d,e,f]⟩

end Resolution.Lipman.TernaryConicCoefficients
