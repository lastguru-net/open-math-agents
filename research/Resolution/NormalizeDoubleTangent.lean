import research.Resolution.ConicCoordinateSwap
import research.Resolution.FormalDirectionalCubic
import research.Resolution.FormalDoubleLineStepRing

/-! Put any nonzero double-line tangent in the form z² over the original
field, using coordinate changes and multiplication by a unit. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open IsLocalRing MvPowerSeries
universe u
variable {k : Type u} [Field k]

private def squareConic (j a b c : k) : TernaryConicCoefficients k :=
  ⟨j*a^2,2*j*a*b,2*j*a*c,j*b^2,2*j*b*c,j*c^2⟩

private theorem coefficients_of_double (q : TernaryConicCoefficients k) (double : q.IsDoubleLine) :
    ∃ j a b c, q = squareConic j a b c := by
  obtain ⟨j,l,eq⟩ := double
  let x : Fin 3 → k := ![1,0,0]
  let y : Fin 3 → k := ![0,1,0]
  let z : Fin 3 → k := ![0,0,1]
  let a := l x
  let b := l y
  let c := l z
  have xx : q.xx = j*a^2 := by simpa [x,TernaryConicCoefficients.form,ternaryConic_apply] using eq x
  have yy : q.yy = j*b^2 := by simpa [y,TernaryConicCoefficients.form,ternaryConic_apply] using eq y
  have zz : q.zz = j*c^2 := by simpa [z,TernaryConicCoefficients.form,ternaryConic_apply] using eq z
  have xy := eq (x+y)
  have xz := eq (x+z)
  have yz := eq (y+z)
  simp only [map_add l] at xy xz yz
  change _ = j*(a+b)^2 at xy
  change _ = j*(a+c)^2 at xz
  change _ = j*(b+c)^2 at yz
  simp [x,y,z,TernaryConicCoefficients.form,ternaryConic_apply,xx,yy,zz] at xy xz yz
  have hxy : q.xy = 2*j*a*b := by linear_combination xy
  have hxz : q.xz = 2*j*a*c := by linear_combination xz
  have hyz : q.yz = 2*j*b*c := by linear_combination yz
  exact ⟨j,a,b,c,by cases q; simp_all [squareConic]⟩

private theorem shift_square (j a b c t : k) :
    shiftedConic k (squareConic j a b c) 0 t = squareConic j (a+c*t) b c := by
  simp [squareConic,shiftedConic,TernaryConicCoefficients.form,ternaryConic_apply]
  ring_nf
  simp

private theorem swap_xy_square (j a b c : k) : (squareConic j a b c).swapFirst 1 = squareConic j b a c := by
  simp [squareConic,TernaryConicCoefficients.swapFirst]
  ring

private theorem swap_xz_square (j a b c : k) : (squareConic j a b c).swapFirst 2 = squareConic j c b a := by
  simp [squareConic,TernaryConicCoefficients.swapFirst]
  ring_nf
  simp

private def swappedSurface (F : Series k) (i : Fin 3) :
    Surface k F ≃+* Surface k (swappedEquation k i F) :=
  Ideal.quotientEquiv _ _ (swappedEquation k i).toRingEquiv (by rw [Ideal.map_span,Set.image_singleton]; rfl)

private theorem scale_to_monic (H : Series k) (t : k) (nt : t ≠ 0)
    (initial : truncTotal 3 H = MvPolynomial.C t * (MvPolynomial.X 2)^2) :
    ∃ G : Series k, truncTotal 3 G = (MvPolynomial.X 2)^2 ∧ Nonempty (Surface k H ≃+* Surface k G) := by
  let G := t⁻¹ • H
  have eqIdeal : Ideal.span {G} = Ideal.span {H} := by
    rw [show G = algebraMap k (Series k) t⁻¹ * H from Algebra.smul_def _ _]
    exact Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr (inv_ne_zero nt)).map _) H
  refine ⟨G,?_,⟨Ideal.quotEquivOfEq eqIdeal.symm⟩⟩
  change truncTotal 3 (t⁻¹ • H) = _
  rw [map_smul,initial,Algebra.smul_def,MvPolynomial.algebraMap_eq,← mul_assoc,← map_mul,
    inv_mul_cancel₀ nt,map_one,one_mul]

private theorem normalize_last_coefficient (j a b c : k) (nj : j ≠ 0) (nc : c ≠ 0) (F : Series k)
    (initial : truncTotal 3 F = (squareConic j a b c).equation) :
    ∃ G : Series k, truncTotal 3 G = (MvPolynomial.X 2)^2 ∧ Nonempty (Surface k F ≃+* Surface k G) := by
  let f := shear k 0 (-a/c) F
  let g := swappedEquation k 1 f
  let h := shear k 0 (-b/c) g
  have kill (d : k) : d+c*(-d/c) = 0 := by field_simp; ring
  have tf : truncTotal 3 f = (squareConic j 0 b c).equation := by
    rw [show f = _ from rfl,trunc_shear_of_tangent _ _ _ _ _ initial,shift_square,kill]
  have tg : truncTotal 3 g = (squareConic j b 0 c).equation :=
    swap_xy_square j 0 b c ▸ (squareConic j 0 b c).swapFirst_tangent 1 f tf
  have th : truncTotal 3 h = (squareConic j 0 0 c).equation := by
    rw [show h = _ from rfl,trunc_shear_of_tangent _ _ _ _ _ tg,shift_square,kill]
  let t := j*c^2
  have nt : t ≠ 0 := mul_ne_zero nj (pow_ne_zero _ nc)
  have e : Surface k F ≃+* Surface k h :=
    ((surfaceShear k F 0 (-a/c)).trans (swappedSurface f 1)).trans (surfaceShear k g 0 (-b/c))
  have lead : truncTotal 3 h = MvPolynomial.C t * (MvPolynomial.X 2)^2 := by
    simpa [squareConic,TernaryConicCoefficients.equation,t] using th
  obtain ⟨G,normalized,⟨d⟩⟩ := scale_to_monic h t nt lead
  exact ⟨G,normalized,⟨e.trans d⟩⟩

/-- A normalized equation defines the same complete local ring, in every
characteristic and over the original coefficient field. -/
theorem normal_form_of_double_tangent (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0)
    (double : q.IsDoubleLine) :
    ∃ G : Series k, truncTotal 3 G = (MvPolynomial.X 2)^2 ∧ Nonempty (Surface k F ≃+* Surface k G) := by
  obtain ⟨j,a,b,c,rfl⟩ := coefficients_of_double q double
  have nj : j ≠ 0 := by rintro rfl; simp [squareConic,planeConic] at nz
  by_cases nc : c ≠ 0
  · exact normalize_last_coefficient j a b c nj nc F initial
  by_cases na : a ≠ 0
  · have tangent := (squareConic j a b c).swapFirst_tangent 2 F initial
    rw [swap_xz_square] at tangent
    obtain ⟨G,t,⟨e⟩⟩ := normalize_last_coefficient j c b a nj na _ tangent
    exact ⟨G,t,⟨(swappedSurface F 2).trans e⟩⟩
  have nb : b ≠ 0 := by rintro rfl; simp_all [squareConic,planeConic]
  have tg := (squareConic j a b c).swapFirst_tangent 1 F initial
  rw [swap_xy_square] at tg
  have th := (squareConic j b a c).swapFirst_tangent 2 _ tg
  rw [swap_xz_square] at th
  obtain ⟨G,t,⟨e⟩⟩ := normalize_last_coefficient j c a b nj nb _ th
  exact ⟨G,t,⟨((swappedSurface F 1).trans (swappedSurface _ 2)).trans e⟩⟩

end Resolution.Lipman.FormalPointChart
