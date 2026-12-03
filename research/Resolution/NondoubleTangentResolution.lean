import research.Resolution.BinaryTangentResolution

/-! Resolution of a normal surface hypersurface whose quadratic tangent cone
is any conic other than a double line, over a perfect field. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable {k : Type u} [Field k] [PerfectField k]

private theorem binary_square_of_disc_zero (q : BinaryQuadratic k) (zero : q.disc = 0) :
    ∃ j h i : k, q.a = j*h^2 ∧ q.b = 2*j*h*i ∧ q.c = j*i^2 := by
  have det : q.b^2 = 4*q.a*q.c := sub_eq_zero.mp zero
  by_cases two : (2 : k) = 0
  · have four : (4 : k) = 0 := by linear_combination 2*two
    have b : q.b = 0 := by simpa [four] using det
    have : CharP k 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr two
    obtain ⟨h,hh⟩ := (PerfectRing.bijective_frobenius (R := k) (p := 2)).surjective q.a
    obtain ⟨i,hi⟩ := (PerfectRing.bijective_frobenius (R := k) (p := 2)).surjective q.c
    exact ⟨1,h,i,by simpa using hh.symm,by simp [two,b],by simpa using hi.symm⟩
  by_cases a : q.a = 0
  · have b : q.b = 0 := by simpa [a] using det
    exact ⟨q.c,0,1,by simp [a],by simp [b],by simp⟩
  refine ⟨q.a,1,q.b/(2*q.a),by simp,?_,?_⟩
  · field_simp [a,two]
  · field_simp [a,two]
    linear_combination -det

private theorem centered_disc_ne_zero (q : TernaryConicCoefficients k)
    (xx : q.xx = 0) (xy : q.xy = 0) (xz : q.xz = 0) (nd : ¬ q.IsDoubleLine) :
    (BinaryQuadratic.mk q.yy q.yz q.zz).disc ≠ 0 := by
  intro zero
  obtain ⟨j,h,i,yy,yz,zz⟩ := binary_square_of_disc_zero _ zero
  change q.yy = _ at yy
  change q.yz = _ at yz
  change q.zz = _ at zz
  let l : (Fin 3 → k) →ₗ[k] k := h • LinearMap.proj 1 + i • LinearMap.proj 2
  apply nd
  refine ⟨j,l,fun v => ?_⟩
  change q.xx*(v 0*v 0)+q.xy*(v 0*v 1)+q.xz*(v 0*v 2)+q.yy*(v 1*v 1)+q.yz*(v 1*v 2)+q.zz*(v 2*v 2) = j*(h*v 1+i*v 2)^2
  rw [xx,xy,xz,yy,yz,zz]
  ring

private theorem binary_presentation (F : Series k) (q : TernaryConicCoefficients k)
    (jet : truncTotal 3 F = q.equation) (nd : ¬ q.IsDoubleLine) (sing : q.form.radical ≠ ⊥) :
    ∃ (G : Series k) (b : BinaryQuadratic k), Nonempty (Surface k F ≃+* Surface k G) ∧
      b.disc ≠ 0 ∧ G-b.eval (X 1) (X 2) ∈ maximalIdeal (Series k)^3 := by
  obtain ⟨w,rad,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot sing
  have ex : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact nw (funext h)
  obtain ⟨i,nonzero⟩ := ex
  let Q := q.swapFirst i
  let v := TernaryConicCoefficients.swapVector i w
  have first : v 0 ≠ 0 := by simpa [v,TernaryConicCoefficients.swapVector] using nonzero
  have rv : v ∈ Q.form.radical := by
    obtain ⟨val,tr⟩ := QuadraticMap.mem_radical_iff'.mp rad
    apply QuadraticMap.mem_radical_iff'.mpr
    refine ⟨(q.swapFirst_apply i w).trans val,fun z => ?_⟩
    let sw := TernaryConicCoefficients.swapVector (k := k) i
    have invol : sw (sw z) = z := TernaryConicCoefficients.swapVector_invol i z
    calc
      Q.form (v+z) = Q.form (sw (w+sw z)) := by rw [sw.map_add,invol]
      _ = q.form (w+sw z) := q.swapFirst_apply i _
      _ = q.form (sw z) := tr _
      _ = Q.form z := by rw [← q.swapFirst_apply i (sw z)]; exact congrArg Q.form invol
  let r := (v 0)⁻¹*v 1
  let s := (v 0)⁻¹*v 2
  have norm : (v 0)⁻¹ • v = ![1,r,s] := by
    ext j
    fin_cases j
    · exact inv_mul_cancel₀ first
    · rfl
    · rfl
  have axis := norm ▸ Q.form.radical.smul_mem (v 0)⁻¹ rv
  let T := shiftedConic k Q r s
  have xx : T.xx = 0 := (QuadraticMap.mem_radical_iff'.mp axis).1
  obtain ⟨xy,xz⟩ := (centered_radical_iff k T xx).mp ((radical_direction_iff k Q r s xx).mpr axis)
  have gd := good_coordinate_of_nonzero_at_singular_vector Q.form (q.swapFirst_nondouble i nd) axis
    (x := LinearMap.proj 0) (by simp)
  have discr := centered_disc_ne_zero T xx xy xz
    (good_coordinate_excludes_double_line (Q.good_coordinate_of_same_binary_part T rfl rfl rfl gd))
  let G := swappedEquation k i F
  let E : Surface k F ≃+* Surface k G := Ideal.quotientEquiv _ _ (swappedEquation k i).toRingEquiv
    (by rw [Ideal.map_span,Set.image_singleton]; rfl)
  let b := BinaryQuadratic.mk T.yy T.yz T.zz
  refine ⟨shear k r s G,b,⟨E.trans (surfaceShear k G r s)⟩,discr,?_⟩
  have init : truncTotal 3 (shear k r s G) = T.equation :=
    trunc_shear_of_tangent k G Q r s (q.swapFirst_tangent i F jet)
  have high := sub_truncTotal_mem_maximalIdeal_pow (shear k r s G) 3
  rw [init] at high
  change shear k r s G - (C T.yy * X 1^2+C T.yz * X 1 * X 2+C T.zz * X 2^2) ∈ _
  simpa [TernaryConicCoefficients.equation,xx,xy,xz] using high

/-- Finite resolution depth follows from normality and the initial tangent
conic, including arbitrary higher-order terms and characteristic two. -/
theorem finite_depth_of_nondouble_tangent (F : Series k) (q : TernaryConicCoefficients k)
    [IsDomain (Surface k F)] [IsIntegrallyClosed (Surface k F)]
    (jet : truncTotal 3 F = q.equation) (nd : ¬ q.IsDoubleLine) :
    ∃ n : ℕ, RegularFormalFibers n k F := by
  by_cases smooth : q.form.radical = ⊥
  · exact ⟨0,regular_formal_fiber_of_ordinary_double_point k F q jet smooth⟩
  obtain ⟨G,b,⟨E⟩,disc,jetG⟩ := binary_presentation F q jet nd smooth
  let : IsDomain (Surface k G) := E.symm.injective.isDomain E.symm.toRingHom
  let : IsIntegrallyClosed (Surface k G) := IsIntegrallyClosed.of_equiv E
  obtain ⟨n,d⟩ := b.finite_depth_of_binary_tangent disc G jetG
  let : IsLocalRing (Surface k F) := IsLocalRing.of_surjective' _ (show Function.Surjective (surfaceProjection k F) from Ideal.Quotient.mk_surjective)
  let : IsLocalRing (Surface k G) := IsLocalRing.of_surjective' _ (show Function.Surjective (surfaceProjection k G) from Ideal.Quotient.mk_surjective)
  exact ⟨n,regular_formal_fibers_of_equiv F G E (surface_center_of_equiv F G E) n d⟩

end Resolution.Lipman.FormalPointChart

namespace Resolution
open AlgebraicGeometry CategoryTheory IsLocalRing MvPowerSeries Lipman Lipman.FormalPointChart
universe u

/-- The completed singularity is normal and has a nonzero quadratic tangent
cone other than a double line. -/
def HasNormalNondoubleTangent (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : PerfectField K) (F : Series K) (q : TernaryConicCoefficients K),
    Nonempty (AdicCompletion (maximalIdeal A) A ≃+* Surface K F) ∧ IsDomain (Surface K F) ∧
    IsIntegrallyClosed (Surface K F) ∧ truncTotal 3 F = q.equation ∧ ¬ q.IsDoubleLine

theorem hasResolution_of_normal_nondouble_tangents (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (models : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → HasNormalNondoubleTangent (X.presheaf.stalk x)) :
    Scheme.HasResolution s := by
  apply hasResolution_of_formal_surface_depth k s
  intro x hx
  obtain ⟨K,_,_,F,q,E,_,_,jet,nd⟩ := models x hx
  obtain ⟨n,d⟩ := finite_depth_of_nondouble_tangent F q jet nd
  exact ⟨n,K,inferInstance,F,E,d⟩

end Resolution
