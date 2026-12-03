import research.Resolution.CoordinateHypersurfaceChart
import research.Resolution.PolynomialGraphQuotient
import research.Resolution.RegularAffineBlowupCharts

/-! A resolution of the threefold xy = z(z - h(w)), including
arbitrarily high tangency between the two factors, in every characteristic. -/

noncomputable section
namespace Resolution.Lipman.SplitThreefold
open AlgebraicGeometry MvPolynomial affineBlowUpAlgebra
open scoped Polynomial
universe u
variable (k : Type u) [Field k]
private abbrev P := MvPolynomial (Fin 4) k
private abbrev indices : Set (Fin 4) := {0,2}

variable {k}
/-- The hypersurface xy = z(z - h(w)), with x,y,z,w indexed from zero. -/
def equation (h : k[X]) : P k := X 0 * X 1 - X 2 * (X 2 - Polynomial.aeval (X (R := k) (3 : Fin 4)) h)

/-- The coordinate ring of xy = z(z - h(w)). -/
abbrev Ring (h : k[X]) := P k ⧸ Ideal.span {equation h}

private abbrev coeff (h : k[X]) := Ideal.Quotient.mk (Ideal.span {equation h})
private abbrev center (h : k[X]) := (coordinateIdeal k indices).map (coeff h)

private theorem subst_X (j i : Fin 4) :
    chartSubst k indices j (X i) = if i ∈ indices ∧ i ≠ j then X i * X j else X i := by
  classical
  by_cases hi : i ∈ indices ∧ i ≠ j
  · rw [if_pos hi,chartSubst_X_of_mem _ _ _ hi.1 hi.2]
  · rw [if_neg hi,chartSubst_X_of_not _ _ _ hi]

private theorem chart_zero (h : k[X]) :
    Nonempty (affineBlowUpAlgebra (center h) (coeff h (X 0)) ≃+* MvPolynomial {i : Fin 4 // i ≠ 1} k) := by
  let G : P k := X 1 - X 2 * (X 2 * X 0 - Polynomial.aeval (X 3) h)
  have transform : chartSubst k indices 0 (equation h) = (X 0)^1 * G := by
    simp [equation,G,← Polynomial.aeval_algHom_apply,subst_X,indices]
    ring
  have prim : ¬ (X 0 : P k) ∣ G := by
    rintro ⟨v,hv⟩
    let pt : Fin 4 → k := ![0,1,0,0]
    have eq := congrArg (MvPolynomial.eval pt) hv
    simp [G,pt] at eq
  obtain ⟨e,-⟩ := coordinate_hypersurface_chart indices 0 (by decide) _ G 1 transform prim
  let i (t : Fin 4) (ht : t ≠ 1) : {j : Fin 4 // j ≠ 1} := ⟨t,ht⟩
  let g : MvPolynomial {j : Fin 4 // j ≠ 1} k :=
    X (i 2 (by decide)) * (X (i 2 (by decide))*X (i 0 (by decide)) - Polynomial.aeval (X (i 3 (by decide))) h)
  have eq : G = X 1 - rename Subtype.val g := by simp [G,g,i,← Polynomial.aeval_algHom_apply]
  exact ⟨e.trans ((Ideal.quotEquivOfEq (congrArg (fun z => Ideal.span {z}) eq)).trans (polynomialGraphQuotient 1 g))⟩

private theorem chart_two (h : k[X]) :
    Nonempty (affineBlowUpAlgebra (center h) (coeff h (X 2)) ≃+* MvPolynomial {i : Fin 4 // i ≠ 2} k) := by
  let G : P k := X 0 * X 1 - X 2 + Polynomial.aeval (X 3) h
  have transform : chartSubst k indices 2 (equation h) = (X 2)^1 * G := by
    simp [equation,G,← Polynomial.aeval_algHom_apply,subst_X,indices]
    ring
  have prim : ¬ (X 2 : P k) ∣ G := by
    rintro ⟨v,hv⟩
    let pt : Fin 4 → k := ![1,1-Polynomial.aeval (0 : k) h,0,0]
    have eq := congrArg (aeval (R := k) pt) hv
    change (aeval (R := k) pt) (X 0 * X 1 - X 2 + Polynomial.aeval (X 3) h) = _ at eq
    rw [map_add,← Polynomial.aeval_algHom_apply] at eq
    simp [pt] at eq
  obtain ⟨e,-⟩ := coordinate_hypersurface_chart indices 2 (by decide) _ G 1 transform prim
  let i (t : Fin 4) (ht : t ≠ 2) : {j : Fin 4 // j ≠ 2} := ⟨t,ht⟩
  let g : MvPolynomial {j : Fin 4 // j ≠ 2} k :=
    X (i 0 (by decide)) * X (i 1 (by decide)) + Polynomial.aeval (X (i 3 (by decide))) h
  have eq : -G = X 2 - rename Subtype.val g := by
    simp [G,g,i,← Polynomial.aeval_algHom_apply]
    ring
  have eqI : Ideal.span {G} = Ideal.span {X 2 - rename Subtype.val g} := by rw [← eq,Ideal.span_singleton_neg]
  exact ⟨e.trans ((Ideal.quotEquivOfEq eqI).trans (polynomialGraphQuotient 2 g))⟩

private theorem x_regular (h : k[X]) : coeff h (X 0) ∈ nonZeroDivisors (Ring h) := by
  let x : P k := X 0
  have px : Prime x := MvPolynomial.X_prime
  have : (Ideal.span {x}).IsPrime := (Ideal.span_singleton_prime px.ne_zero).mpr px
  apply parameter_regular_mod_strict_transform x (equation h) (mem_nonZeroDivisors_iff_ne_zero.mpr px.ne_zero)
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro zero
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  let pt : Fin 4 → k[X] := ![0,0,Polynomial.X,0]
  have eq := congrArg (aeval (R := k) pt) hv
  change (aeval (R := k) pt) (X 0 * X 1 - X 2 * (X 2 - Polynomial.aeval (X 3) h)) = _ at eq
  rw [map_sub,map_mul,map_mul,map_sub,← Polynomial.aeval_algHom_apply] at eq
  have hc : Polynomial.aeval (0 : k[X]) h = Polynomial.C (h.eval 0) := by
    simpa using Polynomial.aeval_algHom_apply (Algebra.ofId k k[X]) (0 : k) h
  simp [pt,x,hc,Polynomial.X_ne_zero,Polynomial.X_sub_C_ne_zero] at eq

/-- Blowing up the ideal (x,z) resolves xy = z(z - h(w)) over every perfect
field. Each of the two affine charts is an affine three-space. -/
theorem hasResolution [PerfectField k] (h : k[X]) :
    Scheme.HasResolution (Spec.map (CommRingCat.ofHom (algebraMap k (Ring h)))) := by
  let A := Ring h
  let I := center h
  let x : A := coeff h (X 0)
  let z : A := coeff h (X 2)
  obtain ⟨ex⟩ := chart_zero h
  obtain ⟨ez⟩ := chart_two h
  let D := affineBlowUpAlgebra I x
  have : IsDomain D := ex.injective.isDomain ex.toRingHom
  have regular := x_regular h
  have inj : Function.Injective (algebraMap A D) := by
    intro b c eq
    exact IsLocalization.injective (Localization.Away x) (Submonoid.powers_le.mpr regular) (congrArg Subtype.val eq)
  have : IsDomain A := inj.isDomain (algebraMap A D)
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have gen : Ideal.span {x,z} = I := by
    change Ideal.span {_,_} = (Ideal.span (MvPolynomial.X '' indices)).map _
    rw [Ideal.map_span]
    simp [indices,x,z,Set.image_insert_eq,Set.image_singleton]
  have xm : x ∈ I := gen ▸ Ideal.subset_span (by simp)
  have ne : I ≠ ⊥ := fun bot => nonZeroDivisors.ne_zero regular (show x = 0 by simpa [bot] using xm)
  apply Resolution.hasResolution_of_regular_affine_blowup_charts k _ I ne _ gen
  rintro t (rfl | ht)
  · exact IsRegularRing.of_ringEquiv ex.symm
  · obtain rfl := Set.mem_singleton_iff.mp ht
    exact IsRegularRing.of_ringEquiv ez.symm

end Resolution.Lipman.SplitThreefold
