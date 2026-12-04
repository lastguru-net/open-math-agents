import research.Resolution.AlgebraicCurveBlowup
import Mathlib.RingTheory.Flat.TorsionFree

/-! Removing a full power of an exceptional parameter from a pure
cover is an actual blowup. For F = aⁿG, blow up (a,Z) on Zⁿ+F=0.
The a-chart covers the blowup and is the monic cover Wⁿ+G=0. -/

noncomputable section
namespace Resolution.Inseparable
open AlgebraicGeometry CategoryTheory
universe u

namespace PureCover

abbrev pureForm {R : Type*} [CommRing R] (n : ℕ) (g : R) := ArtinSchreier.coverPolynomial n 0 g

private theorem eval_pureForm {R T : Type*} [CommRing R] [CommRing T] (n : ℕ) (g : R)
    (i : R →+* T) (w : T) : (pureForm n g).eval₂ i w = w^n+i g := by
  simp [pureForm, ArtinSchreier.coverPolynomial]

theorem root_relation {R : Type*} [CommRing R] (n : ℕ) (g : R) :
    (AdjoinRoot.root (pureForm n g))^n + AdjoinRoot.of (pureForm n g) g = 0 := by
  let i := AdjoinRoot.of (pureForm n g)
  let w := AdjoinRoot.root (pureForm n g)
  have eval := eval_pureForm n g i w
  exact eval.symm.trans (AdjoinRoot.eval₂_root _)

theorem pure_lift {R T : Type*} [CommRing R] [CommRing T] (n : ℕ) (g : R)
    (i : R →+* T) (z : T) (eq : z^n + i g = 0) :
    ∃ f : AdjoinRoot (pureForm n g) →+* T, f.comp (AdjoinRoot.of _) = i ∧ f (AdjoinRoot.root _) = z := by
  have ev : (pureForm n g).eval₂ i z = 0 := (eval_pureForm n g i z).trans eq
  exact ⟨AdjoinRoot.lift i z ev,RingHom.ext (fun _ => AdjoinRoot.lift_of ev),AdjoinRoot.lift_root ev⟩

theorem pure_ext {R T : Type*} [CommRing R] [CommRing T] {g : Polynomial R}
    {f h : AdjoinRoot g →+* T} (coeff : f.comp (AdjoinRoot.of g) = h.comp (AdjoinRoot.of g))
    (root : f (AdjoinRoot.root g) = h (AdjoinRoot.root g)) : f = h := by
  apply RingHom.ext
  intro x
  obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective x
  have eq : f.comp (AdjoinRoot.mk g) = h.comp (AdjoinRoot.mk g) :=
    Polynomial.ringHom_ext (fun c => RingHom.congr_fun coeff c) root
  exact RingHom.congr_fun eq b

theorem pure_regular {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (hn : 1 < n)
    (a g : R) (reg : a ∈ nonZeroDivisors R) : AdjoinRoot.of (pureForm n g) a ∈ nonZeroDivisors _ := by
  let C := AdjoinRoot (pureForm n g)
  have mon := (ArtinSchreier.monic_coverPolynomial n hn 0 g).1
  have : Module.Free R C := mon.free_adjoinRoot
  have sm := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := C) reg
  apply mem_nonZeroDivisors_iff_right.mpr
  intro y zero
  apply sm
  change a • y = a • (0 : C)
  rw [smul_zero,Algebra.smul_def]
  change algebraMap R (AdjoinRoot (pureForm n g)) a * y = 0
  rwa [AdjoinRoot.algebraMap_eq,mul_comm]

end PureCover
open PureCover

/-- Dividing the ordinate by a regular factor gives a finite modification.
The isomorphism with the indicated blowup chart specifies both its map
on base functions and its action on the original ordinate. -/
theorem exceptional_root_division {R : Type u} [CommRing R] [Nontrivial R] (n : ℕ) (hn : 1 < n)
    (a g : R) (reg : a ∈ nonZeroDivisors R) :
    let F := ArtinSchreier.coverPolynomial n 0 (a^n*g)
    let G := ArtinSchreier.coverPolynomial n 0 g
    let x := AdjoinRoot.of F a
    let z := AdjoinRoot.root F
    let I := Ideal.span {z,x}
    ∃ (ι : AdjoinRoot F →+* AdjoinRoot G) (E : affineBlowUpAlgebra I x ≃+* AdjoinRoot G),
      ι.comp (AdjoinRoot.of F) = AdjoinRoot.of G ∧ ι z = AdjoinRoot.of G a*AdjoinRoot.root G ∧
      ι.Finite ∧ Function.Injective ι ∧ E.toRingHom.comp (algebraMap (AdjoinRoot F) _) = ι ∧
      ∀ y : affineBlowUp I, y ∈ (affineBlowUp.chart I ⟨x,Ideal.subset_span (by simp)⟩).opensRange := by
  let F := pureForm n (a^n*g)
  let G := pureForm n g
  let A := AdjoinRoot F
  let B := AdjoinRoot G
  let i := AdjoinRoot.of F
  let j := AdjoinRoot.of G
  let z := AdjoinRoot.root F
  let w := AdjoinRoot.root G
  let x := i a
  let I := Ideal.span {z,x}
  let D := affineBlowUpAlgebra I x
  let h := algebraMap A D
  have zx : z ∈ I := Ideal.subset_span (by simp)
  have ax : x ∈ I := Ideal.subset_span (by simp)
  have law : (j a*w)^n + j (a^n*g) = 0 := by
    have eq : w^n+j g = 0 := root_relation n g
    rw [mul_pow,map_mul,map_pow,← mul_add,eq,mul_zero]
  obtain ⟨ι,base,ord⟩ := pure_lift n (a^n*g) j (j a*w) law
  have ix : ι x = j a := RingHom.congr_fun base a
  have image : I.map ι = Ideal.span {ι x} := by
    rw [show I = _ from rfl,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    change Ideal.span {ι z,ι x} = Ideal.span {ι x}
    rw [ord,ix,Ideal.span_insert,sup_eq_right,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have regular : ι x ∈ nonZeroDivisors B := ix ▸ pure_regular n hn a g reg
  let δ := affineBlowUpAlgebra.lift ι ax regular image
  have dh : δ.comp h = ι := affineBlowUpAlgebra.lift_comp_algebraMap ι ax regular image
  have zmem := Ideal.mem_map_of_mem h zx
  rw [affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ax,Ideal.mem_span_singleton] at zmem
  obtain ⟨v,hv⟩ := zmem
  have regx : h x ∈ nonZeroDivisors D := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  have eqv : v^n+(h.comp i) g = 0 := by
    apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem regx n)).mp
    have law' := congrArg h (root_relation n (a^n*g))
    change h (z^n+i (a^n*g)) = h 0 at law'
    rw [map_add,map_zero,map_pow,hv,mul_pow,map_mul,map_pow,map_mul,map_pow] at law'
    rw [mul_add,mul_zero]
    exact law'
  obtain ⟨ψ,pc,pr⟩ := pure_lift n g (h.comp i) v eqv
  have back : ψ.comp ι = h := by
    apply pure_ext
    · rw [RingHom.comp_assoc,base,pc]
    · change ψ (ι z) = h z
      rw [ord,map_mul,pr,hv]
      exact congrArg (·*v) (RingHom.congr_fun pc a)
  have left : ψ.comp δ = RingHom.id D := by
    let inj := affineBlowUpAlgebra.lift_unique h ax regx (affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ax)
    apply (inj _ _).trans (inj _ rfl).symm
    rw [RingHom.comp_assoc,dh,back]
  have right : δ.comp ψ = RingHom.id B := by
    apply pure_ext
    · rw [RingHom.comp_assoc,pc,← RingHom.comp_assoc,dh,base]
      rfl
    · change δ (ψ w) = w
      rw [pr]
      apply (mul_cancel_left_mem_nonZeroDivisors regular).mp
      have eq := congrArg δ hv
      rw [map_mul] at eq
      change (δ.comp h) z = (δ.comp h) x * δ v at eq
      rw [dh,ord,← ix] at eq
      exact eq.symm
  let E : D ≃+* B := RingEquiv.ofRingHom δ ψ right left
  have fin : j.Finite := RingHom.finite_algebraMap.mpr ((ArtinSchreier.monic_coverPolynomial n hn 0 g).1.finite_adjoinRoot)
  have injh : Function.Injective h := fun a₁ a₂ eq =>
    IsLocalization.injective (Localization.Away x) (Submonoid.powers_le.mpr (pure_regular n hn a _ reg)) (congrArg Subtype.val eq)
  have power : z^n ∈ Ideal.span {x}^n := by
    have lawF : z^n + i (a^n*g) = 0 := root_relation n _
    rw [eq_neg_of_add_eq_zero_left lawF,Ideal.span_singleton_pow,Ideal.neg_mem_iff,Ideal.mem_span_singleton,map_mul,map_pow]
    exact dvd_mul_right _ _
  refine ⟨ι,E,base,ord,RingHom.Finite.of_comp_finite (base ▸ fin),?_,dh,fun y => ?_⟩
  · exact dh ▸ E.injective.comp injh
  obtain ⟨⟨r,hr⟩,point⟩ := power_chart_cover ({x} : Set A) z n (by omega) power y
  obtain rfl := Set.mem_singleton_iff.mp hr
  exact point

/-- Scheme form of exceptional division, with the structure map to the
undivided cover. -/
theorem exceptional_root_division_blowup {R : Type u} [CommRing R] [Nontrivial R]
    (n : ℕ) (hn : 1 < n) (a g : R) (reg : a ∈ nonZeroDivisors R) :
    let F := ArtinSchreier.coverPolynomial n 0 (a^n*g)
    let G := ArtinSchreier.coverPolynomial n 0 g
    let z := AdjoinRoot.root F
    let I := Ideal.span {z,AdjoinRoot.of F a}
    ∃ (ι : AdjoinRoot F →+* AdjoinRoot G) (E : Spec (.of (AdjoinRoot G)) ≅ affineBlowUp I),
      ι.comp (AdjoinRoot.of F) = AdjoinRoot.of G ∧ ι z = AdjoinRoot.of G a*AdjoinRoot.root G ∧
      ι.Finite ∧ Function.Injective ι ∧ (CategoryStruct.comp E.hom (affineBlowUp.π I) = Spec.map (CommRingCat.ofHom ι)) := by
  intro F G z I
  obtain ⟨ι,e,base,ord,fin,inj,eq,cover⟩ := exceptional_root_division n hn a g reg
  let c : I := ⟨AdjoinRoot.of F a,Ideal.subset_span (by simp)⟩
  have : IsIso (affineBlowUp.chart I c) := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (eq_top_iff.mpr (fun y _ => cover y))
  refine ⟨ι,(Scheme.Spec.mapIso e.toCommRingCatIso.op) ≪≫ asIso (affineBlowUp.chart I c),
    base,ord,fin,inj,?_⟩
  change CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom)) (affineBlowUp.chart I c)) _ = _
  rw [Category.assoc,affineBlowUp.chart_π,← Spec.map_comp,← CommRingCat.ofHom_comp,eq]

end Resolution.Inseparable
