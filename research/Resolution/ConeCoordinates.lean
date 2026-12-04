import research.Resolution.CoordinateHypersurfaceChart
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Quotient

/-! Coordinates on the point blowup of a homogeneous hypersurface. Its
jth chart is a polynomial ring in one variable over the jth affine
chart of the projective hypersurface. -/

noncomputable section
namespace Resolution.Cone
open AlgebraicGeometry MvPolynomial affineBlowUpAlgebra
variable {k σ : Type*} [Field k] [DecidableEq σ]
abbrev Ratios (j : σ) := {i : σ // i ≠ j}

def sectionAt (j : σ) (c : k) : MvPolynomial σ k →ₐ[k] MvPolynomial (Ratios j) k :=
  aeval fun i => if h : i = j then C c else X ⟨i,h⟩

@[simp] theorem sectionAt_rename (j : σ) (c : k) (h : MvPolynomial (Ratios j) k) :
    sectionAt j c (rename Subtype.val h) = h := by
  suffices eq : (sectionAt j c).comp (rename Subtype.val) = AlgHom.id k _ from AlgHom.congr_fun eq h
  apply MvPolynomial.algHom_ext
  intro i
  simp [sectionAt,i.2]

omit [DecidableEq σ] in
/-- Evaluation of a homogeneous polynomial on a scalar multiple of a vector. -/
theorem aeval_scaled {A : Type*} [CommRing A] [Algebra k A] (P : MvPolynomial σ k) {m : ℕ}
    (hom : P.IsHomogeneous m) (v : σ → A) (t : A) :
    aeval (fun i => t*v i) P = t^m * aeval v P := by
  classical
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  rw [map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have deg : d.degree = m := (hom.degree_eq_sum_deg_support hd).symm
  simp only [aeval_monomial,mul_pow,Finsupp.prod_mul]
  have prod : d.prod (fun _ n => t^n) = t^m := by
    rw [Finsupp.prod,Finset.prod_pow_eq_pow_sum,← Finsupp.degree_apply,deg]
  rw [prod]
  ring

theorem homogeneous_pullback (j : σ) (P : MvPolynomial σ k) {m : ℕ} (hom : P.IsHomogeneous m) :
    chartSubst k Set.univ j P = (X j)^m * rename Subtype.val (sectionAt j 1 P) := by
  let v (i : σ) : MvPolynomial σ k := if i = j then 1 else X i
  have first : chartSubst k Set.univ j = aeval (fun i => X j * v i) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = j
    · subst i
      simp [v,chartSubst_X_self]
    · rw [chartSubst_X_of_mem _ _ _ (Set.mem_univ _) hi,aeval_X]
      simp [v,hi,mul_comm]
  have second : (rename (R := k) Subtype.val).comp (sectionAt j 1) = aeval v := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = j
    · simp [sectionAt,v,hi]
    · simp [sectionAt,v,hi]
  rw [first,aeval_scaled P hom]
  exact congrArg _ (AlgHom.congr_fun second P).symm

theorem sectionAt_one_ne_zero (j : σ) (P : MvPolynomial σ k) {m : ℕ} (hom : P.IsHomogeneous m)
    (nz : P ≠ 0) : sectionAt j 1 P ≠ 0 := by
  intro h
  have eq := homogeneous_pullback j P hom
  rw [h,map_zero,mul_zero] at eq
  have loc := modelAux_chartSubst k Set.univ j P
  rw [eq,map_zero] at loc
  have inj := IsLocalization.injective (Localization.Away (X j : MvPolynomial σ k))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (X_ne_zero (R := k) j)))
  exact nz (inj (loc.symm.trans (map_zero _).symm))

/-- The affine coordinates of the ambient space, with x_j separated out. -/
def splitAxis (j : σ) : MvPolynomial σ k ≃ₐ[k] Polynomial (MvPolynomial (Ratios j) k) :=
  (renameEquiv k (Equiv.optionSubtypeNe j).symm).trans (optionEquivLeft k _)

@[simp] theorem splitAxis_self (j : σ) : splitAxis (k := k) j (X j) = Polynomial.X := by
  simp [splitAxis,Equiv.optionSubtypeNe_symm_apply]

@[simp] theorem splitAxis_other (j : σ) (i : Ratios j) :
    splitAxis (k := k) j (X i.1) = Polynomial.C (X i) := by
  simp [splitAxis,Equiv.optionSubtypeNe_symm_apply,i.2]

theorem splitAxis_rename (j : σ) (g : MvPolynomial (Ratios j) k) :
    splitAxis j (rename Subtype.val g) = Polynomial.C g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [splitAxis]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X g i ih => rw [map_mul,map_mul,rename_X,splitAxis_other,ih,map_mul]

/-- The dehomogenized equation is independent of the exceptional
parameter, which supplies the affine-line coordinate of the blowup. -/
theorem chart_equiv (j : σ) (P : MvPolynomial σ k) {m : ℕ} (hom : P.IsHomogeneous m) (nz : P ≠ 0) :
    let q := Ideal.Quotient.mk (Ideal.span {P})
    let I := (coordinateIdeal k Set.univ).map q
    Nonempty (affineBlowUpAlgebra I (q (X j)) ≃+*
      Polynomial (MvPolynomial (Ratios j) k ⧸ Ideal.span {sectionAt j 1 P})) := by
  let H := sectionAt j 1 P
  let G := rename Subtype.val H
  have primitive : ¬ (X j : MvPolynomial σ k) ∣ G := by
    rintro ⟨w,hw⟩
    have e := congrArg (sectionAt j 0) hw
    change sectionAt j 0 (rename Subtype.val H) = sectionAt j 0 (X j*w) at e
    rw [sectionAt_rename,map_mul] at e
    apply sectionAt_one_ne_zero j P hom nz
    change H = 0
    simpa [sectionAt] using e
  obtain ⟨e,_⟩ := Lipman.coordinate_hypersurface_chart Set.univ j (Set.mem_univ _) P G m
    (homogeneous_pullback j P hom) primitive
  let I := Ideal.span {H}
  have eq : I.map Polynomial.C = (Ideal.span {G}).map (splitAxis (k := k) j).toRingEquiv.toRingHom := by
    simp only [I,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun q => Ideal.span {q}) (splitAxis_rename j H).symm
  exact ⟨e.trans ((Ideal.quotientEquiv _ _ (splitAxis j).toRingEquiv eq).trans
    (I.polynomialQuotientEquivQuotientPolynomial).symm)⟩

end Resolution.Cone
