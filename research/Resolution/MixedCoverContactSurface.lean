import research.Resolution.BlowupContactSurface
import research.Resolution.PersistentMixedCoverGraph

/-! A polynomial smooth contact equation extracted from the linear
coefficient of a borderline mixed cover in characteristic p. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform Resolution.ContactSurface MvPowerSeries
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => TernarySeries k

private theorem polynomial_contact_word (w : List (Fin 3)) (g : A) (J : Ideal A) (c : ℕ)
    (hg : g∈Ideal.derivativeIter k c J) :
    ∃ H : A, (H:S)=iteratedPartial w (g:S) ∧ H∈Ideal.derivativeIter k (c+w.length) J := by
  induction w generalizing g c with
  | nil => exact ⟨g,rfl,by simpa using hg⟩
  | cons i w ih =>
    have base := Ideal.derivation_apply_mem_derivative (MvPolynomial.pderiv i) hg
    obtain ⟨H,eq,der⟩ := ih _ (c+1) (by rwa [Ideal.derivativeIter_succ])
    refine ⟨H,?_,?_⟩
    · rw [iteratedPartial,pderiv_coe]; exact eq
    · convert der using 1; congr 1; simp; omega

/-- Contact for the marked linear coefficient gives contact for the
mixed hypersurface, independently of the constant coefficient. -/
theorem mixed_cover_contact_over {R : Type*} [CommRing R] [Algebra k R] (p : ℕ) [CharP R p] (g F : R) (a : ℕ) :
    Ideal.derivativeIter k a (Ideal.span {g}) ≤
      (Ideal.derivativeIter k (a+1) (Ideal.span {coverPolynomial p g F})).comap Polynomial.C := by
  let G := coverPolynomial p g F
  let I := Ideal.span {G}
  induction a with
  | zero =>
    let δ : Derivation k (Polynomial R) (Polynomial R) := Polynomial.derivative'.restrictScalars k
    have act : δ G= -Polynomial.C g := derivative_coverPolynomial p g F
    have diff := Ideal.derivation_apply_mem_derivative δ (Ideal.mem_span_singleton_self G)
    rw [act,Ideal.neg_mem_iff] at diff
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr diff)
  | succ a ih =>
    rw [Ideal.derivativeIter_succ (k := k) a]
    apply Ideal.derivative_le_iff.mpr
    constructor
    · intro f hf
      change Polynomial.C f∈Ideal.derivativeIter k ((a+1)+1) I
      rw [Ideal.derivativeIter_succ]; exact Ideal.le_derivative (k := k) _ (ih hf)
    · intro D f hf
      let δ : Derivation k (Polynomial R) (Polynomial R) :=
        PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs
      have act : δ (Polynomial.C f)=Polynomial.C (D f) := by
        change PolynomialModule.equivPolynomialSelf (D.mapCoeffs (Polynomial.C f))=_
        rw [Derivation.mapCoeffs_C,PolynomialModule.equivPolynomialSelf_apply_eq,PolynomialModule.equivPolynomial_single,
          Polynomial.monomial_zero_left]
      change Polynomial.C (D f)∈Ideal.derivativeIter k ((a+1)+1) I
      rw [Ideal.derivativeIter_succ,← act]; exact Ideal.derivation_apply_mem_derivative δ (ih hf)

theorem mixed_cover_contact_from_linear (p : ℕ) [CharP k p] (g F : A) (a : ℕ) :
    Ideal.derivativeIter k a (Ideal.span {g}) ≤
      (Ideal.derivativeIter k (a+1) (Ideal.span {coverPolynomial p g F})).comap Polynomial.C :=
  mixed_cover_contact_over (k := k) p g F a

/-- At the given origin the contact polynomial has zero constant term
and a nonzero transverse derivative. Its pullback to the ambient
cover ring lies in the derivative ideal of the single cover equation. -/
theorem borderline_polynomial_contact (p : ℕ) [Fact p.Prime] [CharP k p] (i : Fin 3)
    (g F : A) (ord : (g:S).order=(p-1:ℕ)) (pure : coeff (Finsupp.single i (p-1)) (g:S)≠0) :
    ∃ H : A, MvPolynomial.constantCoeff H=0 ∧ MvPolynomial.constantCoeff (MvPolynomial.pderiv i H)≠0 ∧
      H∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g}) ∧
      Polynomial.C H∈Ideal.derivativeIter k (p-1) (Ideal.span {coverPolynomial p g F}) := by
  let w := List.replicate ((p-1)-1) i
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨H,eq,base⟩ := polynomial_contact_word w g (Ideal.span {g}) 0 (Ideal.mem_span_singleton_self g)
  have jet : H∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g}) := by simpa [w] using base
  obtain ⟨zero,non⟩ := transverse_partial_smooth p i (p-1) (by omega) (by omega) (g:S) ord pure
  change constantCoeff (iteratedPartial w (g:S))=0 at zero
  change coeff (Finsupp.single i 1) (iteratedPartial w (g:S))≠0 at non
  rw [← eq,← coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe] at zero
  rw [← eq] at non
  refine ⟨H,zero,?_,jet,?_⟩
  · have ident : constantCoeff (pderiv k i (H:S))=coeff (Finsupp.single i 1) (H:S) := by
      rw [← coeff_zero_eq_constantCoeff_apply,coeff_pderiv]
      simp
    rw [← ident,pderiv_coe,← coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe] at non
    exact non
  · have mem := mixed_cover_contact_from_linear p g F _ jet
    change Polynomial.C H∈Ideal.derivativeIter k (((p-1)-1)+1) _ at mem
    rwa [show ((p-1)-1)+1=p-1 by omega] at mem

end Resolution.ArtinSchreier
