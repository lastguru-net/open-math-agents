import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-! Eliminating a coordinate from an affine polynomial graph. -/

noncomputable section
namespace Resolution.Lipman
open MvPolynomial
variable {k σ : Type*} [Field k] (j : σ)

/-- The ring of the graph of a polynomial in the coordinates other than j
is the polynomial ring in those remaining coordinates. -/
def polynomialGraphQuotient (g : MvPolynomial {i : σ // i ≠ j} k) :
    (MvPolynomial σ k ⧸ Ideal.span {X j - rename Subtype.val g}) ≃+* MvPolynomial {i : σ // i ≠ j} k := by
  classical
  let v (i : σ) : MvPolynomial {i : σ // i ≠ j} k := if h : i = j then g else X ⟨i,h⟩
  let ρ := aeval (R := k) v
  let ι := rename (R := k) (fun i : {i : σ // i ≠ j} => i.val)
  have left : ρ.comp ι = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ρ,ι,v,i.property]
  let q := Ideal.Quotient.mk (Ideal.span {X j - ι g})
  have rel : q (X j) = q (ι g) := sub_eq_zero.mp (by
    rw [← map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _)
  let f := Ideal.Quotient.lift (Ideal.span {X j - ι g}) ρ.toRingHom (by
    change Ideal.span {_} ≤ RingHom.ker ρ.toRingHom
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change ρ (X j - ι g) = 0
    rw [map_sub,show ρ (ι g) = g from DFunLike.congr_fun left g]
    simp [ρ,v])
  let h := q.comp ι.toRingHom
  refine RingEquiv.ofRingHom f h (RingHom.ext fun p => ?_) ?_
  · exact DFunLike.congr_fun left p
  apply RingHom.ext
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  suffices hh : h.comp ρ.toRingHom = q from RingHom.congr_fun hh p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [h,ρ,ι]
  · intro i
    change q (ι (ρ (X i))) = q (X i)
    rw [show ρ (X i) = v i from aeval_X _ _]
    by_cases same : i = j
    · subst i
      simpa [v] using rel.symm
    · simp [v,same,ι]

end Resolution.Lipman
