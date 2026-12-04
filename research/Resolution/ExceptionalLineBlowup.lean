import research.Resolution.GenericLineCenter
import research.Resolution.AlgebraicWeightedBlowup

/-! Blow up an algebraic center on a persistent affine line of a pure
threefold cover, with its two charts written as divided pure equations. -/

noncomputable section
namespace Resolution.Inseparable
open MvPolynomial AlgebraicGeometry PureCover
universe u v
variable {k : Type u} [Field k]
private abbrev R (k : Type*) [Field k] := MvPolynomial (Fin 2) (Polynomial k)

set_option maxHeartbeats 800000 in
/-- In a polynomial pure cover, for a threshold b>qp, the remaining
geometric points of a coordinate line are cut out by one nonzero
univariate polynomial, or one blowup of the cover admits the two
q-weighted pure charts along the entire line. -/
theorem exceptional_line_blowup_or_finite (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (F : R k) (q b : ℕ) (hq : 0 < q) (gap : q*p < b) :
    (∃ B : R k,
      let J := MvPolynomial.idealOfVars (Fin 2) (Polynomial k)
      let i := AdjoinRoot.of (pureForm p F)
      let z := AdjoinRoot.root (pureForm p F)+i B
      let I := (J^q).map i ⊔ Ideal.span {z}
      let member (l : Fin 2) : (i (X l))^q ∈ I := le_sup_left (b := Ideal.span {z}) (by
        rw [← map_pow]
        exact Ideal.mem_map_of_mem i (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self l)) _))
      F-B^p ∈ J^(q*p) ∧
      (∀ x : affineBlowUp I, ∃ l : Fin 2,
        x ∈ (affineBlowUp.chart I ⟨(i (X l))^q,member l⟩).opensRange) ∧
      ∀ l : Fin 2,
        let D := affineBlowUpAlgebra J (X l)
        let h := algebraMap (R k) D
        ∃ g : D, h (F-B^p) = (h (X l))^(q*p)*g ∧
          ∃ E : affineBlowUpAlgebra I ((i (X l))^q) ≃+* AdjoinRoot (pureForm p g),
            let γ := E.toRingHom.comp (algebraMap (AdjoinRoot (pureForm p F)) _)
            γ.comp i = (AdjoinRoot.of (pureForm p g)).comp h ∧
            γ z = AdjoinRoot.of (pureForm p g) ((h (X l))^q)*AdjoinRoot.root (pureForm p g)) ∨
      ∃ D : Polynomial k, D ≠ 0 ∧ ∀ (L : Type v) [Field L] [CharP L p] [PerfectField L] (φ : k →+* L) (s : L),
        (b : ℕ∞) ≤ (prepared p (lineGerm φ s F)).order ↔ D.eval₂ φ s = 0 := by
  obtain center | finite := algebraic_line_center_or_finite.{u,v} p F b (q*p) gap.le (Or.inl gap)
  · left
    obtain ⟨T,mem⟩ := center
    let B := -T
    let S := Set.range (X : Fin 2 → R k)
    have neg : B^p = -T^p := (frobenius (R k) p).map_neg T
    have high : (1 : (R k)ˣ).val^p*F-B^p ∈ (Ideal.span S)^(q*p) := by
      simpa only [Units.val_one,one_pow,one_mul,neg,sub_neg_eq_add] using mem
    obtain ⟨cover,charts⟩ := translated_weighted_pure_blowup p S q hq 1 B F high
    refine ⟨B,by simpa only [neg,sub_neg_eq_add] using mem,?_⟩
    let i := AdjoinRoot.of (pureForm p F)
    let w := AdjoinRoot.root (pureForm p F)
    have e : w+i B = i (1 : R k)*w+i B := by rw [i.map_one,one_mul]
    rw [e]
    constructor
    · intro x
      obtain ⟨⟨_,l,rfl⟩,ha⟩ := cover x
      exact ⟨l,ha⟩
    · intro l
      let a : S := ⟨X l,⟨l,rfl⟩⟩
      have reg : (a : R k) ∈ nonZeroDivisors (R k) := mem_nonZeroDivisors_iff_ne_zero.mpr (X_ne_zero l)
      obtain ⟨g,div,E,base,ord⟩ := charts a reg
      exact ⟨g,by simpa only [Units.val_one,one_pow,one_mul] using div,E,base,ord⟩
  · exact Or.inr finite

end Resolution.Inseparable
