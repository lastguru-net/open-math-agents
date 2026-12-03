import research.Resolution.ReesBlowupCharts

/-! Transporting an affine blowup chart and its local rings through an
isomorphism of the base that carries the center and exceptional parameter. -/

noncomputable section
namespace AlgebraicGeometry.affineBlowUpAlgebra
variable {A B : Type*} [CommRing A] [CommRing B]
variable {I : Ideal A} {J : Ideal B} {a : A} {b : B}

theorem chart_map_ext {S : Type*} [CommRing S] (ha : a ∈ I) (β : A →+* S)
    (reg : β a ∈ nonZeroDivisors S) {f g : affineBlowUpAlgebra I a →+* S}
    (hf : f.comp (algebraMap A _) = β) (hg : g.comp (algebraMap A _) = β) : f = g := by
  refine RingHom.ext fun z => ?_
  obtain ⟨n,x,_,hx⟩ := (mem_iff ha z).mp z.2
  exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem reg n)).mp
    ((mul_pow_of_comp_eq β f hf z x n hx).trans (mul_pow_of_comp_eq β g hg z x n hx).symm)

private theorem exists_chart_map_over (e : A ≃+* B) (ha : a ∈ I)
    (ideals : I.map e.toRingHom = J) (param : e a = b) :
    ∃ f : affineBlowUpAlgebra I a →+* affineBlowUpAlgebra J b,
      ∀ r : A, f (algebraMap A _ r) = algebraMap B _ (e r) := by
  let β := (algebraMap B (affineBlowUpAlgebra J b)).comp e.toRingHom
  have hb : b ∈ J := by simpa [← ideals,← param] using Ideal.mem_map_of_mem e.toRingHom ha
  have ea : β a = algebraMap B _ b := by simp [β,param]
  have reg : β a ∈ nonZeroDivisors _ := ea ▸ algebraMap_mem_nonZeroDivisors
  have gen : I.map β = Ideal.span {β a} := by
    rw [ea,show β = (algebraMap B _).comp e.toRingHom from rfl,← Ideal.map_map,ideals,
      map_algebraMap_eq_span_singleton hb]
  exact ⟨lift β ha reg gen,RingHom.congr_fun (lift_comp_algebraMap β ha reg gen)⟩

/-- An isomorphism taking (I,a) to (J,b) induces an isomorphism on the first
affine chart, with the original coefficient map on the base rings. -/
theorem exists_equiv_over (e : A ≃+* B) (ha : a ∈ I) (ideals : I.map e.toRingHom = J)
    (param : e a = b) :
    ∃ E : affineBlowUpAlgebra I a ≃+* affineBlowUpAlgebra J b, ∀ r : A,
      E (algebraMap A _ r) = algebraMap B _ (e r) := by
  obtain ⟨f,hf⟩ := exists_chart_map_over e ha ideals param
  have hb : b ∈ J := by simpa [← ideals,← param] using Ideal.mem_map_of_mem e.toRingHom ha
  have inv : J.map e.symm.toRingHom = I := by
    rw [← ideals,Ideal.map_map]
    simp
  obtain ⟨g,hg⟩ := exists_chart_map_over (a := b) (b := a) e.symm hb inv (by simp [← param])
  have left : g.comp f = RingHom.id _ := by
    apply chart_map_ext ha (algebraMap A (affineBlowUpAlgebra I a)) algebraMap_mem_nonZeroDivisors _ (by simp)
    exact RingHom.ext fun x => (congrArg g (hf x)).trans ((hg (e x)).trans
      (congrArg (algebraMap A _) (e.symm_apply_apply x)))
  have right : f.comp g = RingHom.id _ := by
    apply chart_map_ext hb (algebraMap B (affineBlowUpAlgebra J b)) algebraMap_mem_nonZeroDivisors _ (by simp)
    exact RingHom.ext fun x => (congrArg f (hg x)).trans ((hf (e.symm x)).trans
      (congrArg (algebraMap B _) (e.apply_symm_apply x)))
  exact ⟨RingEquiv.ofRingHom f g right left,hf⟩

end AlgebraicGeometry.affineBlowUpAlgebra
