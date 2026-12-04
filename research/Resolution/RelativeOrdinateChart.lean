import research.Resolution.AlgebraicCoverCenter
import research.Resolution.HypersurfaceBlowupChart

/-! A chart of a curve blowup in polynomial ambient space is a polynomial
ring over the corresponding blowup chart of the base.  On the open
where d is invertible the polynomial coordinate is (dZ+z)/a. -/
noncomputable section
namespace Resolution
open AlgebraicGeometry Resolution.Inseparable Polynomial
variable {R : Type*} [CommRing R]

set_option maxHeartbeats 400000 in
/-- On a base-direction chart, adjoining the divided ordinate gives a
polynomial ring over the base chart, for an arbitrary base ideal. -/
theorem relative_ordinate_chart (I : Ideal R) (a : R) (ha : a ∈ I) (d : Rˣ) (z : R) :
    let D : Type _ := affineBlowUpAlgebra I a
    letI : Semiring D := (inferInstance : CommRing D).toSemiring
    let j := algebraMap R D
    let H := ordinateCurveIdeal I (d:R) z
    let T : Type _ := affineBlowUpAlgebra H (C a)
    let g := algebraMap (Polynomial R) T
    ∃ e : T ≃+* Polynomial D, (∀ x, e (g (C x))=C (j x)) ∧
      e (g (C (d:R)*X+C z))=C (j a)*X := by
  intro D j H T g
  let : Semiring D := (inferInstance : CommRing D).toSemiring
  let k := (C : D →+* Polynomial D).comp j
  let s : Polynomial R := C (d:R)*X+C z
  let v : Polynomial D := k (↑d⁻¹:R)*(k a*X-k z)
  let α := eval₂RingHom k v
  have coeff (r : R) : α (C r)=k r := eval₂_C _ _
  have ing : C a∈H := (le_sup_left : I.map C ≤ H) (Ideal.mem_map_of_mem C ha)
  have inz : s∈H := (le_sup_right : Ideal.span {s} ≤ H) (Ideal.mem_span_singleton_self _)
  have αs : α s=k a*X := by
    change α (C (d:R)*X+C z)=_
    rw [map_add,map_mul,coeff,coeff,show α X=v from eval₂_X _ _]
    change k (d:R)*(k (↑d⁻¹:R)*(k a*X-k z))+k z=_
    rw [← mul_assoc,← map_mul,d.mul_inv,map_one,one_mul]
    ring
  have rega : j a∈nonZeroDivisors D := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  have reg : k a∈nonZeroDivisors (Polynomial D) := Polynomial.mem_nonZeroDivisors_of_leadingCoeff
    (by simpa [k] using rega)
  have im : H.map α=Ideal.span {α (C a)} := by
    change (I.map C ⊔ Ideal.span {s}).map α=_
    rw [Ideal.map_sup,Ideal.map_map,show α.comp C=k from RingHom.ext coeff,
      show k=C.comp j from rfl,← Ideal.map_map,affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha,
      Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton,coeff,αs]
    apply sup_eq_left.mpr
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨X,rfl⟩)
  have regα : α (C a)∈nonZeroDivisors (Polynomial D) := by rw [coeff]; exact reg
  obtain ⟨f,compf⟩ := Lipman.exists_chart_map H (C a) α ing regα im
  have extend (x : Polynomial R) : f (g x)=α x := RingHom.congr_fun compf x
  let β := g.comp C
  have regb : β a∈nonZeroDivisors T := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  have imH : H.map g=Ideal.span {β a} := affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ing
  have imI : I.map β=Ideal.span {β a} := by
    apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ ha))
    rw [← imH,← Ideal.map_map]
    exact Ideal.map_mono le_sup_left
  obtain ⟨b,compb⟩ := Lipman.exists_chart_map I a β ha regb imI
  have base (x : R) : b (j x)=β x := RingHom.congr_fun compb x
  have ms := Ideal.mem_map_of_mem g inz
  rw [imH,Ideal.mem_span_singleton] at ms
  obtain ⟨y,hy⟩ := ms
  let h := eval₂RingHom b y
  have hc (x : D) : h (C x)=b x := eval₂_C _ _
  have hbase (x : R) : h (k x)=β x := (hc (j x)).trans (base x)
  have fy : f y=X := by
    have eq := congrArg f hy
    have exc : f (β a)=k a := (extend (C a)).trans (coeff a)
    rw [extend s,αs,map_mul,exc] at eq
    exact (mul_cancel_left_mem_nonZeroDivisors (R := Polynomial D) (r := k a) (x := f y) (y := X) reg).mp eq.symm
  have leftBase : f.comp b=(C : D →+* Polynomial D) := by
    refine Lipman.eq_of_chart_comp (I := I) (a := a) ha (f.comp b) C k reg ?_ rfl
    exact RingHom.ext fun r => (congrArg f (base r)).trans ((extend (C r)).trans (coeff r))
  have left : f.comp h=RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro x
      exact (congrArg f (hc x)).trans (RingHom.congr_fun leftBase x)
    · exact (congrArg f (show h X=y from eval₂_X _ _)).trans fy
  have right : h.comp f=RingHom.id _ := by
    refine Lipman.eq_of_chart_comp (I := H) (a := C a) ing (h.comp f) (RingHom.id T) g regb ?_ rfl
    rw [RingHom.comp_assoc]
    have extf : f.comp g=α := RingHom.ext extend
    rw [extf]
    apply Polynomial.ringHom_ext
    · intro x
      exact (congrArg h (coeff x)).trans (hbase x)
    · change h (α X)=g X
      rw [show α X=v from eval₂_X _ _]
      change h (k (↑d⁻¹:R)*(k a*X-k z))=g X
      rw [map_mul,map_sub,map_mul,hbase,hbase,hbase,show h X=y from eval₂_X _ _,← hy]
      change β (↑d⁻¹:R)*(g (C (d:R)*X+C z)-g (C z))=g X
      rw [map_add,add_sub_cancel_right,map_mul,← mul_assoc]
      change (β (↑d⁻¹:R)*β (d:R))*g X=g X
      rw [← map_mul,d.inv_mul,map_one,one_mul]
  exact ⟨RingEquiv.ofRingHom f h left right,fun x => (extend (C x)).trans (coeff x),(extend s).trans αs⟩

end Resolution
