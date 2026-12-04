import research.Resolution.AlgebraicMixedCurveCenter
import research.Resolution.AlgebraicCurveBlowup

/-! The two polynomial equations for the base curve, together with the
translated ordinate, define an algebraic blowup of the mixed hypersurface.
Two charts cover the entire blowup. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable AlgebraicGeometry Polynomial Matrix
open scoped Matrix
universe u

theorem mixed_ordinate_identity {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (M F d b : R) :
    let g : R[X] := C d*X+C b
    C d^p*coverPolynomial p M F =
      g^p-C (d^(p-1)*M)*g+C (d^p*F-b^p+d^(p-1)*M*b) := by
  intro g
  have pow : (C d : R[X])^(p-1)*C d=C d^p := by
    rw [← pow_succ,Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero]
  simp only [coverPolynomial,g,add_pow_char,mul_pow,map_mul,map_add,map_sub,map_pow]
  linear_combination (C M*X)*pow

/-- The order certificates for the two mixed coefficients give an
order-p ambient center wherever d is invertible. The charts in the
base directions cover the blowup of its image on the original cover. -/
theorem mixed_center_blowup (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (M F : R) (directions : Set R) (d b : R) (lin : d^(p-1)*M ∈ Ideal.span directions^(p-1))
    (con : d^p*F-b^p+d^(p-1)*M*b ∈ Ideal.span directions^p) :
    let f := coverPolynomial p M F
    let π := AdjoinRoot.mk f
    let i := AdjoinRoot.of f
    let H := ordinateCurveIdeal (Ideal.span directions) d b
    let s : Set (AdjoinRoot f) := i '' directions
    let z := π (C d*X+C b)
    let I := Ideal.span (insert z s)
    C d^p*f ∈ H^p ∧ H.map π=I ∧ ∀ x : affineBlowUp I, ∃ r : s,
      x ∈ (affineBlowUp.chart I ⟨r,Ideal.subset_span (Set.mem_insert_of_mem _ r.2)⟩).opensRange := by
  classical
  intro f π i H s z I
  let L := d^(p-1)*M
  let A := d^p*F-b^p+d^(p-1)*M*b
  let g : R[X] := C d*X+C b
  have gm : g ∈ H := le_sup_right (a := (Ideal.span directions).map C) (Ideal.mem_span_singleton_self g)
  have old (n : ℕ) {v : R} (hv : v ∈ Ideal.span directions^n) : C v ∈ H^n := by
    have mem := Ideal.mem_map_of_mem (C : R →+* R[X]) hv
    rw [Ideal.map_pow] at mem
    exact Ideal.pow_right_mono le_sup_left n mem
  have l := Ideal.mul_mem_mul (old _ lin) gm
  rw [← pow_succ,Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero] at l
  have identity : C d^p*f=g^p-C L*g+C A := mixed_ordinate_identity p M F d b
  refine ⟨identity ▸ (H^p).add_mem ((H^p).sub_mem (Ideal.pow_mem_pow gm p) l) (old _ con),?_,?_⟩
  · have scal : π.comp C=i := rfl
    change (ordinateCurveIdeal (Ideal.span directions) d b).map π=Ideal.span (insert z s)
    rw [ordinateCurveIdeal,Ideal.map_sup,Ideal.map_map,scal,Ideal.map_span,
      Ideal.map_span,Set.image_singleton,Ideal.span_insert z s]
    exact sup_comm _ _
  have base : (Ideal.span directions).map i=Ideal.span s := by rw [Ideal.map_span]
  have lift (n : ℕ) {v : R} (hv : v ∈ Ideal.span directions^n) : i v ∈ Ideal.span s^n := by
    have mem := Ideal.mem_map_of_mem i hv
    rwa [Ideal.map_pow,base] at mem
  have eq := congrArg π identity
  rw [map_mul,show π f=0 from AdjoinRoot.mk_self,
    mul_zero,map_add,map_sub,map_pow,map_mul] at eq
  change 0=z^p-i L*z+i A at eq
  have hp := (Fact.out : p.Prime).one_lt
  let o : Fin p := ⟨0,by omega⟩
  let u : Fin p := ⟨1,hp⟩
  let coeffs (j : Fin p) := (if j=o then i A else 0)+(if j=u then -i L else 0)
  intro x
  apply MonicCover.integral_chart_cover s z p coeffs _ _ x
  · intro j
    apply Ideal.add_mem
    · split_ifs with h
      · subst j; simpa only [o,Nat.sub_zero] using lift p con
      · exact Ideal.zero_mem _
    · split_ifs with h
      · subst j; exact (Ideal.span s^(p-1)).neg_mem (lift _ lin)
      · exact Ideal.zero_mem _
  · simp only [coeffs,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    change z^p+(i A*z^0+ -i L*z^1)=0
    rw [pow_zero,mul_one,pow_one]
    linear_combination -eq

/-- The order certificates for the two mixed coefficients give an
order-p ambient center wherever d is invertible. The charts in the two
base directions cover the blowup of its image on the original cover. -/
theorem mixed_curve_blowup (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (M F P Q d b : R) (lin : d^(p-1)*M ∈ Ideal.span {P,Q}^(p-1))
    (con : d^p*F-b^p+d^(p-1)*M*b ∈ Ideal.span {P,Q}^p) :
    let f := coverPolynomial p M F
    let π := AdjoinRoot.mk f
    let i := AdjoinRoot.of f
    let H := ordinateCurveIdeal (Ideal.span {P,Q}) d b
    let s : Set (AdjoinRoot f) := {i P,i Q}
    let z := π (C d*X+C b)
    let I := Ideal.span (insert z s)
    C d^p*f ∈ H^p ∧ H.map π=I ∧ ∀ x : affineBlowUp I, ∃ r : s,
      x ∈ (affineBlowUp.chart I ⟨r,Ideal.subset_span (Set.mem_insert_of_mem _ r.2)⟩).opensRange := by
  intro f π i H s
  have dirs : s=i '' {P,Q} := by rw [Set.image_insert_eq,Set.image_singleton]
  rw [dirs]
  exact mixed_center_blowup R p M F {P,Q} d b lin con

/-- The algebraic centers obtained from the persistent rational branch
give blowups on the polynomial threefold itself. -/
theorem rational_mixed_curve_blowup {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (M F : MvPolynomial (Fin 3) k) (ord : (prepared p (F : TernarySeries k)).order=p)
    (divides : MvPolynomial.X (0:Fin 3)^p ∣ M)
    (m f : ℕ → TernarySeries k) (mi : m 0=(M:TernarySeries k)) (fi : f 0=(F:TernarySeries k)) (a : ℕ → k)
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ P Q d b : MvPolynomial (Fin 3) k, linearRow (P:TernarySeries k) ⨯₃ linearRow (Q:TernarySeries k) ≠ 0 ∧
      MvPolynomial.constantCoeff P=0 ∧ MvPolynomial.constantCoeff Q=0 ∧ MvPolynomial.constantCoeff d ≠ 0 ∧
      let g := coverPolynomial p M F
      let π := AdjoinRoot.mk g
      let i := AdjoinRoot.of g
      let H := ordinateCurveIdeal (Ideal.span {P,Q}) d b
      let s : Set (AdjoinRoot g) := {i P,i Q}
      let z := π (C d*X+C b)
      let I := Ideal.span (insert z s)
      C d^p*g ∈ H^p ∧ H.map π=I ∧ ∀ x : affineBlowUp I, ∃ r : s,
        x ∈ (affineBlowUp.chart I ⟨r,Ideal.subset_span (Set.mem_insert_of_mem _ r.2)⟩).opensRange := by
  obtain ⟨P,Q,d,b,ind,po,qo,unit,lin,con⟩ := rational_mixed_algebraic_curve p M F ord divides m f mi fi a steps
  exact ⟨P,Q,d,b,ind,po,qo,unit,mixed_curve_blowup _ p M F P Q d b lin con⟩

end Resolution.ArtinSchreier
