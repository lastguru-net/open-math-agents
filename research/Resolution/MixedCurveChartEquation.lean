import research.Resolution.AlgebraicMixedCurveBlowup
import research.Resolution.ScaledRootBlowup
import research.Resolution.BlowupChartEquiv

/-! Equations on the two base charts of a mixed curve blowup. Over the
open where the ordinate denominator is a unit the chart algebra itself
is a monic degree-p cover of the corresponding base blowup chart. -/
noncomputable section
namespace Resolution.ArtinSchreier
open AlgebraicGeometry Polynomial
universe u v

private theorem mixed_value {S : Type*} [CommRing S] {p : ℕ} (hp : 0 < p) (c w m f : S) :
    (c*w)^p-(c^(p-1)*m)*(c*w)+c^p*f=c^p*(w^p-m*w+f) := by
  rw [mul_pow]
  have power : c^(p-1)*c=c^p := by rw [← pow_succ,Nat.sub_one_add_one hp.ne']
  linear_combination -(m*w)*power

private theorem translate_value {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime] [CharP R p]
    (M F d b : R) (i : R →+* S) (y : S) :
    i d^p*(y^p-i M*y+i F)=(i d*y+i b)^p-i (d^(p-1)*M)*(i d*y+i b)+i (d^p*F-b^p+d^(p-1)*M*b) := by
  have eq := congrArg (eval₂RingHom i y) (mixed_ordinate_identity p M F d b)
  have co (r : R) : eval₂RingHom i y (C r)=i r := eval₂_C ..
  have xx : eval₂RingHom i y X=y := eval₂_X ..
  simpa only [coverPolynomial,map_add,map_sub,map_mul,map_pow,co,xx] using eq

private theorem cover_root_value {R : Type*} [CommRing R] (p : ℕ) (M F : R) :
    let G := coverPolynomial p M F
    let j := AdjoinRoot.of G
    let w := AdjoinRoot.root G
    w^p-j M*w+j F=0 := by
  intro G j w
  have law := AdjoinRoot.eval₂_root G
  change (X^p-C M*X+C F).eval₂ j w=0 at law
  simpa only [eval₂_add,eval₂_sub,eval₂_mul,eval₂_X_pow,eval₂_X,eval₂_C] using law

private theorem mixed_lift {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) (M F : R)
    (j : R →+* S) (w : S) (law : w^p-j M*w+j F=0) :
    let G := coverPolynomial p M F
    ∃ f : AdjoinRoot G →+* S, f.comp (AdjoinRoot.of G)=j ∧ f (AdjoinRoot.root G)=w := by
  have ev : (coverPolynomial p M F).eval₂ j w=0 := by simpa [coverPolynomial] using law
  exact ⟨AdjoinRoot.lift j w ev,AdjoinRoot.lift_comp_of ev,AdjoinRoot.lift_root ev⟩

/-- On the a-chart the new ordinate W satisfies W^p−mW+f. Here m
and f are the two divided coefficients. The map on the original cover
sends dZ+b to aW. This works for arbitrary generators of the center. -/
theorem mixed_curve_chart {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (J : Ideal R) (a : R) (ha : a ∈ J) (d : Rˣ) (b M F : R)
    (linear : (d:R)^(p-1)*M ∈ J^(p-1)) (constant : (d:R)^p*F-b^p+(d:R)^(p-1)*M*b ∈ J^p) :
    let G := coverPolynomial p M F
    let D := affineBlowUpAlgebra J a
    let i := AdjoinRoot.of G
    let h := algebraMap R D
    let z := i (d:R)*AdjoinRoot.root G+i b
    let I := J.map i ⊔ Ideal.span {z}
    ∃ m f : D, h ((d:R)^(p-1)*M)=(h a)^(p-1)*m ∧
      h ((d:R)^p*F-b^p+(d:R)^(p-1)*M*b)=(h a)^p*f ∧
      ∃ E : affineBlowUpAlgebra I (i a) ≃+* AdjoinRoot (coverPolynomial p m f),
        let γ := E.toRingHom.comp (algebraMap (AdjoinRoot G) _)
        γ.comp i=(AdjoinRoot.of (coverPolynomial p m f)).comp h ∧
          γ z=AdjoinRoot.of (coverPolynomial p m f) (h a)*AdjoinRoot.root (coverPolynomial p m f) := by
  intro G D i h z I
  let L := (d:R)^(p-1)*M
  let C₀ := (d:R)^p*F-b^p+(d:R)^(p-1)*M*b
  have baseJ : J.map h=Ideal.span {h a} := affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha
  have div (n : ℕ) (g : R) (high : g ∈ J^n) : (h a)^n ∣ h g := by
    have mem := Ideal.mem_map_of_mem h high
    rwa [Ideal.map_pow,baseJ,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at mem
  obtain ⟨m,hm⟩ := div (p-1) L linear
  obtain ⟨f,hf⟩ := div p C₀ constant
  let H := coverPolynomial p m f
  let B := AdjoinRoot H
  let j := AdjoinRoot.of H
  let w := AdjoinRoot.root H
  let k := j.comp h
  let c := k a
  let y := k (↑d⁻¹:R)*(c*w-k b)
  have dy : k (d:R)*y+k b=c*w := by
    dsimp only [y]; rw [← mul_assoc,← map_mul,Units.mul_inv,map_one,one_mul,sub_add_cancel]
  have km : k L=c^(p-1)*j m := by change j (h L)=_; rw [hm,map_mul,map_pow]; rfl
  have kf : k C₀=c^p*j f := by change j (h C₀)=_; rw [hf,map_mul,map_pow]; rfl
  have law := translate_value p M F d b k y
  change k (d:R)^p*(y^p-k M*y+k F)=(k d*y+k b)^p-k L*(k d*y+k b)+k C₀ at law
  rw [dy,km,kf,mixed_value (Fact.out : p.Prime).pos,show w^p-j m*w+j f=0 from cover_root_value p m f,mul_zero] at law
  have old := ((d.isUnit.map k).pow p).mul_left_cancel (law.trans (mul_zero _).symm)
  obtain ⟨ι,ιi,ιy⟩ := mixed_lift p M F k y old
  have iz : ι z=c*w := by
    change ι (i (d:R)*AdjoinRoot.root G+i b)=_
    have coeff (r : R) : ι (i r)=k r := RingHom.congr_fun ιi r
    rw [map_add,map_mul,ιy,coeff,coeff]
    exact dy
  have ix : ι (i a)=c := RingHom.congr_fun ιi a
  have xI : i a ∈ I := le_sup_left (b := Ideal.span {z}) (Ideal.mem_map_of_mem i ha)
  have zI : z ∈ I := le_sup_right (a := J.map i) (Ideal.mem_span_singleton_self _)
  have xreg : h a ∈ nonZeroDivisors D := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  have creg : c ∈ nonZeroDivisors B := monic_regular (by
    rcases subsingleton_or_nontrivial D with sub|non
    · exact Subsingleton.elim _ _
    · exact (monic_coverPolynomial p (Fact.out : p.Prime).one_lt m f).1) _ xreg
  have reg : ι (i a) ∈ nonZeroDivisors B := ix ▸ creg
  have image : I.map ι=Ideal.span {ι (i a)} := by
    change (J.map i ⊔ Ideal.span {z}).map ι=_
    rw [Ideal.map_sup,Ideal.map_map,ιi,show k=j.comp h from rfl,← Ideal.map_map,baseJ,Ideal.map_span,
      Set.image_singleton,Ideal.map_span,Set.image_singleton,iz,ix,show j (h a)=c from rfl,sup_eq_left,
      Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  let V := affineBlowUpAlgebra I (i a)
  let τ := algebraMap (AdjoinRoot G) V
  let δ := affineBlowUpAlgebra.lift ι xI reg image
  have δτ : δ.comp τ=ι := affineBlowUpAlgebra.lift_comp_algebraMap ι xI reg image
  let μ := τ.comp i
  have gen : I.map τ=Ideal.span {μ a} := affineBlowUpAlgebra.map_algebraMap_eq_span_singleton xI
  have rμ : μ a ∈ nonZeroDivisors V := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  have baseμ : J.map μ=Ideal.span {μ a} := by
    apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem μ ha))
    rw [← gen,show μ=τ.comp i from rfl,← Ideal.map_map]
    exact Ideal.map_mono le_sup_left
  let ν := affineBlowUpAlgebra.lift μ ha rμ baseμ
  have νh : ν.comp h=μ := affineBlowUpAlgebra.lift_comp_algebraMap μ ha rμ baseμ
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (gen ▸ Ideal.mem_map_of_mem τ zI)
  have μm : μ L=(μ a)^(p-1)*ν m := by rw [← νh,RingHom.comp_apply,hm,map_mul,map_pow]; rfl
  have μf : μ C₀=(μ a)^p*ν f := by rw [← νh,RingHom.comp_apply,hf,map_mul,map_pow]; rfl
  let u := τ (AdjoinRoot.root G)
  have rel := translate_value p M F d b μ u
  have src : u^p-μ M*u+μ F=0 := by
    simpa only [u,μ,RingHom.comp_apply,map_add,map_sub,map_pow,map_mul,map_zero] using
      congrArg τ (show AdjoinRoot.root G^p-i M*AdjoinRoot.root G+i F=0 from cover_root_value p M F)
  have tz : μ (d:R)*u+μ b=μ a*v := by
    simpa only [z,map_add,map_mul,μ,RingHom.comp_apply,u] using hv
  change μ (d:R)^p*(u^p-μ M*u+μ F)=(μ d*u+μ b)^p-μ L*(μ d*u+μ b)+μ C₀ at rel
  rw [src,mul_zero,tz,μm,μf,mixed_value (Fact.out : p.Prime).pos] at rel
  have newlaw := (mul_cancel_left_mem_nonZeroDivisors (pow_mem rμ p)).mp (rel.symm.trans (mul_zero _).symm)
  obtain ⟨ψ,ψj,ψw⟩ := mixed_lift p m f ν v newlaw
  have back : ψ.comp ι=τ := by
    apply AdjoinRoot.ringHom_ext
    · rw [RingHom.comp_assoc,ιi,show k=j.comp h from rfl,← RingHom.comp_assoc,ψj,νh]
    · change ψ (ι (AdjoinRoot.root G))=u
      apply (d.isUnit.map μ).mul_left_cancel
      apply add_right_cancel (b := μ b)
      have comp : ψ.comp k=μ := by rw [show k=j.comp h from rfl,← RingHom.comp_assoc,ψj,νh]
      have lhs := congrArg ψ dy
      simp only [map_add,map_mul,show ψ (k (d:R))=_ from RingHom.congr_fun comp (d:R),
        show ψ (k b)=_ from RingHom.congr_fun comp b,show ψ c=_ from RingHom.congr_fun comp a,show ψ w=v from ψw] at lhs
      rw [ιy]; exact lhs.trans tz.symm
  have left : ψ.comp δ=RingHom.id V := by
    apply affineBlowUpAlgebra.chart_map_ext xI τ rμ _ rfl
    rw [RingHom.comp_assoc,δτ,back]
  have δν : δ.comp ν=j := by
    apply affineBlowUpAlgebra.chart_map_ext ha k creg _ rfl
    rw [RingHom.comp_assoc,νh,show μ=τ.comp i from rfl,← RingHom.comp_assoc,δτ,ιi]
  have right : δ.comp ψ=RingHom.id B := by
    apply AdjoinRoot.ringHom_ext
    · rw [RingHom.comp_assoc,ψj,δν]; rfl
    · change δ (ψ w)=w
      rw [ψw]
      apply (mul_cancel_left_mem_nonZeroDivisors creg).mp
      have eq := congrArg δ hv
      rw [map_mul,show δ (τ z)=_ from RingHom.congr_fun δτ z,
        show δ (μ a)=_ from RingHom.congr_fun δτ (i a),iz,ix] at eq
      exact eq.symm
  refine ⟨m,f,hm,hf,RingEquiv.ofRingHom δ ψ right left,δτ ▸ ιi,δτ ▸ iz⟩

end Resolution.ArtinSchreier
