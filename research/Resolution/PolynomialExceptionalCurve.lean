import research.Resolution.ExceptionalCurvePermissibility
import research.Resolution.PolynomialCurveOrigin
import research.Resolution.SmoothCoverCurveOrigin
import research.Resolution.TranslatedCurveCenter
import research.Resolution.MixedOrdinateAlgebraization
import research.Resolution.AlgebraicCurveCoverChart
import research.Resolution.AlgebraicMixedCurveBlowup

/-! Algebraization of the exceptional order-p curve in polynomial coordinates.
The polynomial equations extend to the given ambient prime and supply
the two monic charts of the algebraic blowup. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries IsLocalRing
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => TernarySeries k

open Polynomial in
private theorem zero_ordinate_ideal {R : Type*} [CommRing R] (P : Ideal R) :
    ordinateCurveIdeal P 1 0=LocalPolynomialOrder.center P 0 := by
  simp only [ordinateCurveIdeal,C_1,C_0,one_mul,add_zero]
  have Cmem : P.map Polynomial.C ≤ LocalPolynomialOrder.center P 0 :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => by change (Polynomial.C x).eval 0∈P; simpa using hx
  refine le_antisymm (sup_le Cmem (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr ?_)) ?_
  · change Polynomial.X.eval (0:R)∈P; simp
  · intro f hf
    have div : Polynomial.X ∣ f-Polynomial.C (f.eval 0) := by
      apply Polynomial.X_dvd_iff.mpr
      simp [Polynomial.coeff_zero_eq_eval_zero]
    have diff : f-Polynomial.C (f.eval 0) ∈ (Ideal.span {Polynomial.X} : Ideal (Polynomial R)) :=
      Ideal.mem_span_singleton.mpr div
    have base := Ideal.mem_map_of_mem Polynomial.C (show f.eval 0∈P from hf)
    simpa using (P.map Polynomial.C ⊔ Ideal.span {Polynomial.X}).add_mem (le_sup_right (a := P.map Polynomial.C) (b := Ideal.span {Polynomial.X}) diff) (le_sup_left (a := P.map Polynomial.C) (b := Ideal.span {Polynomial.X}) base)

universe u
open Polynomial in
private theorem untranslate_center {R T : Type u} [CommRing R] [CommRing T] (φ : R →+* T)
    (J : Ideal (Polynomial R)) (P : Ideal T) (t : T)
    (image : J.map (translatedCoverMap φ t)=ordinateCurveIdeal P 1 0) :
    J.map (mapRingHom φ)=LocalPolynomialOrder.center P t := by
  let e := (taylorEquiv t).toRingEquiv
  have cmp : (LocalPolynomialOrder.center P 0).comap e.toRingHom=LocalPolynomialOrder.center P t := by
    ext x; change (taylor t x).eval 0∈P ↔ x.eval t∈P; rw [taylor_eval,zero_add]
  have move : (J.map (mapRingHom φ)).map e.toRingHom=LocalPolynomialOrder.center P 0 := by
    rw [Ideal.map_map,← zero_ordinate_ideal]
    exact image
  rw [← cmp,← move,Ideal.comap_map_of_bijective e.toRingHom e.bijective]

/-- The descended base and ambient ideals, regular curve germ, and actual
two-chart blowup realizing the polynomial center. -/
def HasPolynomialExceptionalCurve (p : ℕ) (j : Fin 3) (g F : A) (Q : Ideal (Polynomial S)) : Prop :=
    ∃ H d z : A, MvPolynomial.constantCoeff d≠0 ∧
      let I := Ideal.span {MvPolynomial.X j,H}
      I.map (algebraMap A S)=Q.comap Polynomial.C ∧
      (ordinateCurveIdeal I d z).map (Polynomial.mapRingHom (algebraMap A S))=Q ∧
      (∃ (q : Ideal (A ⧸ I)) (_ : q.IsMaximal), q.comap (Ideal.Quotient.mk I)=RingHom.ker MvPolynomial.constantCoeff ∧
        IsRegularLocalRing (Localization.AtPrime q) ∧ ringKrullDim (Localization.AtPrime q)=1) ∧
      d^(p-1)*g∈I^(p-1) ∧ d^p*F-z^p+d^(p-1)*g*z∈I^p ∧
      HasSmoothCoverCurveOrigin p I d z (coverPolynomial p g F) ∧
      (∀ a ∈ I, IsMonicCurveChart p I a g F d z) ∧
      let f := coverPolynomial p g F
      let π := AdjoinRoot.mk f
      let ι := AdjoinRoot.of f
      let K := ordinateCurveIdeal I d z
      let dirs : Set (AdjoinRoot f) := {ι (MvPolynomial.X j),ι H}
      let U := Ideal.span (insert (π (Polynomial.C d*Polynomial.X+Polynomial.C z)) dirs)
      Polynomial.C d^p*f∈K^p ∧ K.map π=U ∧ ∀ x : AlgebraicGeometry.affineBlowUp U, ∃ r : dirs,
        x∈(AlgebraicGeometry.affineBlowUp.chart U ⟨r,Ideal.subset_span (Set.mem_insert_of_mem _ r.2)⟩).opensRange

/-- A polynomial of contact generates the base curve together with the exceptional
coordinate. Its order-p ambient prime lifts from an actual polynomial center. -/
theorem polynomial_exceptional_curve [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : Fin 3) (ij : i≠j) (g F : A) (same : (g:S).order=(p-1:ℕ))
    (pure : coeff (Finsupp.single i (p-1)) (g:S)≠0)
    (Q : Ideal (Polynomial S)) [Q.IsPrime] (height : (Q.comap Polynomial.C).height≤2)
    (exc : Polynomial.C (X j)∈Q)
    (high : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p (g:S) (F:S)) ∈
      (maximalIdeal (Localization.AtPrime Q))^p) :
    HasPolynomialExceptionalCurve p j g F Q := by
  let : IsDomain S := NoZeroDivisors.to_isDomain _
  let P := Q.comap Polynomial.C
  let w := List.replicate ((p-1)-1) i
  have hp := (Fact.out : p.Prime).one_lt
  let : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  obtain ⟨H,eq⟩ := iteratedPartial_polynomial w g
  obtain ⟨atZero,transverse⟩ := transverse_partial_smooth p i (p-1) (by omega) (by omega) (g:S) same pure
  change constantCoeff (iteratedPartial w (g:S))=0 at atZero
  rw [← eq] at atZero
  obtain ⟨b,zero,assoc⟩ := smooth_equation_is_section i (H:S) atZero (eq ▸ transverse)
  have contact : (H:S)∈P := eq ▸ mixed_cover_contact_at_prime p (g:S) (F:S) Q high w (by simp [w]; omega)
  have graph := graph_ideal_eq_of_height_le i j ij b zero P height exc ((P.mem_iff_of_associated assoc).mp contact)
  let I := (Ideal.span {MvPolynomial.X j,H} : Ideal A)
  let φ := algebraMap A S
  have image : I.map φ=P := by
    rw [graph]
    simp only [I,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    change Ideal.span {((MvPolynomial.X j : A) : S),(H:S)}=_
    rw [MvPolynomial.coe_X,Ideal.span_insert,Ideal.span_insert,
      Ideal.span_singleton_eq_span_singleton.mpr assoc]
  have origin : I≤RingHom.ker MvPolynomial.constantCoeff := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|h)
    · change MvPolynomial.constantCoeff (MvPolynomial.X j : A)=0; simp
    · obtain rfl := Set.mem_singleton_iff.mp h
      rw [← coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe] at atZero
      exact atZero
  obtain ⟨line,t,center,linear,constant⟩ := mixed_cover_powers_on_graph p i j ij b zero (g:S) (F:S) Q graph high
  change (g:S)∈P^(p-1) at linear
  change t^p-(g:S)*t+(F:S)∈P^p at constant
  have negative : (-t)^p= -(t^p) := by simpa [zero_pow (Fact.out : p.Prime).ne_zero] using (sub_pow_char (p := p) (0:S) t)
  have con : (F:S)-(-t)^p+(g:S)*(-t)∈P^p := by
    convert constant using 1
    rw [negative]; ring
  obtain ⟨d,z,unit,lin,cert⟩ := polynomial_mixed_ordinate_descent p I g F (-t)
    (image ▸ (inferInstance : P.IsPrime).isRadical) (image ▸ linear) (image ▸ con)
  have u : IsUnit (φ d) := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by
    change constantCoeff (d:S)≠0
    rw [← coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe]; exact unit))
  have translated := translated_mixed_center p φ I P image (inferInstance : P.IsPrime).isRadical
    g F d z t u (Ideal.pow_le_self (by omega : p-1≠0) linear) (by change (F:S)+t^p-(g:S)*t∈P^p; convert constant using 1; ring) cert
  have geometric := Resolution.regular_polynomial_curve_origin I origin (image ▸ line)
  have blowup := mixed_curve_blowup A p g F (MvPolynomial.X j) H d z lin cert
  obtain ⟨q,hq,under,reg,dim⟩ := geometric
  have smooth := smooth_cover_curve_origin I d z (coverPolynomial p g F) p
    (Fact.out : p.Prime).ne_zero blowup.1 unit q under reg dim
  exact ⟨H,d,z,unit,image,(untranslate_center φ _ P t translated.2).trans center.symm,⟨q,hq,under,reg,dim⟩,
    lin,cert,smooth,(fun a ha => monic_curve_chart_away p I a g F d z ha (fun h => unit (by simp [h])) lin cert),
    blowup⟩

end Resolution.ArtinSchreier
