import research.Resolution.AlgebraicCoverCenter
import research.Resolution.NormalMixedCurveTermination
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RingHom.Flat

/-! Compatibility of the algebraic mixed curve with a translated
coordinate on a flat extension of its polynomial base. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable

universe u
variable {A S : Type u} [CommRing A] [CommRing S]

/-- Extend the base map to the ambient ring and translate the ordinate. -/
def translatedCoverMap (φ : A →+* S) (t : S) : Polynomial A →+* Polynomial S :=
  (Polynomial.taylorEquiv t).toRingEquiv.toRingHom.comp (Polynomial.mapRingHom φ)

theorem translatedCoverMap_C (φ : A →+* S) (t : S) (x : A) :
    translatedCoverMap φ t (Polynomial.C x)=Polynomial.C (φ x) := by
  change Polynomial.taylor t ((Polynomial.C x).map φ)=_
  rw [Polynomial.map_C,Polynomial.taylor_C]

theorem translatedCoverMap_X (φ : A →+* S) (t : S) :
    translatedCoverMap φ t Polynomial.X=Polynomial.X+Polynomial.C t := by
  change Polynomial.taylor t (Polynomial.X.map φ)=_
  rw [Polynomial.map_X,Polynomial.taylor_X]

theorem translatedCoverMap_flat (φ : A →+* S) (flat : φ.Flat) (t : S) :
    (translatedCoverMap φ t).Flat := by
  let := φ.toAlgebra
  let := Polynomial.algebra A S
  have poly : (Polynomial.mapRingHom φ).Flat :=
    RingHom.Flat.isStableUnderBaseChange A S (Polynomial A) (Polynomial S) flat
  exact poly.comp (.of_bijective (Polynomial.taylorEquiv t).bijective)

/-- The scaled polynomial certificate determines the same center as the
translated equation over a radical base ideal. -/
theorem translated_mixed_center (p : ℕ) [Fact p.Prime] [CharP S p] (φ : A →+* S)
    (I : Ideal A) (J : Ideal S) (image : I.map φ=J) (rad : J.IsRadical)
    (V W d z : A) (t : S) (unit : IsUnit (φ d)) (linear : φ V∈J)
    (constant : φ W+t^p-φ V*t∈J^p) (certificate : d^p*W-z^p+d^(p-1)*V*z∈I^p) :
    let ψ := translatedCoverMap φ t
    ψ (coverPolynomial p V W)=coverPolynomial p (φ V) (φ W+t^p-φ V*t) ∧
      (ordinateCurveIdeal I d z).map ψ=ordinateCurveIdeal J 1 0 := by
  intro ψ
  let π := Ideal.Quotient.mk J
  have lin : π (φ V)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr linear
  have con := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self (Fact.out : p.Prime).ne_zero constant)
  change π (φ W+t^p-φ V*t)=0 at con
  have cert := Ideal.mem_map_of_mem φ certificate
  rw [Ideal.map_pow,image] at cert
  have alg := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self (Fact.out : p.Prime).ne_zero cert)
  change π (φ (d^p*W-z^p+d^(p-1)*V*z))=0 at alg
  simp only [map_add,map_sub,map_mul,map_pow,lin,zero_mul,sub_zero,mul_zero,add_zero] at alg con
  have err : φ z+φ d*t∈J := by
    apply rad
    refine ⟨p,?_⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π ((φ z+φ d*t)^p)=0
    rw [add_pow_char,mul_pow,map_add,map_mul,map_pow,map_pow,map_pow]
    linear_combination (π (φ d))^p*con - alg
  have : CharP (Polynomial S) p := charP_of_injective_ringHom Polynomial.C_injective p
  constructor
  · simp only [coverPolynomial,map_add,map_sub,map_mul,map_pow,ψ,translatedCoverMap_C,translatedCoverMap_X,add_pow_char]
    ring
  · have comm : ψ.comp Polynomial.C=Polynomial.C.comp φ := RingHom.ext (translatedCoverMap_C φ t)
    unfold ordinateCurveIdeal
    rw [Ideal.map_sup,Ideal.map_map,comm,← Ideal.map_map,image,Ideal.map_span,Set.image_singleton]
    simp only [map_add,map_mul,ψ,translatedCoverMap_C,translatedCoverMap_X,Polynomial.C_1,
      Polynomial.C_0,one_mul,add_zero]
    apply sup_span_of_unit_congruence (J.map Polynomial.C) (unit.map Polynomial.C)
    convert Ideal.mem_map_of_mem Polynomial.C err using 1
    rw [map_add,map_mul]
    ring

end Resolution.ArtinSchreier
