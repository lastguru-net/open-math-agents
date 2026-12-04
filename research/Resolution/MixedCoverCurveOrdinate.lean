import research.Resolution.PersistentMixedCoverGraph
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! The ordinate above an equimultiple exceptional curve. A singular
prime of a mixed cover has a rational ordinate over its base residue
field. If the base curve is normal, this ordinate extends over the curve. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Polynomial IsLocalRing
variable {A : Type*} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]

/-- At a prime containing the linear coefficient, order at least two
forces a residue-field root. An irreducible residual equation would
generate the fiber prime and have order exactly one there. -/
theorem mixed_cover_root_at_prime (M F : A) (Q : Ideal (Polynomial A)) [Q.IsPrime] (lin : C M∈Q)
    (sing : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p M F)∈(maximalIdeal (Localization.AtPrime Q))^2) :
    let P := Q.comap C
    ∃ b : P.ResidueField, b^p = -(algebraMap A P.ResidueField F) := by
  let P := Q.comap C
  let K := P.ResidueField
  let φ := algebraMap A K
  let ψ := Polynomial.mapRingHom φ
  let G := coverPolynomial p M F
  let H : Polynomial K := X^p-C (-(φ F))
  have cm : φ M=0 := Ideal.algebraMap_residueField_eq_zero.mpr lin
  have eq : ψ G=H := by simp [ψ,G,H,coverPolynomial,cm]
  have orig : G ∈ Q := (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mp
    (Ideal.pow_le_self (by decide : 2≠0) sing)
  change ∃ b : K, b^p= -(φ F)
  by_contra! no
  have irr : Irreducible H := X_pow_sub_C_irreducible_of_prime (Fact.out : p.Prime) no
  let I := Ideal.span {H}
  have : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr (Irreducible.prime irr)
  let B := I.comap ψ
  have below : B.comap C=P := by
    ext x
    change ψ (C x)∈I ↔ x∈P
    rw [show ψ (C x)=C (φ x) from Polynomial.map_C _]
    constructor
    · intro mem
      by_contra nz
      have non : φ x≠0 := Ideal.algebraMap_residueField_eq_zero.not.mpr nz
      exact I.notMem_of_isUnit ((isUnit_iff_ne_zero.mpr non).map C) mem
    · intro z; rw [show φ x=0 from Ideal.algebraMap_residueField_eq_zero.mpr z,map_zero]; exact I.zero_mem
  have bm : C M∈B := (show M∈B.comap C from below ▸ lin)
  have bf : G∈B := show ψ G∈I from eq ▸ Ideal.subset_span (by simp)
  have same := mixed_cover_prime_ext p M F Q B lin orig bm bf below.symm
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q,← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl] at sing
  obtain ⟨s,hs,sq⟩ := sing
  have inh : ψ (s*G)∈I^2 := by
    have mapped := Ideal.mem_map_of_mem ψ (same ▸ sq : s*G∈B^2)
    rw [Ideal.map_pow] at mapped
    exact Ideal.pow_right_mono (Ideal.map_comap_le) _ mapped
  have divides : H^2 ∣ ψ s * H := by
    rwa [map_mul,eq,show I=Ideal.span {H} from rfl,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at inh
  rw [pow_two,mul_dvd_mul_iff_right irr.ne_zero] at divides
  apply hs
  rw [same]
  exact Ideal.mem_span_singleton.mpr divides

/-- A normal base curve makes the residue ordinate a function on that
curve. The ambient prime is its graph, without inverting a denominator. -/
theorem mixed_cover_ordinate_on_normal_curve (M F : A) (Q : Ideal (Polynomial A)) [Q.IsPrime]
    (lin : C M∈Q) (sing : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p M F)∈(maximalIdeal (Localization.AtPrime Q))^2)
    [IsIntegrallyClosed (A ⧸ Q.comap C)] : ∃ t : A, Q=LocalPolynomialOrder.center (Q.comap C) t := by
  let P := Q.comap C
  let K := P.ResidueField
  let π := Ideal.Quotient.mk P
  obtain ⟨b,root⟩ := mixed_cover_root_at_prime p M F Q lin sing
  have eq : b^p=algebraMap (A ⧸ P) K (π (-F)) := by
    change b^p=algebraMap (A ⧸ P) K (algebraMap A (A ⧸ P) (-F))
    rw [← IsScalarTower.algebraMap_apply A (A ⧸ P) K,map_neg]; exact root
  have integral : IsIntegral (A ⧸ P) (b^p) := eq ▸ isIntegral_algebraMap
  obtain ⟨v,hv⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := A ⧸ P) (Fact.out : p.Prime).pos integral
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective v
  have rt : (π t)^p = π (-F) := by
    apply IsFractionRing.injective (A ⧸ P) K
    rw [map_pow,ht,hv,eq]
  let B := LocalPolynomialOrder.center P t
  have lies : B.comap C=P := by ext x; change (C x).eval t∈P ↔ _; simp
  have bm : C M∈B := (show M∈B.comap C from lies ▸ lin)
  have bf : coverPolynomial p M F∈B := by
    change (coverPolynomial p M F).eval t ∈ P
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have z : π M=0 := Ideal.Quotient.eq_zero_iff_mem.mpr lin
    simp [coverPolynomial,π,map_pow,rt,z]
  have orig : coverPolynomial p M F∈Q := (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mp
    (Ideal.pow_le_self (by decide : 2≠0) sing)
  let : B.IsPrime := Ideal.comap_isPrime (Polynomial.evalRingHom t) P
  exact ⟨t,mixed_cover_prime_ext p M F Q B lin orig bm bf lies.symm⟩

end Resolution.ArtinSchreier
