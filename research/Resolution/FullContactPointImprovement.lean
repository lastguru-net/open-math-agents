import research.Resolution.MixedCoverContactSurface
import research.Resolution.ExceptionalPointBlowup

/-! Order improvement on an entire algebraic affine chart of a point
blowup when the contact equations cut out its exceptional direction.
The test applies to all primes and all residue fields. -/
noncomputable section
namespace Resolution.ContactSurface
open AlgebraicGeometry IsLocalRing
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- If the exceptional coordinate is a contact equation modulo the square
of the center, the divided hypersurface has order below p at every
exceptional prime of that chart. -/
theorem chart_order_drops (J : Ideal R) (fg : J.FG) (a : R) (ha : a∈J) (p : ℕ) (pos : p≠0)
    (G : R) (along : G∈J^p) (direction : a∈Ideal.derivativeIter k (p-1) (Ideal.span {G}) ⊔ J^2) :
    let B := affineBlowUpAlgebra J a
    let φ := algebraMap R B
    ∃ G' : B, φ G=φ a^p*G' ∧ ∀ (Q : Ideal B) [Q.IsPrime], φ a∈Q →
      algebraMap B (Localization.AtPrime Q) G'∉(maximalIdeal (Localization.AtPrime Q))^p := by
  intro B φ
  obtain ⟨H,contact,V,rest,sum⟩ := Submodule.mem_sup.mp direction
  obtain ⟨G',H',g,h,_,locus⟩ := affine_blowup_contact J fg a ha p pos G H along contact
  have mapped := Ideal.mem_map_of_mem φ rest
  rw [Ideal.map_pow,affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at mapped
  obtain ⟨w,div⟩ := mapped
  have unit : H'+φ a*w=1 := by
    apply (mul_cancel_left_mem_nonZeroDivisors (affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors (I := J) (a := a))).mp
    change φ a*(H'+φ a*w)=φ a*1
    calc
      _ = φ a*H'+φ a^2*w := by ring
      _ = _ := by rw [← h,← div,← map_add,sum,mul_one]
  refine ⟨G',g,fun Q prime exc high => ?_⟩
  apply Q.one_notMem
  exact unit ▸ Q.add_mem (locus Q high) (Q.mul_mem_right _ exc)

end Resolution.ContactSurface

namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.ContactSurface AlgebraicGeometry IsLocalRing MvPowerSeries
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => TernarySeries k

/-- The order-p stratum disappears from the whole exceptional fiber on
the three ambient charts covering the blowup of the rational mixed-cover
point, provided the derivative ideal of the linear coefficient spans
the three base cotangent directions. -/
theorem full_contact_point_improves (p : ℕ) [Fact p.Prime] [CharP k p] (g F : A) (r : k)
    (power : coverPolynomial p (g:S) (F:S)∈(LocalPolynomialOrder.center (maximalIdeal S) (C r))^p)
    (rank : MvPolynomial.idealOfVars (Fin 3) k≤
      Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g}) ⊔ (MvPolynomial.idealOfVars (Fin 3) k)^2) :
    HasPolynomialPointBlowup p g F r ∧
      let J := ordinateCurveIdeal (MvPolynomial.idealOfVars (Fin 3) k) 1 (-MvPolynomial.C r)
      let G := coverPolynomial p g F
      ∀ j : Fin 3, let a := Polynomial.C (MvPolynomial.X j : A)
        let B := affineBlowUpAlgebra J a
        let φ := algebraMap _ B
        ∃ G' : B, φ G=φ a^p*G' ∧ ∀ (Q : Ideal B) [Q.IsPrime], φ a∈Q →
          algebraMap B (Localization.AtPrime Q) G'∉(maximalIdeal (Localization.AtPrime Q))^p := by
  refine ⟨point_blowup_of_closed_order p g F r power,?_⟩
  intro J G j a B φ
  let m := MvPolynomial.idealOfVars (Fin 3) k
  let D := Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g})
  let T := Ideal.derivativeIter k (p-1) (Ideal.span {G})
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨lin,con⟩ := point_order_coefficients p g F r power
  have blow := mixed_center_blowup A p g F (Set.range MvPolynomial.X) 1 (-MvPolynomial.C r) lin con
  have along : G∈J^p := by simpa using blow.1
  have old : m.map Polynomial.C≤J := le_sup_left
  have first : D.map Polynomial.C≤T := by
    apply Ideal.map_le_iff_le_comap.mpr
    have le := mixed_cover_contact_from_linear p g F ((p-1)-1)
    rwa [show ((p-1)-1)+1=p-1 by omega] at le
  have bound : m.map Polynomial.C≤T ⊔ J^2 := by
    have le := Ideal.map_mono (f := (Polynomial.C : A →+* Polynomial A)) rank
    rw [Ideal.map_sup,Ideal.map_pow] at le
    exact le.trans (sup_le_sup first (Ideal.pow_right_mono old 2))
  have axis : a∈m.map Polynomial.C := Ideal.mem_map_of_mem Polynomial.C (Ideal.subset_span (Set.mem_range_self j))
  exact chart_order_drops (k := k) J (IsNoetherian.noetherian _) a (old axis) p
    (Fact.out : p.Prime).ne_zero G along (bound axis)

end Resolution.ArtinSchreier
