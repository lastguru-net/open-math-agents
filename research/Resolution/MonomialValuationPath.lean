import research.Resolution.MonomialCoverImprovement
import research.Resolution.ValuationBlowupChart
import research.Resolution.AffineConicSingularCenter
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-! Local multiplicity improvement along a given valuation of a monomial
cover. The valuation maps at successive centers commute with the actual
coordinate blowup chart maps. -/

noncomputable section
namespace Resolution.MonomialCover
open AlgebraicGeometry MvPolynomial affineBlowUpAlgebra Resolution.MonicCover
universe u
variable {k σ V : Type u} [Field k] [Fintype σ] [DecidableEq σ]
    [CommRing V] [IsDomain V] [ValuationRing V]
private abbrev P := MvPolynomial (Option σ) k

/-- A prescribed valuation centered on the cover selects a divided
monomial chart and extends its map to that chart. -/
theorem valuation_step {p : ℕ} (hp : 0 < p) (d : σ →₀ ℕ) (S : Finset σ) (c : k)
    (big : p ≤ ∑ i ∈ S, d i) (β : P (k := k) (σ := σ) →+* V)
    (van : β (equation p (coefficients p d c)) = 0) (torus : ∀ i : σ, β (X (some i)) ≠ 0) :
    ∃ j ∈ S, ∃ γ : MvPolynomial (Option σ) k →+* V,
      (∀ z, γ (chartSubst k (coverCenter (S : Set σ)) (some j) z) = β z) ∧
      γ (equation p (coefficients p (dividedExponent p d S j) c)) = 0 ∧
      ∀ i : σ, γ (X (some i)) ≠ 0 := by
  classical
  let F := equation p (coefficients p d c)
  let q := Ideal.Quotient.mk (Ideal.span {F})
  let J := (coordinateIdeal k (coverCenter (S : Set σ))).map q
  let B := Ideal.Quotient.lift (Ideal.span {F}) β ((Ideal.span_singleton_le_iff_mem (RingHom.ker β)).mpr van)
  let T := insert (q (X none)) (S.image fun i => q (X (some i)))
  have gen : Ideal.span (T : Set _) = J := by
    simp [T,J,coordinateIdeal,coverCenter,Ideal.map_span,Set.image_insert_eq,Set.image_image]
  obtain ⟨i,hi⟩ : S.Nonempty := by
    by_contra! empty
    simp [empty] at big
    omega
  have non : ∃ b ∈ T, B b ≠ 0 :=
    ⟨q (X (some i)),Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi),torus i⟩
  let a (j : (S : Set σ)) : J := ⟨q (X (some j.1)),Ideal.mem_map_of_mem q
    (X_mem_coordinateIdeal k _ (by simp [coverCenter]))⟩
  obtain ⟨j,δ,extendsMap⟩ := valuation_selects_chart J T gen B non a
    (coordinate_charts_cover (S : Set σ) p (coefficients p d c) (coefficient_order p d S c big))
  let F' := equation p (coefficients p (dividedExponent p d S j) c)
  let r := Ideal.Quotient.mk (Ideal.span {F'})
  obtain ⟨e,he⟩ := chart_equiv p d S j j.2 c big
  let γ := (δ.comp e.symm.toRingHom).comp r
  have comp (z) : γ (chartSubst k (coverCenter (S : Set σ)) (some j.1) z) = β z := by
    change δ (e.symm (r _)) = _
    rw [← he z,e.symm_apply_apply]
    exact RingHom.congr_fun extendsMap (q z)
  refine ⟨j,j.2,γ,comp,?_,fun i hi => ?_⟩
  · have zero : r F' = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    change δ (e.symm (r F')) = 0
    rw [zero,map_zero,map_zero]
  · have old := comp (X (some i))
    apply torus i
    rw [← old]
    by_cases hit : some i ∈ coverCenter (S : Set σ) ∧ some i ≠ some j.1
    · rw [chartSubst_X_of_mem _ _ _ hit.1 hit.2,map_mul,hi,zero_mul]
    · rwa [chartSubst_X_of_not _ _ _ hit]

/-- The local chart transition, with its map to a fixed valuation ring. -/
def ValuationStep (p : ℕ) (s t : (σ →₀ ℕ) × (MvPolynomial (Option σ) k →+* V)) : Prop :=
  ∃ (S : Finset σ) (j : σ), MinimalCenter p s.1 S ∧ j ∈ S ∧ t.1 = dividedExponent p s.1 S j ∧
    ∀ z, t.2 (chartSubst k (coverCenter (S : Set σ)) (some j) z) = s.2 z

/-- Along any valuation whose generic point lies over the base torus, a
finite sequence of actual local blowup charts ends with ambient order
strictly below p at the center of that valuation. -/
theorem valuation_improvement {p : ℕ} (hp : 0 < p) (d : σ →₀ ℕ) {c : k} (hc : c ≠ 0)
    (clean : ¬ ∀ i, p ∣ d i) (β : MvPolynomial (Option σ) k →+* V)
    (van : β (equation p (coefficients p d c)) = 0) (torus : ∀ i : σ, β (X (some i)) ≠ 0) :
    ∃ (e : σ →₀ ℕ) (γ : MvPolynomial (Option σ) k →+* V),
      Relation.ReflTransGen (ValuationStep p) (d,β) (e,γ) ∧ γ (equation p (coefficients p e c)) = 0 ∧
      ∀ (Q : Ideal (MvPolynomial (Option σ) k)) [Q.IsPrime],
      algebraMap _ (Localization.AtPrime Q) (equation p (coefficients p e c)) ∉
        IsLocalRing.maximalIdeal (Localization.AtPrime Q)^p := by
  have tree := finite_improvement p d hc clean
  induction tree generalizing β with
  | improved e _ improvement => exact ⟨e,β,.refl,van,improvement⟩
  | blowup e S hs trees ih =>
    obtain ⟨j,hj,g,extendsMap,v,nz⟩ := valuation_step hp e S c hs.1 β van torus
    obtain ⟨e',γ,seq,z,l⟩ := ih j hj (divided_not_multiple p e S j hj hs.1 clean) g v nz
    exact ⟨e',γ,seq.head ⟨S,j,hs,hj,rfl,extendsMap⟩,z,l⟩

/-- For degree two, improvement gives a regular affine chart containing
the valuation center. This also covers residue characteristic two. -/
theorem valuation_regular_double (d : σ →₀ ℕ) {c : k} (hc : c ≠ 0)
    (clean : ¬ ∀ i, 2 ∣ d i) (β : MvPolynomial (Option σ) k →+* V)
    (van : β (equation 2 (coefficients 2 d c)) = 0) (torus : ∀ i : σ, β (X (some i)) ≠ 0) :
    ∃ (e : σ →₀ ℕ) (γ : MvPolynomial (Option σ) k →+* V),
      Relation.ReflTransGen (ValuationStep 2) (d,β) (e,γ) ∧
      γ (equation 2 (coefficients 2 e c)) = 0 ∧
      IsRegularRing (MvPolynomial (Option σ) k ⧸ Ideal.span {equation 2 (coefficients 2 e c)}) := by
  obtain ⟨e,γ,path,z,improved⟩ := valuation_improvement (by decide : 0 < 2) d hc clean β van torus
  refine ⟨e,γ,path,z,isRegularRing_iff.mpr ?_⟩
  let F := equation 2 (coefficients 2 e c)
  let q := Ideal.Quotient.mk (Ideal.span {F})
  intro Q hQ
  let P := Q.comap q
  let L := Localization.AtPrime P
  have zero : q F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have fp : F ∈ P := by change q F ∈ Q; rw [zero]; exact Q.zero_mem
  have hm : algebraMap _ L F ∈ IsLocalRing.maximalIdeal L := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L]
    exact Ideal.mem_map_of_mem _ fp
  have := (Singularity.Algebra.quotient_span_singleton hm (improved P)).1
  exact IsRegularLocalRing.of_ringEquiv (Lipman.hypersurfaceLocalEquiv F Q)

end Resolution.MonomialCover
