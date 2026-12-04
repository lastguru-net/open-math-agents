import research.Resolution.PrimeFiberCompletion
import research.Resolution.MonomialValuationPath
import research.Resolution.PowerSeriesParameterIdeal
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! Ambient hypersurface order is unchanged over the closed fiber when
a finite-type model, or any of its affine blowup charts, is pulled back
from the polynomial base to its completion. -/

noncomputable section
namespace Resolution
open IsLocalRing TensorProduct
open scoped TensorProduct
universe u v

/-- Local orders agree under a flat map when the extended prime generates
the maximal ideal after localization at the chosen branch. -/
theorem local_order_iff_of_locally_extended_prime {D T : Type*} [CommRing D] [CommRing T]
    (j : D →+* T) (flat : j.Flat) (P : Ideal T) [P.IsPrime]
    (extended : ((P.comap j).map j).map (algebraMap T (Localization.AtPrime P)) =
      maximalIdeal (Localization.AtPrime P)) (f : D) (r : ℕ) :
    algebraMap T (Localization.AtPrime P) (j f) ∈ maximalIdeal (Localization.AtPrime P)^r ↔
      algebraMap D (Localization.AtPrime (P.comap j)) f ∈ maximalIdeal (Localization.AtPrime (P.comap j))^r := by
  let q := P.comap j
  let L := Localization.AtPrime q
  let M := Localization.AtPrime P
  let g := Localization.localRingHom q P j rfl
  have comp : g.comp (algebraMap D L) = (algebraMap T M).comp j :=
    RingHom.ext (Localization.localRingHom_to_map q P j rfl)
  have mg : (maximalIdeal L).map g = maximalIdeal M := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q L,Ideal.map_map,comp,← Ideal.map_map]
    exact extended
  let := g.toAlgebra
  have : IsLocalHom (algebraMap L M) := Localization.isLocalHom_localRingHom q P j rfl
  have : Module.Flat L M := flat.localRingHom P q rfl
  have : Module.FaithfullyFlat L M := Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [← Localization.localRingHom_to_map q P j rfl,← mg,← Ideal.map_pow]
  change algebraMap D L f ∈ (((maximalIdeal L)^r).map (algebraMap L M)).comap (algebraMap L M) ↔ _
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat]

/-- If a prime extends to the given prime along a flat map, every order
test in their local rings has the same result on elements of the source. -/
theorem local_order_iff_of_extended_prime {D T : Type*} [CommRing D] [CommRing T]
    (j : D →+* T) (flat : j.Flat) (P : Ideal T) [P.IsPrime]
    (extended : (P.comap j).map j = P) (f : D) (r : ℕ) :
    algebraMap T (Localization.AtPrime P) (j f) ∈ maximalIdeal (Localization.AtPrime P)^r ↔
      algebraMap D (Localization.AtPrime (P.comap j)) f ∈ maximalIdeal (Localization.AtPrime (P.comap j))^r := by
  apply local_order_iff_of_locally_extended_prime j flat P
  rw [extended,IsLocalization.AtPrime.map_eq_maximalIdeal]

variable (A : Type u) [CommRing A] (I : Ideal A)
    (D : Type v) [CommRing D] [Algebra A D]

/-- Surjectivity modulo the base ideal makes every ideal above it in
a pulled-back affine chart extended from the original chart. -/
theorem extended_after_base_change (B : Type*) [CommRing B] [Algebra A B]
    (dense : ∀ b : B, ∃ a : A, b-algebraMap A B a ∈ I.map (algebraMap A B))
    (P : Ideal (D ⊗[A] B))
    (fiber : I.map (algebraMap A _) ≤ P) :
    (P.comap (algebraMap D _)).map (algebraMap D _) = P := by
  let T := D ⊗[A] B
  let j := algebraMap D T
  let ι := (Algebra.TensorProduct.includeRight : B →ₐ[A] T).toRingHom
  let q := P.comap j
  have cmp : ι.comp (algebraMap A B) = j.comp (algebraMap A D) := by
    ext a
    exact (Algebra.TensorProduct.includeRight.commutes a).trans (IsScalarTower.algebraMap_apply A D T a)
  have le : (I.map (algebraMap A D)).map j ≤ q.map j := by
    apply Ideal.map_mono
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change j (algebraMap A D a) ∈ P
    rw [← IsScalarTower.algebraMap_apply A D T]
    exact fiber (Ideal.mem_map_of_mem _ ha)
  have approx (y : T) : ∃ x : D, y - j x ∈ q.map j := by
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0,by simp⟩
    | tmul d b =>
      obtain ⟨a,ha⟩ := dense b
      refine ⟨d * algebraMap A D a,?_⟩
      have prod : d ⊗ₜ[A] b = j d * ι b := by
        change _ = (d ⊗ₜ[A] (1 : B)) * ((1 : D) ⊗ₜ[A] b)
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have base : ι (algebraMap A B a) = j (algebraMap A D a) := RingHom.congr_fun cmp a
      rw [prod,map_mul,← base,← mul_sub,← map_sub]
      apply (q.map j).mul_mem_left
      apply le
      rw [Ideal.map_map,← cmp,← Ideal.map_map]
      exact Ideal.mem_map_of_mem ι ha
    | add x y hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,by rw [map_add,add_sub_add_comm]; exact (q.map j).add_mem ha hb⟩
  refine le_antisymm Ideal.map_comap_le ?_
  intro y hy
  obtain ⟨x,hx⟩ := approx y
  have jx : j x ∈ P := (P.sub_mem_iff_right hy).mp (Ideal.map_comap_le hx)
  exact sub_add_cancel y (j x) ▸ (q.map j).add_mem hx (Ideal.mem_map_of_mem j (show x ∈ q from jx))

/-- Every local order inequality, measured at the center of a valuation
on the closed fiber, survives completion of the original algebraic base. -/
theorem local_order_after_base_completion [IsNoetherianRing A] (P : Ideal (D ⊗[A] AdicCompletion I A)) [P.IsPrime]
    (fiber : I.map (algebraMap A _) ≤ P) (f : D) (r : ℕ) :
    let j := algebraMap D (D ⊗[A] AdicCompletion I A)
    algebraMap _ (Localization.AtPrime P) (j f) ∈ maximalIdeal (Localization.AtPrime P)^r ↔
      algebraMap D (Localization.AtPrime (P.comap j)) f ∈ maximalIdeal (Localization.AtPrime (P.comap j))^r :=
  local_order_iff_of_extended_prime _ (RingHom.flat_algebraMap_iff.mpr inferInstance) P
    (extended_after_base_change A I D _ (fun b => by
      simpa only [pow_one] using Lipman.approximation_in_completion A I b 1) P fiber) f r

section FormalBase
variable {σ k : Type u} [Field k] [Fintype σ]
private abbrev A₀ (σ k : Type u) [Field k] := MvPolynomial σ k
private abbrev S₀ (σ k : Type u) [Field k] := MvPowerSeries σ k

/-- The local order on an algebraic blowup chart agrees with its local
order after pullback to the formal power series base at the origin. -/
theorem local_order_on_formal_base (D : Type v) [CommRing D] [Algebra (A₀ σ k) D]
    (P : Ideal (D ⊗[A₀ σ k] S₀ σ k)) [P.IsPrime]
    (fiber : (MvPolynomial.idealOfVars σ k).map (algebraMap _ _) ≤ P) (f : D) (r : ℕ) :
    let j := algebraMap D (D ⊗[A₀ σ k] S₀ σ k)
    algebraMap _ (Localization.AtPrime P) (j f) ∈ maximalIdeal (Localization.AtPrime P)^r ↔
      algebraMap D (Localization.AtPrime (P.comap j)) f ∈ maximalIdeal (Localization.AtPrime (P.comap j))^r := by
  let I := MvPolynomial.idealOfVars σ k
  let S := S₀ σ k
  have dense (b : S) : ∃ a : A₀ σ k, b-algebraMap _ S a ∈ I.map (algebraMap _ S) := by
    refine ⟨MvPolynomial.C (MvPowerSeries.constantCoeff b),?_⟩
    have eq : I.map (algebraMap _ S) = Ideal.span (Set.range (MvPowerSeries.X : σ → S)) := by
      change (Ideal.span (Set.range MvPolynomial.X)).map (algebraMap (A₀ σ k) S) = _
      rw [Ideal.map_span,← Set.range_comp]
      have var : (algebraMap (A₀ σ k) S) ∘ MvPolynomial.X = MvPowerSeries.X :=
        funext fun i => MvPolynomial.coe_X i
      rw [var]
    rw [eq]
    apply MvPowerSeries.mem_span_range_X_of_constantCoeff_eq_zero
    change MvPowerSeries.constantCoeff (b-((MvPolynomial.C (MvPowerSeries.constantCoeff b) : A₀ σ k) : S₀ σ k)) = 0
    rw [MvPolynomial.coe_C,map_sub,MvPowerSeries.constantCoeff_C,sub_self]
  let : Module.Flat (A₀ σ k) S := Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv σ k).toLinearEquiv
  exact local_order_iff_of_extended_prime _ (RingHom.flat_algebraMap_iff.mpr inferInstance) P
    (extended_after_base_change _ I D S dense P fiber) f r

variable [DecidableEq σ] {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]

/-- The terminal chart of the valuation-guided monomial reduction still
has lower ambient order over the origin after pullback to the completed
base. This holds for the composite base map of any chosen chart path. -/
theorem MonomialCover.valuation_improvement_over_formal_base {p : ℕ} (hp : 0 < p) (d : σ →₀ ℕ)
    {c : k} (hc : c ≠ 0) (clean : ¬ ∀ i, p ∣ d i) (β : MvPolynomial (Option σ) k →+* V)
    (van : β (MonicCover.equation p (coefficients p d c)) = 0) (torus : ∀ i : σ, β (MvPolynomial.X (some i)) ≠ 0) :
    ∃ (e : σ →₀ ℕ) (γ : MvPolynomial (Option σ) k →+* V),
      Relation.ReflTransGen (ValuationStep p) (d,β) (e,γ) ∧ γ (MonicCover.equation p (coefficients p e c)) = 0 ∧
      ∀ (α : A₀ σ k →+* MvPolynomial (Option σ) k), letI := α.toAlgebra
        let D := MvPolynomial (Option σ) k
        let T := D ⊗[A₀ σ k] S₀ σ k
        ∀ (P : Ideal T) [P.IsPrime], (MvPolynomial.idealOfVars σ k).map (algebraMap _ T) ≤ P →
          algebraMap T (Localization.AtPrime P) (algebraMap D T (MonicCover.equation p (coefficients p e c))) ∉
            maximalIdeal (Localization.AtPrime P)^p := by
  obtain ⟨e,γ,path,z,improved⟩ := valuation_improvement hp d hc clean β van torus
  refine ⟨e,γ,path,z,fun α => ?_⟩
  let := α.toAlgebra
  dsimp only
  intro P hP fiber
  exact mt (local_order_on_formal_base _ P fiber _ p).mp (improved _)

end FormalBase
end Resolution
