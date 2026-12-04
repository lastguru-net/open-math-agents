import research.Resolution.FiniteMixedCurveCenters
import research.Resolution.ReducedFormalBase
import research.Resolution.ChartOrderAfterCompletion
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-! A borderline equimultiple formal curve determines an algebraic prime
at whose generic point the mixed equation has the same order. -/
noncomputable section
namespace Resolution
open IsLocalRing

/-- At a minimal prime of a radical ideal, its extension generates the
maximal ideal in the local ring. -/
theorem map_radical_ideal_at_minimal_prime {R : Type*} [CommRing R] (J P : Ideal R) [P.IsPrime]
    (reduced : J.IsRadical) (minimal : P ∈ J.minimalPrimes) :
    J.map (algebraMap R (Localization.AtPrime P)) = maximalIdeal (Localization.AtPrime P) := by
  let L := Localization.AtPrime P
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L]
  apply le_antisymm (Ideal.map_mono minimal.1.2)
  have reduced' : (J.map (algebraMap R L)).radical = J.map (algebraMap R L) := by
    rw [← IsLocalization.map_radical P.primeCompl L,reduced.radical]
  rw [← reduced',Ideal.radical_eq_sInf,le_sInf_iff]
  rintro Q ⟨le,prime⟩
  obtain ⟨pr,sub⟩ := ((IsLocalization.AtPrime.orderIsoOfPrime L P) ⟨Q,prime⟩).2
  rw [Ideal.map_le_iff_le_comap] at le ⊢
  exact minimal.2 ⟨pr,le⟩ sub

/-- Order tests on polynomials descend from any formal branch minimal
over an extended ideal, even if the polynomial germ splits on completion. -/
theorem local_order_of_minimal_formal_branch {σ k : Type*} [Field k] [PerfectField k] [Fintype σ]
    (p : ℕ) [Fact p.Prime] [CharP k p] (J : Ideal (MvPolynomial σ k))
    (I : Ideal (MvPowerSeries σ k)) [I.IsPrime]
    (minimal : I∈(J.map (algebraMap _ _)).minimalPrimes) (a : MvPolynomial σ k) (r : ℕ) :
    algebraMap _ (Localization.AtPrime I) (a : MvPowerSeries σ k) ∈ maximalIdeal (Localization.AtPrime I)^r ↔
      algebraMap _ (Localization.AtPrime (I.under (MvPolynomial σ k))) a ∈
        maximalIdeal (Localization.AtPrime (I.under (MvPolynomial σ k)))^r := by
  let A := MvPolynomial σ k
  let S := MvPowerSeries σ k
  let f := algebraMap A S
  let P := I.comap f
  let : Module.Flat A S := Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv σ k).toLinearEquiv
  have above : J ≤ P := Ideal.map_le_iff_le_comap.mp minimal.1.2
  have member : I∈(P.map f).minimalPrimes :=
    ⟨⟨inferInstance,Ideal.map_comap_le⟩,fun Q h sub => minimal.2 ⟨h.1,(Ideal.map_mono above).trans h.2⟩ sub⟩
  exact local_order_iff_of_locally_extended_prime f (RingHom.flat_algebraMap_iff.mpr inferInstance) I
    (map_radical_ideal_at_minimal_prime _ I (polynomial_prime_formally_radical p P) member) a r

namespace ArtinSchreier
open MvPowerSeries Resolution.Inseparable
variable {k : Type*} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "Series" => TernarySeries k
local notation "Poly" => MvPolynomial (Fin 3) k

/-- The order and a translated ordinate descend to the local polynomial
ring on any minimal formal branch of a polynomial ideal. -/
theorem borderline_order_at_minimal_branch (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    (J : Ideal Poly) (I : Ideal Series) [I.IsPrime]
    (minimal : I ∈ (J.map (algebraMap Poly Series)).minimalPrimes) (t : Series)
    (linear : (M:Series)∈I^(p-1)) (con : (F:Series)-t^p+(M:Series)*t∈I^p) :
    let P := I.under Poly
    let D := Localization.AtPrime P
    algebraMap Poly D M ∈ maximalIdeal D^(p-1) ∧
      ∃ u : D, algebraMap Poly D F-u^p+algebraMap Poly D M*u ∈ maximalIdeal D^p := by
  let P := I.under Poly
  let D := Localization.AtPrime P
  let φ := algebraMap Poly D
  let : CharP D p := charP_of_injective_ringHom (algebraMap k D).injective p
  have descend (a : Poly) (n : ℕ) (h : (a:Series)∈I^n) : φ a ∈ maximalIdeal D^n := by
    apply (local_order_of_minimal_formal_branch p _ I minimal a n).mp
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ h
  obtain ⟨d,z,non,along⟩ := polynomial_hasse_ordinate p M F ord
  have scaled := descend _ p ((along I linear).2.mp ⟨t,con⟩)
  have unit : IsUnit (d:Series) := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe]; exact non))
  have outside : d ∈ P.primeCompl := fun hd => (inferInstance : I.IsPrime).ne_top (I.eq_top_of_isUnit_mem hd unit)
  obtain ⟨v,hv⟩ := (IsLocalization.AtPrime.isUnit_to_map_iff D P d).mpr outside
  let u : D := (↑(v⁻¹):D)*φ z
  have dz : φ d*u=φ z := by simp [← hv,u,φ]
  simp only [map_add,map_sub,map_mul,map_pow] at scaled
  rw [scaled_mixed_translation_identity p _ _ u,dz,sub_self,zero_pow (Fact.out : p.Prime).ne_zero,
    add_zero,mul_zero,sub_zero] at scaled
  exact ⟨descend _ _ linear,u,((maximalIdeal D^p).unit_mul_mem_iff_mem ((hv ▸ v.isUnit).pow p)).mp scaled⟩

/-- In a normal borderline mixed cover a two-generated equimultiple formal
prime lies over an equimultiple algebraic prime. The ordinate at the
generic point can be chosen in the local polynomial ring there. -/
theorem generic_borderline_curve_center (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    (I : Ideal Series) [I.IsPrime] (gen : ∃ x y : Series, I=Ideal.span {x,y}) (t : Series)
    (linear : (M:Series)∈I^(p-1)) (con : (F:Series)-t^p+(M:Series)*t∈I^p) :
    let P := I.under Poly
    let D := Localization.AtPrime P
    algebraMap Poly D M ∈ maximalIdeal D^(p-1) ∧
      ∃ u : D, algebraMap Poly D F-u^p+algebraMap Poly D M*u ∈ maximalIdeal D^p := by
  obtain ⟨H,Q,_,centers⟩ := finite_borderline_curve_centers p M F ord
  exact borderline_order_at_minimal_branch p M F ord _ I (centers I t gen linear con).1 t linear con

end ArtinSchreier
end Resolution
