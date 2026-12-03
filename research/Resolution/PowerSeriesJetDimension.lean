import research.Resolution.PowerSeriesParameterIdeal
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms

/-! The dimension of a truncated three-variable formal power series ring.
The coordinates on the quotient by the n-th power of the maximal ideal
are the coefficients of monomials of total degree less than n. -/

noncomputable section
namespace Resolution.Lipman
open MvPowerSeries IsLocalRing
universe u

private def jetExponents (n : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (Finset.range n).biUnion fun i => (Finset.univ : Finset (Fin 3)).finsuppAntidiag i

private theorem mem_jetExponents (d : Fin 3 →₀ ℕ) (n : ℕ) :
    d ∈ jetExponents n ↔ d.degree < n := by
  simp [jetExponents,Finsupp.degree_eq_sum]

private theorem card_jetExponents (n : ℕ) : (jetExponents n).card = (n+2).choose 3 := by
  classical
  rw [jetExponents,Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose,Finset.card_univ,Fintype.card_fin]
    cases n with
    | zero => decide
    | succ m => exact Nat.sum_range_multichoose m 3
  · intro i _ j _ ij
    apply Finset.disjoint_left.mpr
    intro d hi hj
    exact ij ((Finset.mem_finsuppAntidiag.mp hi).1.symm.trans (Finset.mem_finsuppAntidiag.mp hj).1)

variable (k : Type u) [Field k]
private abbrev S := MvPowerSeries (Fin 3) k

private def jetCoordinates (n : ℕ) :
    (S k ⧸ (maximalIdeal (S k))^n) ≃ₗ[k] (jetExponents n → k) := by
  classical
  let L : S k →ₗ[k] (jetExponents n → k) := LinearMap.pi fun d => coeff d.val
  have sur : Function.Surjective L := by
    intro v
    refine ⟨fun d => if h : d ∈ jetExponents n then v ⟨d,h⟩ else 0,?_⟩
    ext d
    change (if h : d.val ∈ jetExponents n then v ⟨_,h⟩ else 0) = v d
    simp [d.property]
  have ker : ((maximalIdeal (S k))^n).restrictScalars k = LinearMap.ker L := by
    ext f
    change f ∈ (maximalIdeal (S k))^n ↔ L f = 0
    rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order]
    constructor
    · intro h
      funext d
      exact coeff_of_lt_order (lt_of_lt_of_le
        (by exact_mod_cast (mem_jetExponents d.val n).mp d.property) h)
    · intro h
      apply le_order
      intro d hd
      exact congrFun h ⟨d,(mem_jetExponents d n).mpr (by exact_mod_cast hd)⟩
  exact (Submodule.quotEquivOfEq _ _ ker).trans (L.quotKerEquivOfSurjective sur)

theorem powerSeriesJets_finite (n : ℕ) : Module.Finite k (S k ⧸ (maximalIdeal (S k))^n) :=
  Module.Finite.equiv (jetCoordinates k n).symm

/-- The number of independent coefficients through degree strictly less than n. -/
theorem finrank_powerSeriesJets (n : ℕ) :
    Module.finrank k (S k ⧸ (maximalIdeal (S k))^n) = (n+2).choose 3 := by
  rw [(jetCoordinates k n).finrank_eq,Module.finrank_pi]
  simpa using card_jetExponents n

end Resolution.Lipman
