import research.Resolution.MixedCoverContactSurface
import Hironaka.Algebra.Derivative.Extension

/-! Polynomial differential contact equations vanish along every formal
center where the marked coefficient has the prescribed order. -/
noncomputable section
namespace Resolution.ContactSurface
open MvPowerSeries
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => MvPowerSeries (Fin 3) k

private theorem extend_polynomial_derivation (D : Derivation k A A) :
    ∃ E : Derivation k S S, ∀ f : A, E (algebraMap A S f)=algebraMap A S (D f) := by
  let φ := algebraMap A S
  let part (i : Fin 3) := φ (D (MvPolynomial.X i)) • pderiv k i
  let E := part 0+part 1+part 2
  have axis (i : Fin 3) : E (X i)=φ (D (MvPolynomial.X i)) := by
    fin_cases i <;> simp [E,part,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]
  refine ⟨E,fun f => ?_⟩
  change E (φ f)=φ (D f)
  induction f using MvPolynomial.induction_on with
  | C c =>
    change E (algebraMap A S (algebraMap k A c))=φ (D (algebraMap k A c))
    rw [← IsScalarTower.algebraMap_apply,E.map_algebraMap,D.map_algebraMap,map_zero]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f i hf =>
    have xi : φ (MvPolynomial.X i)=X i := MvPolynomial.coe_X i
    rw [map_mul,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      map_add,map_mul,map_mul,hf,xi,axis]

/-- Every equation obtained using at most m-1 derivatives of g is in
the ideal of any formal curve along which g belongs to the m-th power. -/
theorem polynomial_contact_in_formal_center (m : ℕ) (pos : m≠0) (g H : A) (J : Ideal S)
    (along : (g:S)∈J^m) (contact : H∈Ideal.derivativeIter k (m-1) (Ideal.span {g})) : (H:S)∈J := by
  let φ := algebraMap A S
  let I := Ideal.span {g}
  have bound (n : ℕ) : (Ideal.derivativeIter k n I).map φ≤Ideal.derivativeIter k n (I.map φ) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Ideal.derivativeIter_succ,Ideal.derivativeIter_succ]
      exact (Ideal.map_derivative_le_of_forall_exists_extension extend_polynomial_derivation _).trans (Ideal.derivative_mono ih)
  have gen : I.map φ≤J^(1+(m-1)) := by
    rw [show 1+(m-1)=m by omega,Ideal.map_span,Set.image_singleton]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr along)
  have mem : φ H∈J^1 := Ideal.derivativeIter_le_pow (k := k) gen (bound _ (Ideal.mem_map_of_mem φ contact))
  rwa [pow_one] at mem

end Resolution.ContactSurface
