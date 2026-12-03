import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A finite collection of distinct closed points on the affine line
where a polynomial vanishes has total residue degree bounded by its degree. -/

noncomputable section
namespace Resolution.Lipman
open scoped BigOperators

theorem sum_residue_degrees_le_natDegree {k ι : Type*} [Field k] [Fintype ι]
    (K : ι → Type*) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
    (f : ∀ i, Polynomial k →ₐ[k] K i) (sur : ∀ i, Function.Surjective (f i))
    (distinct : Function.Injective fun i => RingHom.ker (f i).toRingHom)
    (h : Polynomial k) (nh : h ≠ 0) (vanish : ∀ i, f i h = 0) :
    ∑ i, Module.finrank k (K i) ≤ h.natDegree := by
  classical
  let I (i : ι) := RingHom.ker (f i).toRingHom
  let max (i : ι) : (I i).IsMaximal := RingHom.ker_isMaximal_of_surjective (f i) (sur i)
  have cop : Pairwise fun i j => IsCoprime (I i) (I j) :=
    fun i j ne => Ideal.isCoprime_of_isMaximal (distinct.ne ne)
  let e (i : ι) := (f i).toRingHom.quotientKerEquivOfSurjective (sur i)
  let J := Ideal.span {h}
  let g := Ideal.Quotient.liftₐ J (AlgHom.pi f) (by
    intro b hb
    exact (Ideal.span_singleton_le_iff_mem (RingHom.ker (AlgHom.pi f).toRingHom)).mpr (funext vanish) hb)
  have onto : Function.Surjective g := by
    intro y
    obtain ⟨b,hb⟩ := Ideal.pi_quotient_surjective cop (fun i => (e i).symm (y i))
    refine ⟨Ideal.Quotient.mk J b,funext fun i => ?_⟩
    exact (congrArg (e i) (hb i)).trans ((e i).apply_symm_apply _)
  let : Module.Finite k (Polynomial k ⧸ J) := (AdjoinRoot.powerBasis nh).finite
  let : Module.Finite k (∀ i, K i) := Module.Finite.of_surjective g.toLinearMap onto
  let finite (i : ι) : Module.Finite k (K i) := Module.Finite.of_surjective
    (LinearMap.proj i : (∀ i, K i) →ₗ[k] K i) (Function.surjective_eval i)
  rw [← Module.finrank_pi_fintype k]
  exact (LinearMap.finrank_le_finrank_of_surjective (f := g.toLinearMap) onto).trans_eq finrank_quotient_span_eq_natDegree

/-- The same bound for any family, without assuming that there are only
finitely many points. It gives finiteness and bounds their number as well. -/
theorem finite_polynomial_residue_family {k ι : Type*} [Field k]
    (K : ι → Type*) [∀ i, Field (K i)] [∀ i, Algebra k (K i)] [∀ i, FiniteDimensional k (K i)]
    (f : ∀ i, Polynomial k →ₐ[k] K i) (sur : ∀ i, Function.Surjective (f i))
    (distinct : Function.Injective fun i => RingHom.ker (f i).toRingHom)
    (h : Polynomial k) (nh : h ≠ 0) (vanish : ∀ i, f i h = 0) :
    ∃ _ : Fintype ι, Fintype.card ι ≤ h.natDegree ∧
      ∑ i, Module.finrank k (K i) ≤ h.natDegree := by
  classical
  have count {n : ℕ} (e : Fin n ↪ ι) : n ≤ h.natDegree := by
    have H := sum_residue_degrees_le_natDegree (fun i => K (e i))
      (fun i => f (e i)) (fun i => sur (e i)) (distinct.comp e.injective) h nh (fun i => vanish (e i))
    have less : ∑ _ : Fin n, 1 ≤ ∑ i : Fin n, Module.finrank k (K (e i)) :=
      Finset.sum_le_sum fun i _ => Module.finrank_pos
    simpa using less.trans H
  have finite : Finite ι := by
    apply Finite.of_not_infinite
    intro infinite
    let e : Fin (h.natDegree+1) ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
    exact (Nat.not_succ_le_self _) (count e)
  let := Fintype.ofFinite ι
  exact ⟨inferInstance,count (Fintype.equivFin ι).symm.toEmbedding,
    sum_residue_degrees_le_natDegree K f sur distinct h nh vanish⟩

/-- Degree of a specified field map, with scalar multiplication induced by
that map. -/
def residueMapDegree {k K : Type*} [Field k] [Field K] (φ : k →+* K) : ℕ :=
  letI := φ.toAlgebra.toModule
  Module.finrank k K

/-- Ring-map formulation of the residue-degree bound. -/
theorem finite_polynomial_residue_maps {k ι : Type*} [Field k]
    (K : ι → Type*) [∀ i, Field (K i)] (φ : ∀ i, k →+* K i) (fin : ∀ i, (φ i).Finite)
    (f : ∀ i, Polynomial k →+* K i) (constants : ∀ i a, f i (Polynomial.C a) = φ i a)
    (sur : ∀ i, Function.Surjective (f i)) (distinct : Function.Injective fun i => RingHom.ker (f i))
    (h : Polynomial k) (nh : h ≠ 0) (vanish : ∀ i, f i h = 0) :
    ∃ _ : Fintype ι, Fintype.card ι ≤ h.natDegree ∧
      ∑ i, residueMapDegree (φ i) ≤ h.natDegree := by
  let alg (i : ι) : Algebra k (K i) := (φ i).toAlgebra
  let dim (i : ι) : FiniteDimensional k (K i) := fin i
  let g (i : ι) : Polynomial k →ₐ[k] K i := { f i with commutes' := constants i }
  exact finite_polynomial_residue_family K g sur distinct h nh vanish

end Resolution.Lipman
