import research.Resolution.RationalEmbeddingDimensionThree
import Mathlib.Order.Irreducible

/-! The irreducible-parameter-ideal characterization of the Gorenstein
condition supplies the missing embedding-dimension bound for a rational
surface point. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-- If an irreducible ideal contains the square of the maximal ideal,
the maximal ideal needs at most one further generator modulo it. -/
theorem maximalIdeal_mod_irreducible_cyclic (Q : Ideal A) (proper : Q ≤ maximalIdeal A)
    (sq : maximalIdeal A ^ 2 ≤ Q) (irr : InfIrred Q) :
    ∃ z ∈ maximalIdeal A, maximalIdeal A = Q ⊔ Ideal.span {z} := by
  let m := maximalIdeal A
  by_cases le : m ≤ Q
  · exact ⟨0,m.zero_mem,by simpa using le_antisymm le proper⟩
  obtain ⟨z,hz,nz⟩ := SetLike.not_le_iff_exists.mp le
  let J (v : A) := Q ⊔ Ideal.span {v}
  have self (v : A) : v ∈ J v := Ideal.mem_sup_right (Ideal.mem_span_singleton_self v)
  have incl (v : A) : Q ≤ J v := le_sup_left
  refine ⟨z,hz,le_antisymm ?_ (sup_le proper ((Ideal.span_singleton_le_iff_mem _).mpr hz))⟩
  intro y hy
  by_cases mem : y ∈ Q
  · exact incl z mem
  have large : ¬ J z ⊓ J y ≤ Q := by
    intro small
    rcases irr.2 (le_antisymm small (le_inf (incl z) (incl y))) with eq | eq
    · exact nz (eq ▸ self z)
    · exact mem (eq ▸ self y)
  obtain ⟨w,hw,nw⟩ := SetLike.not_le_iff_exists.mp large
  obtain ⟨b,hb,v,hv,eq⟩ := Submodule.mem_sup.mp (show w ∈ J y from hw.2)
  obtain ⟨c,rc⟩ := Ideal.mem_span_singleton'.mp hv
  have cv : c*y = w-b := eq_sub_of_add_eq (by rw [rc,add_comm,eq])
  have unit : IsUnit c := by
    by_contra nc
    have hc : c ∈ m := nc
    have hcy : c*y ∈ Q := sq (pow_two m ▸ Ideal.mul_mem_mul hc hy)
    exact nw (eq ▸ Q.add_mem hb (rc ▸ hcy))
  apply (Ideal.unit_mul_mem_iff_mem (J z) unit).mp
  rw [cv]
  exact (J z).sub_mem hw.1 (incl z hb)

/-- For a rational surface point, irreducibility of its parameter ideals
forces embedding dimension at most three. -/
theorem embedding_dimension_le_three_of_irreducible_parameters (k : Type u) [Field k]
    [Infinite k] [Algebra k A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Algebra.EssFiniteType k A] (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A)
    (irr : ∀ a b : A, (Ideal.span {a,b}).radical = maximalIdeal A → InfIrred (Ideal.span {a,b})) :
    (maximalIdeal A).spanFinrank ≤ 3 := by
  let m := maximalIdeal A
  obtain ⟨a,b,red⟩ := exists_two_generator_rational_reduction k dim rat
  let Q : Ideal A := Ideal.span {a.val,b.val}
  have le : Q ≤ m := Ideal.span_le.mpr (by rintro x (rfl | h); exact a.property; exact Set.mem_singleton_iff.mp h ▸ b.property)
  have sq : m^2 ≤ Q := (red 1).le.trans (by simp only [pow_one]; exact (Ideal.mul_le_left : Q*m ≤ Q))
  have rad : Q.radical = m := le_antisymm
    (by simpa [m,Ideal.IsPrime.radical] using Ideal.radical_mono le)
    (fun x hx => ⟨2,sq (Ideal.pow_mem_pow hx 2)⟩)
  obtain ⟨z,_,gen⟩ := maximalIdeal_mod_irreducible_cyclic Q le sq (irr _ _ rad)
  have eq : m = Ideal.span {z,a.val,b.val} := gen.trans (by rw [Ideal.span_insert z,sup_comm])
  change m.spanFinrank ≤ 3
  rw [eq]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (((Set.finite_singleton b.val).insert a.val).insert z)).trans ?_
  exact (Set.ncard_insert_le _ _).trans (by have := Set.ncard_insert_le a.val ({b.val} : Set A); simp at this; omega)

end Resolution.Lipman

namespace Resolution
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u

/-- Rational surface points with irreducible parameter ideals admit a resolution
over an infinite perfect field of positive characteristic. -/
theorem hasResolution_of_rational_surface_irreducible_parameters (k : Type u) [Field k]
    [Infinite k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (dim : topologicalKrullDim X ≤ 2) (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (points : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) →
      let A := X.presheaf.stalk x
      Lipman.NormalModelH1Vanishes A ∧ ∀ a b : A, (Ideal.span {a,b}).radical = maximalIdeal A →
        InfIrred (Ideal.span {a,b})) : Scheme.HasResolution s := by
  let := LocallyOfFiniteType.isLocallyNoetherian s
  apply hasResolution_of_rational_surface_embedding_dimension_three k p s dim normal
  intro x sing
  let A := X.presheaf.stalk x
  obtain ⟨g,hg⟩ := exists_essFiniteType_stalk_map k s x
  let := g.toAlgebra
  have : Algebra.EssFiniteType k A := hg
  have : IsIntegrallyClosed A := normal x
  have dx := ringKrullDim_singular_stalk_of_normal_surface dim x (normal x) sing
  obtain ⟨rat,irr⟩ := points x sing
  refine ⟨rat,le_antisymm (Lipman.embedding_dimension_le_three_of_irreducible_parameters k dx rat irr) ?_⟩
  by_contra! h
  change (maximalIdeal A).spanFinrank < 3 at h
  apply sing
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [dx]
  exact_mod_cast (show (maximalIdeal A).spanFinrank ≤ 2 by omega)

end Resolution
