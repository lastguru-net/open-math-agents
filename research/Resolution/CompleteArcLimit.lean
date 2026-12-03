import research.Resolution.ArcLimitRing
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-! A sequence of local blowups with a persistent exceptional parameter and fixed residue
field on a complete local base determines a nonsingular arc (Stacks 54.10.1). -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
universe u v
variable {A : Type u} [CommRing A] [IsLocalRing A]
    {D : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] {k : Type v} [Field k]

/-- Lifting the residue field and the uniformizer of a DVR from a complete local ring
makes the map surjective and its target complete. -/
theorem complete_arc_surjective [IsPrecomplete (maximalIdeal A) A] (f : A →+* D)
    (s : D →+* k) (sur : Function.Surjective s) (res : Function.Surjective (s.comp f))
    {t : A} (ht : t ∈ maximalIdeal A) (uniformizer : Irreducible (f t)) :
    Function.Surjective f ∧ IsAdicComplete (maximalIdeal D) D := by
  let I := maximalIdeal A
  have ks := ker_eq_maximalIdeal s sur
  have kr := ker_eq_maximalIdeal (s.comp f) res
  have image : I.map f = maximalIdeal D := by
    refine le_antisymm ?_ ?_
    · apply Ideal.map_le_iff_le_comap.mpr
      rw [← ks, RingHom.comap_ker, kr]
    · rw [uniformizer.maximalIdeal_eq]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem f ht)
  let q := Ideal.Quotient.mk (I.map f)
  have covers : Function.Surjective (q.comp f) := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, ha⟩ := res (s b)
    refine ⟨a, Ideal.Quotient.eq.mpr ?_⟩
    rw [image, ← ks]
    change s (f a - b) = 0
    rw [map_sub, show s (f a) = s b from ha, sub_self]
  have : IsHausdorff (I.map f) D := image ▸ inferInstanceAs (IsHausdorff (maximalIdeal D) D)
  have all := surjective_of_mk_map_comp_surjective f covers
  refine ⟨all, ?_⟩
  let := f.toAlgebra
  let g := (Algebra.ofId A D).toLinearMap
  have mapped : Function.Surjective (AdicCompletion.map I g) := AdicCompletion.map_surjective I all
  have pre : IsPrecomplete I D := by
    apply AdicCompletion.of_surjective_iff.mp
    intro y
    obtain ⟨x, hx⟩ := mapped y
    obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective I A x
    exact ⟨g a, (AdicCompletion.map_of I g a).symm.trans hx⟩
  have target : IsPrecomplete (I.map (algebraMap A D)) D := IsPrecomplete.map_algebraMap_iff.mpr pre
  change IsPrecomplete (I.map f) D at target
  rw [image] at target
  exact { toIsHausdorff := inferInstance, toIsPrecomplete := target }

variable (B : ℕ → Type u) [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)] [∀ i, IsLocalRing (B i)]
    (F : ∀ i j, i ≤ j → B i →+* B j) [DirectedSystem B (F · · ·)]
    (ρ : ∀ i, B i →+* k) (t : ∀ i, B i)

/-- The DVR of the arc is complete, the maps from every stage are surjective,
they induce the given residue maps, and the same parameter stays a uniformizer. -/
theorem complete_arc_from_blowup_sequence [IsPrecomplete (maximalIdeal (B 0)) (B 0)]
    (inj : ∀ i j h, Function.Injective (F i j h))
    (onto : ∀ i, Function.Surjective (ρ i)) (compat : ∀ i j h x, ρ j (F i j h x) = ρ i x)
    (param : ∀ i j h, F i j h (t i) = t j) (nonzero : t 0 ≠ 0) (center : t 0 ∈ maximalIdeal (B 0))
    (exceptional : ∀ i, (maximalIdeal (B i)).map (F i (i+1) (Nat.le_succ i)) ≤
      Ideal.span {t (i+1)}) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : IsAdicComplete (maximalIdeal R) R) (d : ∀ i, B i →+* R) (s : R →+* k),
      (∀ i j h, (d j).comp (F i j h) = d i) ∧ (∀ i, s.comp (d i) = ρ i) ∧
      (∀ i, Function.Surjective (d i)) ∧ (∀ i, Irreducible (d i (t i))) := by
  obtain ⟨R, ringR, dom, dvr, d, s, comp, rs, ss, irr⟩ :=
    arc_limit_dvr B F ρ t inj onto compat param nonzero center exceptional
  have base : Function.Surjective (s.comp (d 0)) := rs 0 ▸ onto 0
  obtain ⟨sur, complete⟩ := complete_arc_surjective (d 0) s ss base center (irr 0)
  refine ⟨R, ringR, dom, dvr, complete, d, s, comp, rs, ?_, irr⟩
  intro i x
  obtain ⟨a,rfl⟩ := sur x
  exact ⟨F 0 i (Nat.zero_le i) a, DFunLike.congr_fun (comp 0 i (Nat.zero_le i)) a⟩

end Resolution.Lipman
