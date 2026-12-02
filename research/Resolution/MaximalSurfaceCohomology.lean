import research.Resolution.RegularLocalSurfaceDomination
import research.Resolution.CofinalNormalBlowups

/-! Maximal first cohomology on normal models, the first step in Stacks
0B4P. This applies in particular to finite generically separable local
extensions of two-dimensional regular local domains. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u

variable {A : Type u} [CommRing A]

/-- An injection between modules of the same finite length is surjective. -/
theorem surjective_of_finite_length_eq {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (j : M →ₗ[A] N) (inj : Function.Injective j)
    (finite : Module.length A M ≠ ⊤) (eq : Module.length A M = Module.length A N) :
    Function.Surjective j := by
  have add := Module.length_eq_add_of_exact j j.range.mkQ inj j.range.mkQ_surjective
    (LinearMap.exact_map_mkQ_range j)
  have zero : Module.length A (N ⧸ j.range) = 0 :=
    ENat.add_right_injective_of_ne_top finite ((add.symm.trans eq.symm).trans (add_zero _).symm)
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp (Module.length_eq_zero_iff.mp zero))

/-- Bounded lengths are attained on a normal proper birational model. On
any normal proper birational refinement of that model the entire first
cohomology module is isomorphic to the original one. -/
theorem exists_maximal_model_H1 [IsDomain A] [IsIntegrallyClosed A] (bound : HasBoundedModelH1 A) :
    ∃ (N : ℕ) (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of A)), IsProper p ∧
      Scheme.BirationalOver p (𝟙 _) ∧ (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) ∧
      Module.length A (firstCohomology X A (structureModule X (baseToGlobal p))) = N ∧
      (∀ {Z : Scheme.{u}} [IsIntegral Z] (q : Z ⟶ Spec (.of A)) [IsProper q], Scheme.BirationalOver q (𝟙 _) →
        (∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) →
        Module.length A (firstCohomology Z A (structureModule Z (baseToGlobal q))) ≤ N) ∧
      ∀ {Y : Scheme.{u}} [IsIntegral Y] (r : Y ⟶ X) [IsProper r], Scheme.BirationalOver r (𝟙 _) →
        (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
        Nonempty (firstCohomology X A (structureModule X (baseToGlobal p)) ≃ₗ[A]
          firstCohomology Y A (structureModule Y (baseToGlobal (r ≫ p)))) := by
  classical
  obtain ⟨C,upper⟩ := bound
  let S := Spec (.of A)
  let P (n : ℕ) := ∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ S), IsProper p ∧
    Scheme.BirationalOver p (𝟙 _) ∧ (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) ∧
    Module.length A (firstCohomology X A (structureModule X (baseToGlobal p))) = n
  let N := Nat.findGreatest P C
  let start := 𝟙 S
  have nS : ∀ t : S, IsIntegrallyClosed (S.presheaf.stalk t) := normal_spec_stalk
  let l := Module.length A (firstCohomology S A (structureModule S (baseToGlobal start)))
  have initial : l ≤ C := upper start (.refl _) nS
  have witness : P l.toNat := ⟨S,inferInstance,start,inferInstance,.refl _,nS,
    (ENat.natCast_toNat (initial.trans_lt (WithTop.coe_lt_top _)).ne).symm⟩
  obtain ⟨X,ix,p,proper,bir,norm,value⟩ := (show P N from Nat.findGreatest_spec (ENat.toNat_le_of_le_natCast initial) witness)
  have best {Z : Scheme.{u}} [IsIntegral Z] (q : Z ⟶ S) [IsProper q] (bq : Scheme.BirationalOver q (𝟙 _))
      (nz : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) :
      Module.length A (firstCohomology Z A (structureModule Z (baseToGlobal q))) ≤ N := by
    let m := Module.length A (firstCohomology Z A (structureModule Z (baseToGlobal q)))
    have mC : m ≤ C := upper q bq nz
    have cast := ENat.natCast_toNat (mC.trans_lt (WithTop.coe_lt_top _)).ne
    have attained : P m.toNat := ⟨Z,inferInstance,q,inferInstance,bq,nz,cast.symm⟩
    have le : m.toNat ≤ N := Nat.le_findGreatest (ENat.toNat_le_of_le_natCast mC) attained
    exact cast.symm.le.trans (show (m.toNat : ℕ∞) ≤ N by exact_mod_cast le)
  refine ⟨N,X,ix,p,proper,bir,norm,value,fun {_} _ q _ bq nz => best q bq nz,?_⟩
  intro Y iy r pr br normalY
  have compbir : Scheme.BirationalOver (r ≫ p) (𝟙 S) := by
    obtain ⟨e,eq⟩ := br
    apply Scheme.BirationalOver.trans (sY := p) _ bir
    refine ⟨e,?_⟩
    simpa only [Scheme.PartialIso.IsOver,Category.comp_id,Category.assoc,Category.id_comp] using
      congrArg (fun j => j ≫ p) eq
  have comp : r.appTop.hom.comp (baseToGlobal p) = baseToGlobal (r ≫ p) := by
    unfold baseToGlobal
    rw [Scheme.Hom.comp_appTop]
    rfl
  have embed := H1_injection_of_modification r br norm (baseToGlobal p)
  rw [comp] at embed
  obtain ⟨j,hj⟩ := embed
  refine ⟨LinearEquiv.ofBijective j ⟨hj,surjective_of_finite_length_eq j hj ?_ ?_⟩⟩
  · rw [value]; exact (WithTop.coe_lt_top _).ne
  · exact le_antisymm (Module.length_le_of_injective j hj) ((best (r ≫ p) compbir normalY).trans_eq value.symm)

/-- Over an essentially finite type normal domain, the maximum can be
attained on a normal model finite and birational over an actual blowup. -/
theorem exists_maximal_finite_over_blowup (k : Type u) [Field k] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra k A] [Algebra.EssFiniteType k A] (bounded : HasBoundedModelH1 A) :
    ∃ (N : ℕ) (J : Ideal A) (_ : J ≠ ⊥) (_ : J.FG) (Y : Scheme.{u}) (_ : IsIntegral Y)
      (ν : Y ⟶ affineBlowup J), IsFinite ν ∧ Scheme.BirationalOver ν (𝟙 _) ∧
      Scheme.BirationalOver (ν ≫ affineBlowupMap J) (𝟙 _) ∧ (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) ∧
      Module.length A (firstCohomology Y A (structureModule Y (baseToGlobal (ν ≫ affineBlowupMap J)))) = N ∧
      ∀ {Z : Scheme.{u}} [IsIntegral Z] (q : Z ⟶ Spec (.of A)) [IsProper q], Scheme.BirationalOver q (𝟙 _) →
        (∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) →
        Module.length A (firstCohomology Z A (structureModule Z (baseToGlobal q))) ≤ N := by
  obtain ⟨N,X,ix,p,pp,bp,nx,lengthX,best,stable⟩ := exists_maximal_model_H1 bounded
  obtain ⟨J,ne,fg,Y,iy,ν,r,fin,pr,bν,br,bcomp,comm,ny⟩ := dominate_by_normal_finite_over_blowup k A p bp
  obtain ⟨e⟩ := stable r br ny
  have lengthY := e.length_eq.symm.trans lengthX
  rw [comm] at lengthY
  exact ⟨N,J,ne,fg,Y,iy,ν,fin,bν,bcomp,ny,lengthY,best⟩

/-- The previous finite separable transfer has an unconditional lower
bound input when the lower ring is a regular local surface. -/
theorem bounded_H1_over_regular_surface (k k' A B K L : Type u) [Field k] [Field k']
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [IsRegularLocalRing A] [IsLocalRing B]
    [IsIntegrallyClosed B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Finite A B]
    [Algebra k A] [Algebra.EssFiniteType k A] [Algebra k' B] [Algebra.EssFiniteType k' B]
    (dimA : ringKrullDim A = 2) (dimB : (maximalIdeal B).height = 2)
    [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A L] [Algebra K L]
    [IsFractionRing A K] [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] : HasBoundedModelH1 B :=
  bounded_model_H1_of_finite_separable k k' A B K L dimB (regular_local_surface_bounded_H1 dimA)

end Resolution.Lipman
