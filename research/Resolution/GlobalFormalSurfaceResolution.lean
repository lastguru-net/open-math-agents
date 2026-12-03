import research.Resolution.AffineSpaceResolution
import research.Resolution.FormalSurfaceDepth
import research.Resolution.FiniteSingularLocus
import research.Resolution.IsolatedPointResolution
import research.Resolution.QuadraticPointNormalModels
import research.Resolution.SplitASurface

/-! A finite-depth resolution by completed hypersurface equations yields a
proper smooth birational model of the original finite-type scheme. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Scheme.IdealSheafData
open Lipman Lipman.FormalPointChart
universe u

private theorem finite_closed_of_formal_surface_points {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (models : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → ∃ n, HasFormalSurfaceDepth n (X.presheaf.stalk x)) :
    {x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x)}.Finite ∧
      ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → IsClosed {x} := by
  let := LocallyOfFiniteType.isLocallyNoetherian s
  apply finite_closed_singular_locus k s 2
  intro x hx
  obtain ⟨_,K,_,F,⟨E⟩,_⟩ := models x hx
  exact dimension_two_of_singular_formal_surface hx F E

/-- If every singular point has a three-variable completed hypersurface
presentation with a uniform finite point-blowup depth, the variety has
a resolution in the upstream sense. -/
theorem hasResolution_of_bounded_formal_surface_depth (k : Type u) [Field k] [PerfectField k] (n : ℕ)
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (models : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → HasFormalSurfaceDepth n (X.presheaf.stalk x)) :
    Scheme.HasResolution s := by
  classical
  induction n generalizing X with
  | zero =>
    let := LocallyOfFiniteType.isLocallyNoetherian s
    obtain ⟨finite,closed⟩ := finite_closed_of_formal_surface_points s (fun x hx => ⟨0,models x hx⟩)
    apply hasResolution_of_isolated_point_blowups k s finite
    intro x hx
    obtain ⟨K,_,F,⟨E⟩,depth⟩ := models x hx
    exact ⟨closed x hx,regular_point_blowup_fibers_of_formal 0 _ K F E depth⟩
  | succ n lower =>
    generalize size : {x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x) ∧
      ¬ HasFormalSurfaceDepth n (X.presheaf.stalk x)}.ncard = N
    induction N using Nat.strong_induction_on generalizing X with
    | h N fewer =>
      let := LocallyOfFiniteType.isLocallyNoetherian s
      let hard : Set X := {x | ¬ IsRegularLocalRing (X.presheaf.stalk x) ∧ ¬ HasFormalSurfaceDepth n (X.presheaf.stalk x)}
      by_cases empty : hard = ∅
      · apply lower s
        intro x hx
        by_contra fail
        have mem : x ∈ hard := ⟨hx,fail⟩
        rw [empty] at mem
        exact mem
      obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
      obtain ⟨finite,closed⟩ := finite_closed_of_formal_surface_points s (fun y hy => ⟨n+1,models y hy⟩)
      have fin : hard.Finite := finite.subset (fun _ h => h.1)
      let I := vanishingIdeal (⟨{x},closed x hx.1⟩ : Closeds X)
      let p := blowUpπ I
      have off (z : blowUp I) : p z ≠ x ↔ p z ∈ (I.support.compl : Set X) := by
        rw [Closeds.coe_compl,coe_support_vanishingIdeal]
        rfl
      have dense : Dense (I.support.compl : Set X) := by
        apply IsOpen.dense I.support.compl.isOpen
        refine ⟨genericPoint X,?_⟩
        rw [Closeds.coe_compl,coe_support_vanishingIdeal]
        rintro (rfl : genericPoint X = x)
        apply hx.1
        change IsRegularLocalRing X.functionField
        infer_instance
      obtain ⟨integ,bir⟩ := integral_blowup_of_dense_complement I dense
      have prop := blowUp.isProper_π I
      have child (z : blowUp I) (atCenter : p z = x) (hz : ¬ IsRegularLocalRing ((blowUp I).presheaf.stalk z)) :
          HasFormalSurfaceDepth n ((blowUp I).presheaf.stalk z) :=
        child_formal_surface_depth x (closed x hx.1) (models x hx.1) z atCenter hz
      have transport (z : blowUp I) (away : p z ≠ x) :
          Nonempty (X.presheaf.stalk (p z) ≃+* (blowUp I).presheaf.stalk z) := by
        have := stalkMap_isIso_off_blowup_center I z ((off z).mp away)
        exact ⟨(asIso (p.stalkMap z)).commRingCatIsoToRingEquiv⟩
      let hard' : Set (blowUp I) := {z | ¬ IsRegularLocalRing ((blowUp I).presheaf.stalk z) ∧
        ¬ HasFormalSurfaceDepth n ((blowUp I).presheaf.stalk z)}
      have away (z) (hz : z ∈ hard') : p z ≠ x := fun atCenter => hz.2 (child z atCenter hz.1)
      have inj : Set.InjOn p hard' := (injective_off_blowup_center I).mono (fun z hz => (off z).mp (away z hz))
      have sub : p '' hard' ⊆ hard \ {x} := by
        rintro _ ⟨z,hz,rfl⟩
        obtain ⟨E⟩ := transport z (away z hz)
        exact ⟨⟨fun reg => hz.1 (IsRegularLocalRing.of_ringEquiv E),fun h => hz.2 (h.of_equiv E.symm)⟩,away z hz⟩
      have lt : hard'.ncard < N := by
        rw [← size,← inj.ncard_image]
        exact (Set.ncard_le_ncard sub fin.sdiff).trans_lt (Set.ncard_sdiff_singleton_lt_of_mem hx fin)
      apply hasResolution_after_proper_birational s p bir
      apply fewer hard'.ncard lt (p ≫ s) _ rfl
      intro z hz
      by_cases atCenter : p z = x
      · exact (child z atCenter hz).mono (Nat.le_succ n)
      · obtain ⟨E⟩ := transport z atCenter
        exact (models _ (fun reg => hz (IsRegularLocalRing.of_ringEquiv E))).of_equiv E.symm

private theorem finite_uniform_bound {α : Type*} {B : Set α} (finite : B.Finite)
    (f : ∀ x ∈ B, ℕ) : ∃ N : ℕ, ∀ x (hx : x ∈ B), f x hx ≤ N := by
  classical
  let : Fintype B := finite.fintype
  let g (b : B) := f b.val b.property
  exact ⟨Finset.univ.sup g, fun x hx => Finset.le_sup (f := g) (Finset.mem_univ (⟨x,hx⟩ : B))⟩

/-- Finite depth may be given separately at each singularity. Their completed
hypersurface presentations imply that there are only finitely many of them. -/
theorem hasResolution_of_formal_surface_depth (k : Type u) [Field k] [PerfectField k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (models : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → ∃ n, HasFormalSurfaceDepth n (X.presheaf.stalk x)) :
    Scheme.HasResolution s := by
  obtain ⟨fin,_⟩ := finite_closed_of_formal_surface_points s models
  obtain ⟨N,le⟩ := finite_uniform_bound fin (fun x hx => (models x hx).choose)
  apply hasResolution_of_bounded_formal_surface_depth k N s
  intro x hx
  exact (models x hx).choose_spec.mono (le x hx)

/-- A finite-type integral variety has a resolution if its singular completions
are surface double points in a family of normal equations stable under
completed local isomorphisms and passage to singular blowup fibers. -/
theorem hasResolution_of_normal_quadratic_models
    (models : ∀ (K : Type u) [Field K], Set (Series K))
    (normal : ∀ (K : Type u) [Field K] [PerfectField K], ∀ F ∈ models K,
      IsDomain (Surface K F) ∧ IsIntegrallyClosed (Surface K F))
    (invariant : ∀ (K : Type u) [Field K] [PerfectField K], ∀ F ∈ models K, ∀ G : Series K,
      Nonempty (Surface K F ≃+* Surface K G) → G ∈ models K)
    (closed : ∀ (K : Type u) [Field K] [PerfectField K], ∀ F ∈ models K, ∀ p, SingularOnFiber K F p →
      let L := (affineBlowUp (surfaceCenterIdeal K F)).presheaf.stalk p
      ∀ (K' : Type u) [Field K'] [PerfectField K'] (G : Series K'),
        Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* Surface K' G) → G ∈ models K')
    (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (cover : ∀ (x : X), ¬ IsRegularLocalRing (X.presheaf.stalk x) →
      let A := X.presheaf.stalk x
      ∃ (K : Type u) (_ : Field K) (_ : PerfectField K) (F : Series K) (q : TernaryConicCoefficients K),
        Nonempty (AdicCompletion (maximalIdeal A) A ≃+* Surface K F) ∧ F ∈ models K ∧
        MvPowerSeries.truncTotal 3 F = q.equation ∧ planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) :
    Scheme.HasResolution s := by
  apply hasResolution_of_formal_surface_depth k s
  intro x hx
  obtain ⟨K,_,_,F,q,E,model,tangent,nz⟩ := cover x hx
  obtain ⟨n,depth⟩ := regular_fibers_of_normal_quadratic_models models normal closed K F
    (invariant K F model) q tangent nz
  exact ⟨n,K,inferInstance,F,E,depth⟩

/-- Finite-type integral varieties over perfect fields admit a resolution when
all singular completions have split equations yz = xⁿ for n ≥ 2. The exponents
and perfect coefficient fields can vary with the point. -/
theorem hasResolution_of_split_A_points (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (models : ∀ (x : X), ¬ IsRegularLocalRing (X.presheaf.stalk x) →
      let A := X.presheaf.stalk x
      ∃ (K : Type u) (_ : Field K) (_ : PerfectField K) (n : ℕ),
        Nonempty (AdicCompletion (maximalIdeal A) A ≃+* Surface K (splitAEquation K (n+2)))) :
    Scheme.HasResolution s := by
  apply hasResolution_of_formal_surface_depth k s
  intro x hx
  obtain ⟨K,_,_,n,E⟩ := models x hx
  exact ⟨n/2,K,inferInstance,splitAEquation K (n+2),E,regular_formal_fibers_split_A K n⟩

/-- The cylinder over a surface with split type A singularities admits a
resolution, including when its singular locus consists of whole lines. -/
theorem hasResolution_affineLine_of_split_A_points (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (models : ∀ (x : X), ¬ IsRegularLocalRing (X.presheaf.stalk x) →
      let A := X.presheaf.stalk x
      ∃ (K : Type u) (_ : Field K) (_ : PerfectField K) (n : ℕ),
        Nonempty (AdicCompletion (maximalIdeal A) A ≃+* Surface K (splitAEquation K (n+2)))) :
    Scheme.HasResolution ((𝔸(ULift.{u} (Fin 1); X) ↘ X) ≫ s) :=
  hasResolution_affineSpace _ s (hasResolution_of_split_A_points k s models)

end Resolution
