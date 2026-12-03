import research.Resolution.ClosedSupportColength
import research.Resolution.ExtendStalkIdeal
import research.Resolution.IsolatedPointResolution
import research.Resolution.NormalSingularLocus

/-! Local primary ideals resolving isolated singularities can be realized
simultaneously by a single global blowup. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Scheme.IdealSheafData
open Lipman
universe u

private theorem extended_primary_support {X : Scheme.{u}} [IsLocallyNoetherian X]
    (x : X) (closed : IsClosed {x}) (J : Ideal (X.presheaf.stalk x))
    (rad : J.radical = maximalIdeal (X.presheaf.stalk x)) :
    (((specIdealSheaf J).map (X.fromSpecStalk x)).support : Set X) = {x} := by
  rw [support_map,Closeds.coe_closure,specIdealSheaf_support,← PrimeSpectrum.zeroLocus_radical,
    rad,PrimeSpectrum.zeroLocus_eq_singleton]
  let y : Spec (X.presheaf.stalk x) := closedPoint (X.presheaf.stalk x)
  change closure (X.fromSpecStalk x '' {y}) = {x}
  rw [Set.image_singleton,show X.fromSpecStalk x y = x from Scheme.fromSpecStalk_closedPoint,closed.closure_eq]

/-- A finite collection of primary ideals in the stalks of distinct closed
points extends to one ideal sheaf that is the unit ideal everywhere else. -/
theorem extend_finite_primary_ideals {X : Scheme.{u}} [IsLocallyNoetherian X]
    (B : Set X) (finite : B.Finite) (closed : ∀ b : B, IsClosed {b.val})
    (J : ∀ b : B, Ideal (X.presheaf.stalk b.val))
    (rad : ∀ b, (J b).radical = maximalIdeal (X.presheaf.stalk b.val)) :
    ∃ I : X.IdealSheafData, (∀ b, I.stalkIdeal b.val = J b) ∧ (I.support : Set X) ⊆ B := by
  classical
  let : Fintype B := finite.fintype
  let K (b : B) := (specIdealSheaf (J b)).map (X.fromSpecStalk b.val)
  have supK (b : B) : ((K b).support : Set X) = {b.val} := extended_primary_support b.val (closed b) _ (rad b)
  have aux (T : Finset B) : ∃ I : X.IdealSheafData, (∀ b ∈ T, I.stalkIdeal b.val = J b) ∧
      ∀ x ∈ I.support, ∃ b ∈ T, b.val = x := by
    induction T using Finset.induction_on with
    | empty => exact ⟨⊤,by simp,fun _ h => False.elim h⟩
    | @insert b T fresh ih =>
      obtain ⟨I,values,supp⟩ := ih
      refine ⟨K b * I, ?_, ?_⟩
      · intro c hc
        rw [stalkIdeal_mul]
        rcases Finset.mem_insert.mp hc with rfl | hc
        · have outside : c.val ∉ I.support := by
            intro mem
            obtain ⟨a,ha,eq⟩ := supp _ mem
            exact fresh (Subtype.ext eq ▸ ha)
          rw [stalkIdeal_eq_top_of_notMem_support I outside,Ideal.mul_top]
          exact stalkIdeal_map_fromSpecStalk _ _
        · have outside : c.val ∉ (K b).support := by
            change c.val ∉ ((K b).support : Set X)
            rw [supK]
            exact fun eq => fresh (Subtype.ext eq ▸ hc)
          rw [stalkIdeal_eq_top_of_notMem_support _ outside,Ideal.top_mul,values c hc]
      · intro x hx
        change x ∈ ((K b * I).support : Set X) at hx
        rw [support_mul,Closeds.coe_sup,supK] at hx
        rcases hx with hx | hx
        · exact ⟨b,Finset.mem_insert_self _ _,hx.symm⟩
        · obtain ⟨c,hc,e⟩ := supp x hx
          exact ⟨c,Finset.mem_insert_of_mem hc,e⟩
  obtain ⟨I,vals,supp⟩ := aux Finset.univ
  refine ⟨I,fun b => vals b (Finset.mem_univ _),?_⟩
  intro x hx
  obtain ⟨b,_,rfl⟩ := supp x hx
  exact b.property

/-- At every isolated singularity choose a primary ideal whose local blowup
is regular over its closed point. One proper birational blowup of the whole
variety then gives a smooth resolution. -/
theorem hasResolution_of_isolated_primary_blowups (k : Type u) [Field k] [PerfectField k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s]
    (finite : {x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x)}.Finite)
    (models : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → IsClosed {x} ∧
      ∃ J : Ideal (X.presheaf.stalk x), J.radical = maximalIdeal (X.presheaf.stalk x) ∧
        ∀ w : affineBlowUp J, affineBlowUp.π J w = closedPoint (X.presheaf.stalk x) →
          IsRegularLocalRing ((affineBlowUp J).presheaf.stalk w)) : Scheme.HasResolution s := by
  classical
  let := LocallyOfFiniteType.isLocallyNoetherian s
  let B : Set X := {x | ¬ IsRegularLocalRing (X.presheaf.stalk x)}
  let J (b : B) := (models b.val b.property).2.choose
  obtain ⟨I,vals,supp⟩ := extend_finite_primary_ideals B finite
    (fun b => (models b.val b.property).1) J (fun b => (models b.val b.property).2.choose_spec.1)
  let p := blowUpπ I
  have dense : Dense (I.support.compl : Set X) := by
    apply IsOpen.dense I.support.compl.isOpen
    refine ⟨genericPoint X,?_⟩
    change genericPoint X ∉ I.support
    exact fun mem => (supp mem) (inferInstanceAs (IsRegularLocalRing X.functionField))
  obtain ⟨integ,bir⟩ := integral_blowup_of_dense_complement I dense
  have proper := blowUp.isProper_π I
  have reg : IsRegular (blowUp I) := by
    constructor
    intro z
    let x := p z
    by_cases singular : x ∈ B
    · let b : B := ⟨x,singular⟩
      obtain ⟨φ,H⟩ := exists_isPullback_fromSpecStalk I x
      obtain ⟨w,hw,hc⟩ := Scheme.exists_preimage_of_isPullback H z (closedPoint (X.presheaf.stalk x))
        (Scheme.fromSpecStalk_closedPoint (x := x)).symm
      have allRegular : ∀ y : affineBlowUp (I.stalkIdeal x), affineBlowUp.π _ y = closedPoint (X.presheaf.stalk x) →
            IsRegularLocalRing ((affineBlowUp (I.stalkIdeal x)).presheaf.stalk y) := by
        rw [show I.stalkIdeal x = J b from vals b]
        exact (models x singular).2.choose_spec.2
      have := allRegular w hc
      have := isIso_stalkMap_of_isPullback_fromSpecStalk H w
      exact hw ▸ IsRegularLocalRing.of_ringEquiv (asIso (φ.stalkMap w)).commRingCatIsoToRingEquiv.symm
    · have off : p z ∈ (I.support.compl : Set X) := fun h => singular (supp h)
      have := stalkMap_isIso_off_blowup_center I z off
      have : IsRegularLocalRing (X.presheaf.stalk (p z)) := Classical.byContradiction singular
      exact IsRegularLocalRing.of_ringEquiv (asIso (p.stalkMap z)).commRingCatIsoToRingEquiv
  exact ⟨blowUp I,p,integ,proper,(Scheme.smooth_iff_isRegular (p ≫ s)).mpr reg,bir⟩

/-- For a normal surface of finite type over a perfect field it suffices to
resolve the individual singular local rings by primary-ideal blowups.
Finiteness and closedness of those points follow from normality. -/
theorem hasResolution_of_normal_surface_primary_models (k : Type u) [Field k] [PerfectField k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (dim : topologicalKrullDim X ≤ 2)
    (models : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) →
      ∃ J : Ideal (X.presheaf.stalk x), J.radical = maximalIdeal (X.presheaf.stalk x) ∧
        ∀ w : affineBlowUp J, affineBlowUp.π J w = closedPoint (X.presheaf.stalk x) →
          IsRegularLocalRing ((affineBlowUp J).presheaf.stalk w)) : Scheme.HasResolution s := by
  obtain ⟨finite,closed⟩ := finite_closed_singular_locus_of_normal_surface k s normal dim
  exact hasResolution_of_isolated_primary_blowups k s finite (fun x hx => ⟨closed x hx,models x hx⟩)

end Resolution
