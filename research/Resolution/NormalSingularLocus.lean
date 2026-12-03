import research.Resolution.FiniteSingularLocus

/-! The singular locus of a normal variety over a perfect field has codimension
at least two. In particular a normal surface has isolated singularities and a
normal threefold has singular locus of dimension at most one. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory Order TopologicalSpace Topology
universe u

attribute [local instance] specializationOrder

private theorem two_le_coheight_of_normal_singular {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsIntegral X] (x : X) (normal : IsIntegrallyClosed (X.presheaf.stalk x))
    (singular : ¬ IsRegularLocalRing (X.presheaf.stalk x)) : 2 ≤ coheight x := by
  cases h : coheight x with
  | top => exact le_top
  | coe n =>
    suffices 2 ≤ n by exact_mod_cast this
    by_contra small
    apply singular
    let A := X.presheaf.stalk x
    have d : ringKrullDim A ≤ 1 := by
      rw [ringKrullDim_stalk_eq_coheight, h]
      exact_mod_cast (show n ≤ 1 by omega)
    let : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr d
    let : Ring.DimensionLEOne A := ⟨fun hne hp => hp.isMaximal_of_ne_bot hne⟩
    let : IsDedekindDomain A := {}
    exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing A

/-- The singular stalks on a normal integral scheme of dimension at
most two have local dimension exactly two. -/
theorem ringKrullDim_singular_stalk_of_normal_surface {X : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral X]
    (dim : topologicalKrullDim X ≤ 2) (x : X) (normal : IsIntegrallyClosed (X.presheaf.stalk x))
    (singular : ¬ IsRegularLocalRing (X.presheaf.stalk x)) : ringKrullDim (X.presheaf.stalk x) = 2 := by
  rw [ringKrullDim_stalk_eq_coheight]
  apply le_antisymm
  · calc (coheight x : WithBot ℕ∞)
        = (coheight ((irreducibleSetEquivPoints (α := X)).symm x) : WithBot ℕ∞) := by rw [coheight_orderIso]
      _ ≤ topologicalKrullDim X := coheight_le_krullDim _
      _ ≤ 2 := dim
  · exact WithBot.coe_le_coe.mpr (two_le_coheight_of_normal_singular x normal singular)

/-- A normal integral surface of finite type over a perfect field has only
finitely many singular points, all closed. -/
theorem finite_closed_singular_locus_of_normal_surface (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsIntegral X]
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (dim : topologicalKrullDim X ≤ 2) :
    {x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x)}.Finite ∧
      ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → IsClosed {x} := by
  let := LocallyOfFiniteType.isLocallyNoetherian s
  apply finite_closed_singular_locus k s 2
  intro x singular
  exact ringKrullDim_singular_stalk_of_normal_surface dim x (normal x) singular

/-- In an integral normal variety of dimension at most d + 2 over a perfect
field, the singular locus has topological dimension at most d. -/
theorem singular_locus_dim_of_normal (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsIntegral X]
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (d : ℕ)
    (dim : topologicalKrullDim X ≤ (d : WithBot ℕ∞) + 2) :
    topologicalKrullDim {x : X // ¬ IsRegularLocalRing (X.presheaf.stalk x)} ≤ d := by
  let := LocallyOfFiniteType.isLocallyNoetherian s
  let Z := {x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x)}
  have closed : IsClosed Z := by
    have eq : Z = (s.smoothLocus : Set X)ᶜ := by
      ext x
      exact not_congr (Scheme.mem_smoothLocus_iff_isRegularAt s x).symm
    rw [eq]
    exact s.smoothLocus.isOpen.isClosed_compl
  have := closed.isClosedEmbedding_subtypeVal.quasiSober
  let : Preorder Z := (specializationOrder Z).toPreorder
  change krullDim (IrreducibleCloseds Z) ≤ d
  rw [krullDim_eq_of_orderIso (β := Z) (irreducibleSetEquivPoints (α := Z)), krullDim_eq_iSup_height]
  apply iSup_le
  intro z
  have mono : StrictMono (Subtype.val : Z → X) := by
    intro a b h
    exact lt_of_le_of_ne ((show (b : Z) ⤳ a from h.le).map continuous_subtype_val)
      (fun e => h.ne (Subtype.ext e))
  have small := height_le_height_apply_of_strictMono _ mono z
  have two := two_le_coheight_of_normal_singular z.val (normal z.val) z.property
  have ambient : krullDim X ≤ (d : WithBot ℕ∞) + 2 := by
    rwa [← krullDim_eq_of_orderIso (α := IrreducibleCloseds X) (β := X) (irreducibleSetEquivPoints (α := X))]
  rw [krullDim_eq_iSup_height_add_coheight_of_nonempty] at ambient
  have sum : height z.val + coheight z.val ≤ (d : ℕ∞) + 2 :=
    (le_iSup (fun x : X => height x + coheight x) z.val).trans (WithBot.coe_le_coe.mp ambient)
  exact WithBot.coe_le_coe.mpr ((WithTop.add_le_add_iff_right (by decide : (2 : ℕ∞) ≠ ⊤)).mp
    ((add_le_add small two).trans sum))

end Resolution
