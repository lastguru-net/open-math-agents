import research.Resolution.TwoAffineVanishing

/-! A module sheaf supported at finitely many closed points is flasque,
and vanishing of its global sections implies vanishing at all stalks. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
universe u
variable {A : Type u} [CommRing A] {X : Scheme.{u}}

/-- Extend a section by zero away from those support points at which it
is already defined. Their finite union is closed in the whole scheme. -/
theorem flasque_of_finite_closed_support (M : moduleSheaf X A) (T : Set X) (fin : T.Finite)
    (closed : ∀ x ∈ T, IsClosed ({x} : Set X))
    (away : ∀ x ∉ T, Subsingleton (TopCat.Presheaf.stalk (C := ModuleCat.{u} A) (X := TopCat.of X) M.obj x)) :
    TopCat.Sheaf.IsFlasque M := by
  classical
  constructor
  intro U V i
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro s
  let D := U.unop
  let B := V.unop
  have inc : B ≤ D := i.unop.le
  let C := T ∩ (B : Set X)
  have cc : IsClosed C := by
    have h := (fin.subset (Set.inter_subset_left (s := T) (t := (B : Set X)))).isClosed_biUnion
      (fun x hx => closed x hx.1)
    simpa only [Set.biUnion_of_singleton] using h
  let O : X.Opens := ⟨Cᶜ,cc.isOpen_compl⟩
  let W := D ⊓ O
  have cover : B ⊔ W = D := le_antisymm (sup_le inc inf_le_left) (by
    intro x hx
    by_cases hb : x ∈ B
    · exact Or.inl hb
    · exact Or.inr ⟨hx,fun hc => hb hc.2⟩)
  have compat : moduleRes M (inf_le_left : B ⊓ W ≤ B) s = moduleRes M (inf_le_right : B ⊓ W ≤ W) 0 := by
    apply TopCat.Presheaf.section_ext (X := TopCat.of X) M
    intro x hx
    have := away x (fun ht => hx.2.2 ⟨ht,hx.1⟩)
    exact Subsingleton.elim _ _
  obtain ⟨g,hg,_⟩ := glue_module_pair M cover s 0 compat
  exact ⟨g,hg⟩

/-- All stalks vanish when the global sections of a flasque module sheaf do. -/
theorem stalks_subsingleton_of_flasque (M : moduleSheaf X A) (fl : TopCat.Sheaf.IsFlasque M)
    (zero : Subsingleton (M.obj.obj (op (⊤ : X.Opens)))) (x : X) :
    Subsingleton (TopCat.Presheaf.stalk (C := ModuleCat.{u} A) (X := TopCat.of X) M.obj x) := by
  suffices vanishes : ∀ a : TopCat.Presheaf.stalk (C := ModuleCat.{u} A) (X := TopCat.of X) M.obj x, a = 0 from
    ⟨fun a b => (vanishes a).trans (vanishes b).symm⟩
  intro a
  obtain ⟨U,hu,s,eq⟩ := TopCat.Presheaf.exists_germ_eq (X := TopCat.of X) M.obj a
  let i := (homOfLE (show U ≤ ⊤ from le_top)).op
  have epi : Epi (M.obj.map i) := fl.epi i
  obtain ⟨t,ht⟩ := (ModuleCat.epi_iff_surjective (M.obj.map i)).mp epi s
  have t0 := zero.elim t 0
  rw [t0,map_zero] at ht
  rw [← eq,← ht,map_zero]

end Resolution.Lipman
