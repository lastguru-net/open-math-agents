import research.Resolution.DirectImageObstruction
import Mathlib.Topology.Sheaves.Abelian

/-! Pushforward along a closed map preserves surjectivity at points with
a singleton fiber. This bounds the support in the surface argument. -/

noncomputable section
namespace Resolution.Lipman

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Opposite
universe u
attribute [local instance] HasExt.standard
variable {A : Type u} [CommRing A] {X Y : Scheme.{u}}

/-- Every neighborhood of a singleton fiber of a closed map contains
the inverse image of a neighborhood of its image. -/
private theorem shrink_singleton_fiber (f : Y ⟶ X) (hc : IsClosedMap f)
    (y : Y) (fiber : ∀ z, f z = f y → z = y) (W : Y.Opens) (hy : y ∈ W) :
    ∃ V : X.Opens, f y ∈ V ∧ f ⁻¹ᵁ V ≤ W := by
  let V : X.Opens := ⟨(f '' (W : Set Y)ᶜ)ᶜ,(hc _ W.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨V, ?_, ?_⟩
  · rintro ⟨z,hz,e⟩
    exact hz (fiber z e ▸ hy)
  · intro z hz
    by_contra hn
    exact hz ⟨z,hn,rfl⟩

/-- At a singleton fiber of a closed map, the direct image of an
epimorphism of module sheaves is surjective on the stalk. -/
theorem push_surjective_at_singleton_fiber (f : Y ⟶ X) (hc : IsClosedMap f)
    (y : Y) (fiber : ∀ z, f z = f y → z = y) {M N : moduleSheaf Y A} (q : M ⟶ N) [hq : Epi q] :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} A)
      (X := TopCat.of X) (f y)).map ((pushModules f A).map q).hom) := by
  let F := pushModules f A
  have localSurj := (TopCat.Presheaf.isLocallySurjective_iff (X := TopCat.of Y) (C := ModuleCat.{u} A) q.hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of Y) (C := ModuleCat.{u} A) q).mpr hq)
  intro a
  obtain ⟨U,hu,s,rfl⟩ := TopCat.Presheaf.exists_germ_eq (X := TopCat.of X) (F.obj N).obj a
  obtain ⟨W,wu,⟨t,ht⟩,hy⟩ := localSurj (f ⁻¹ᵁ U) s y hu
  obtain ⟨V,hv,vw⟩ := shrink_singleton_fiber f hc y fiber W hy
  let B := V ⊓ U
  have hb : f y ∈ B := ⟨hv,hu⟩
  have bw : f ⁻¹ᵁ B ≤ W := (f.preimage_mono (show B ≤ V from inf_le_left)).trans vw
  refine ⟨TopCat.Presheaf.germ (X := TopCat.of X) (F.obj M).obj B (f y) hb (moduleRes M bw t), ?_⟩
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply (X := TopCat.of X) B (f y) hb
    ((F.map q).hom) (moduleRes M bw t)).trans ?_
  change q.hom.app _ t = moduleRes N wu s at ht
  change (TopCat.Presheaf.germ (X := TopCat.of X) (F.obj N).obj B (f y) hb) (q.hom.app _ (moduleRes M bw t)) = _
  rw [moduleRes_map,ht]
  refine (congrArg (fun v : N.obj.obj (op (f ⁻¹ᵁ B)) =>
    TopCat.Presheaf.germ (X := TopCat.of X) (F.obj N).obj B (f y) hb v)
    (moduleRes_comp N wu bw s)).trans ?_
  exact TopCat.Presheaf.germ_res_apply (X := TopCat.of X) (F.obj N).obj (homOfLE (show B ≤ U from inf_le_right)) (f y) hb s

/-- The obstruction sheaf for the direct image vanishes at each singleton
fiber of a closed map. -/
theorem obstruction_zero_at_singleton_fiber (f : Y ⟶ X) (hc : IsClosedMap f)
    (M : moduleSheaf Y A) (y : Y) (fiber : ∀ z, f z = f y → z = y) :
    Subsingleton (TopCat.Presheaf.stalk (C := ModuleCat.{u} A) (X := TopCat.of X)
      (directImageObstruction f M).obj (f y)) := by
  let q := cokernel.π (Injective.ι M)
  let g := (pushModules f A).map q
  let E := TopCat.Sheaf.forget (ModuleCat.{u} A) (TopCat.of X) ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{u} A) (X := TopCat.of X) (f y)
  have : Epi (E.map g) := (ModuleCat.epi_iff_surjective _).mpr (push_surjective_at_singleton_fiber f hc y fiber q)
  apply (ModuleCat.isZero_iff_subsingleton (M := E.obj (cokernel g))).mp
  exact IsZero.of_iso (isZero_cokernel_of_epi (E.map g)) (PreservesCokernel.iso E g)

/-- A proper modification with singleton fibers outside a finite set of
closed points has vanishing first direct image when the finite first
cohomology lengths agree and the second cohomology downstairs vanishes. -/
theorem first_direct_image_zero_of_singleton_fibers (f : Y ⟶ X) [IsProper f] (M : moduleSheaf Y A)
    (finite : Module.length A (firstCohomology X A ((pushModules f A).obj M)) ≠ ⊤)
    (eq : Module.length A (firstCohomology X A ((pushModules f A).obj M)) =
      Module.length A (firstCohomology Y A M))
    (h2 : ∀ z : Abelian.Ext.{u+1} (unitSheaf (Opens.grothendieckTopology X) A) ((pushModules f A).obj M) 2, z = 0)
    (T : Set X) (fin : T.Finite) (closed : ∀ x ∈ T, IsClosed ({x} : Set X))
    (fibers : ∀ x ∉ T, ∃! y, f y = x) : IsZero (((pushModules f A).rightDerived 1).obj M) := by
  apply first_direct_image_zero_of_finite_support f M finite eq h2 T fin closed
  intro x hx
  obtain ⟨y,rfl,unique⟩ := fibers x hx
  exact obstruction_zero_at_singleton_fiber f f.isClosedMap M y unique

/-- For normal modifications the vanishing criterion uses just the
cohomology of the two structure sheaves and the exceptional fibers. -/
theorem first_direct_image_zero_of_normal_modification [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsProper f]
    (bir : Scheme.BirationalOver f (𝟙 _)) (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (a : A →+* Γ(X,⊤))
    (finite : Module.length A (firstCohomology X A (structureModule X a)) ≠ ⊤)
    (eq : Module.length A (firstCohomology X A (structureModule X a)) =
      Module.length A (firstCohomology Y A (structureModule Y (f.appTop.hom.comp a))))
    (h2 : ∀ z : Ext.{u+1} (unitSheaf (Opens.grothendieckTopology X) A) (structureModule X a) 2, z = 0)
    (T : Set X) (fin : T.Finite) (closed : ∀ x ∈ T, IsClosed ({x} : Set X))
    (fibers : ∀ x ∉ T, ∃! y, f y = x) :
    IsZero (((pushModules f A).rightDerived 1).obj (structureModule Y (f.appTop.hom.comp a))) := by
  have e := (normal_modification_direct_image_cohomology f bir normal a 1).length_eq
  apply first_direct_image_zero_of_singleton_fibers f _ (e ▸ finite) (e.symm.trans eq) _ T fin closed fibers
  intro z
  let d := normal_modification_direct_image_cohomology f bir normal a 2
  exact d.symm.injective ((h2 (d.symm z)).trans (map_zero _).symm)

end Resolution.Lipman
