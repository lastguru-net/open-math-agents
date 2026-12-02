import research.Resolution.AffineSecondCohomology

/-! A cover by two affine opens with affine intersection gives vanishing
of second cohomology of the structure sheaf on an integral scheme. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Opposite
universe u
attribute [local instance] HasExt.standard
variable {A : Type u} [CommRing A] {X : Scheme.{u}} [IsIntegral X] (a : A →+* Γ(X,⊤))

/-- A section of the sheaf of principal parts over an affine open extends to
every larger open. Lift it to a rational function and use flasqueness. -/
theorem principalParts_extend {U W : X.Opens} (inc : W ≤ U) (aff : IsAffineOpen W) :
    Function.Surjective (moduleRes (principalParts a) inc) := by
  intro b
  obtain ⟨c,hc⟩ := affine_sections_surjective a _ _ (principalParts_exact a) aff b
  obtain ⟨d,hd⟩ := (ModuleCat.epi_iff_surjective _).mp
    ((rationalFunctions_flasque a).epi (homOfLE inc).op) c
  exact ⟨(toPrincipalParts a).hom.app _ d,(moduleRes_map (toPrincipalParts a) inc d).symm.trans
    ((congrArg ((toPrincipalParts a).hom.app _) hd).trans hc)⟩

/-- Surjectivity in sections for extensions with principal-parts kernel
on a union of two affine opens whose intersection is affine. -/
theorem principalParts_two_affine_sections_surjective {U V D : X.Opens} (cover : U ⊔ V = D)
    (affU : IsAffineOpen U) (affV : IsAffineOpen V) (affW : IsAffineOpen (U ⊓ V))
    {M N : moduleSheaf X A} (i : principalParts a ⟶ M) (q : M ⟶ N) {z : (i ≫ q) = 0}
    (h : (ShortComplex.mk i q z).ShortExact) : Function.Surjective (q.hom.app (op D)) := by
  intro b
  let l : U ⊓ V ≤ U := inf_le_left
  let r : U ⊓ V ≤ V := inf_le_right
  let uD : U ≤ D := le_sup_left.trans_eq cover
  let vD : V ≤ D := le_sup_right.trans_eq cover
  obtain ⟨s,hs⟩ := principalParts_affine_sections_surjective a i q h affU (moduleRes N uD b)
  obtain ⟨t,ht⟩ := principalParts_affine_sections_surjective a i q h affV (moduleRes N vD b)
  let diff := moduleRes M l s - moduleRes M r t
  have zero : q.hom.app _ diff = 0 := by
    change (q.hom.app _).hom (_ - _) = 0
    rw [map_sub,moduleRes_map,moduleRes_map,hs,ht,moduleRes_comp,moduleRes_comp,sub_self]
  obtain ⟨d,hd⟩ := (kernel_on_opens h _).2 diff zero
  obtain ⟨c,hc⟩ := principalParts_extend a l affW d
  have e : moduleRes M l (i.hom.app (op U) c) = diff :=
    (moduleRes_map i l c).symm.trans ((congrArg (i.hom.app _) hc).trans hd)
  have agree : moduleRes M l (s - i.hom.app _ c) = moduleRes M r t := by
    change (moduleRes M l).hom (_ - _) = _
    rw [map_sub,e]
    exact sub_sub_cancel _ _
  obtain ⟨v,vs,vt⟩ := glue_module_pair M cover _ _ agree
  refine ⟨v,TopCat.Sheaf.eq_of_locally_eq₂ (X := TopCat.of X) N
    (homOfLE uD) (homOfLE vD) cover.ge _ _ ?_ ?_⟩
  · change moduleRes N uD (q.hom.app _ v) = _
    rw [← moduleRes_map,vs]
    change (q.hom.app _).hom (_ - _) = _
    have zc : q.hom.app _ (i.hom.app (op U) c) = 0 :=
      congrArg (fun (m : principalParts a ⟶ N) => m.hom.app (op U) c) z
    rw [map_sub,zc,sub_zero,hs]
  · change moduleRes N vD (q.hom.app _ v) = _
    rw [← moduleRes_map,vt,ht]

/-- Second cohomology vanishes on a union of two affine open subschemes
with affine intersection. -/
theorem two_affine_H2_zero {U V : X.Opens} (cover : U ⊔ V = ⊤)
    (affU : IsAffineOpen U) (affV : IsAffineOpen V) (affW : IsAffineOpen (U ⊓ V))
    (x : Ext.{u+1} (unitSheaf (Opens.grothendieckTopology X) A) (structureModule X a) 2) : x = 0 := by
  let i := Injective.ι (principalParts a)
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have h : S.ShortExact := {exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i)}
  exact structure_H2_zero_of_principalParts_lifting a
    (principalParts_two_affine_sections_surjective a cover affU affV affW i (cokernel.π i) h) x

end Resolution.Lipman
