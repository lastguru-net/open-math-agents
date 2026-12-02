import research.Resolution.LipmanModelComparison

/-! A two-affine-cover criterion for vanishing of the first cohomology of
the structure sheaf, with coefficients in a ring acting on global functions. -/

noncomputable section

namespace Resolution.Lipman

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Opposite

universe u

variable {A : Type u} [CommRing A] {X : Scheme.{u}} {U V : X.Opens}

private theorem glue_pair (M : moduleSheaf X A) (cover : U ⊔ V = ⊤)
    (s : M.obj.obj (op U)) (t : M.obj.obj (op V))
    (eq : moduleRes M (inf_le_left : U ⊓ V ≤ U) s =
      moduleRes M (inf_le_right : U ⊓ V ≤ V) t) :
    ∃ g : M.obj.obj (op ⊤), moduleRes M (le_top : U ≤ ⊤) g = s ∧
      moduleRes M (le_top : V ≤ ⊤) g = t := by
  let W : Bool → X.Opens := fun j => if j then V else U
  let section' : ∀ j, M.obj.obj (op (W j)) := fun j => match j with
    | false => s
    | true => t
  have covers : ⊤ ≤ iSup W := cover ▸ sup_le (le_iSup W false) (le_iSup W true)
  have compat : TopCat.Presheaf.IsCompatible M.obj W section' := by
    intro j k
    cases j <;> cases k
    · rfl
    · exact eq
    · have h := congrArg (moduleRes M (le_inf inf_le_right inf_le_left : V ⊓ U ≤ U ⊓ V)) eq.symm
      change moduleRes M (inf_le_left : V ⊓ U ≤ V) t = moduleRes M (inf_le_right : V ⊓ U ≤ U) s
      rw [moduleRes_comp, moduleRes_comp] at h
      exact h
    · rfl
  obtain ⟨g, hg, _⟩ := TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of X) M W ⊤
    (fun _ => homOfLE le_top) covers section' compat
  exact ⟨g, hg false, hg true⟩

variable [IsIntegral X] (a : A →+* Γ(X,⊤))

/-- If every function on the overlap is a difference of functions on the
two charts, each global section of a quotient with structure-sheaf kernel lifts. -/
theorem two_affine_sections_surjective (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (cover : U ⊔ V = ⊤)
    (split : ∀ c : Γ(X,U ⊓ V), ∃ (s : Γ(X,U)) (t : Γ(X,V)),
      moduleRes (structureModule X a) (inf_le_left : U ⊓ V ≤ U) s -
      moduleRes (structureModule X a) (inf_le_right : U ⊓ V ≤ V) t = c)
    {M N : moduleSheaf X A} (i : structureModule X a ⟶ M) (q : M ⟶ N)
    {z : (i ≫ q) = 0} (h : (ShortComplex.mk i q z).ShortExact) :
    Function.Surjective (q.hom.app (op ⊤)) := by
  intro b
  let l : U ⊓ V ≤ U := inf_le_left
  let r : U ⊓ V ≤ V := inf_le_right
  obtain ⟨s, hs⟩ := affine_sections_surjective a i q h hU (moduleRes N le_top b)
  obtain ⟨t, ht⟩ := affine_sections_surjective a i q h hV (moduleRes N le_top b)
  have diff : q.hom.app (op (U ⊓ V)) (moduleRes M l s - moduleRes M r t) = 0 := by
    change (q.hom.app _).hom (_ - _) = 0
    rw [map_sub, moduleRes_map, moduleRes_map, hs, ht, moduleRes_comp, moduleRes_comp, sub_self]
  obtain ⟨c, hc⟩ := (kernel_on_opens h (U ⊓ V)).2 _ diff
  obtain ⟨f, g, fg⟩ := split c
  have e : moduleRes M l (i.hom.app _ f) - moduleRes M r (i.hom.app _ g) =
      moduleRes M l s - moduleRes M r t := by
    exact (congrArg₂ (· - ·) (moduleRes_map i l f).symm (moduleRes_map i r g).symm).trans
      ((map_sub (i.hom.app (op (U ⊓ V))).hom _ _).symm.trans ((congrArg (i.hom.app (op (U ⊓ V))) fg).trans hc))
  have agree : moduleRes M l (s - i.hom.app _ f) = moduleRes M r (t - i.hom.app _ g) := by
    change (moduleRes M l).hom (_ - _) = (moduleRes M r).hom (_ - _)
    rw [map_sub, map_sub]
    generalize moduleRes M l (i.hom.app _ f) = f₁ at e ⊢
    generalize moduleRes M r (i.hom.app _ g) = g₁ at e ⊢
    generalize moduleRes M l s = s₁ at e ⊢
    generalize moduleRes M r t = t₁ at e ⊢
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using (sub_eq_sub_iff_add_eq_add.mp e).symm)
  obtain ⟨v, vs, vt⟩ := glue_pair M cover _ _ agree
  have zero {W : X.Opens} (w : Γ(X,W)) : q.hom.app _ (i.hom.app _ w) = 0 :=
    congrArg (fun (t : structureModule X a ⟶ N) => t.hom.app (op W) w) z
  refine ⟨v, TopCat.Sheaf.eq_of_locally_eq₂ (X := TopCat.of X) N
    (homOfLE (le_top : U ≤ ⊤)) (homOfLE (le_top : V ≤ ⊤)) cover.ge _ _ ?_ ?_⟩
  · change moduleRes N le_top (q.hom.app _ v) = _
    rw [← moduleRes_map q (le_top : U ≤ ⊤), vs]
    change (q.hom.app _).hom (_ - _) = _
    rw [map_sub, zero, sub_zero, hs]
  · change moduleRes N le_top (q.hom.app _ v) = _
    rw [← moduleRes_map q (le_top : V ≤ ⊤), vt]
    change (q.hom.app _).hom (_ - _) = _
    rw [map_sub, zero, sub_zero, ht]

attribute [local instance] HasExt.standard

/-- Two affine charts have vanishing structure-sheaf H¹ when the difference
of their restriction maps to the overlap is surjective. -/
theorem two_affine_H1_zero (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (cover : U ⊔ V = ⊤)
    (split : ∀ c : Γ(X,U ⊓ V), ∃ (s : Γ(X,U)) (t : Γ(X,V)),
      moduleRes (structureModule X a) (inf_le_left : U ⊓ V ≤ U) s -
      moduleRes (structureModule X a) (inf_le_right : U ⊓ V ≤ V) t = c)
    (e : firstCohomology X A (structureModule X a)) : e = 0 := by
  let i := Injective.ι (structureModule X a)
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have h : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
  let E := sectionsCokernelH1 h
  obtain ⟨y, rfl⟩ := E.surjective e
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨t, ht⟩ := two_affine_sections_surjective a hU hV cover split i (cokernel.π i) h s
  exact (congrArg E ((Submodule.Quotient.mk_eq_zero _).mpr ⟨t, ht⟩)).trans (map_zero E)

end Resolution.Lipman
