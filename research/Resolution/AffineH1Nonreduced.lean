import research.Resolution.AffineCechNonreduced

/-! First structure-sheaf cohomology on affine schemes and split unions of
two affine opens, allowing nilpotents and zero divisors. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace
universe u
variable {A : Type u} [CommRing A] {X : Scheme.{u}} {U : X.Opens}

/-- Lifts of a section over an open cover glue if additive 1-cocycles
with values in the kernel split on that cover. -/
theorem lift_section_of_split_cocycles {K M Q : moduleSheaf X A} {i : K ⟶ M} {q : M ⟶ Q}
    {z : (i ≫ q) = 0} (h : (ShortComplex.mk i q z).ShortExact) (s : Q.obj.obj (op U))
    {ι : Type u} (V : ι → X.Opens) (vU : ∀ j, V j ≤ U) (cover : U ≤ ⨆ j, V j)
    (t : ∀ j, M.obj.obj (op (V j))) (ht : ∀ j, q.hom.app _ (t j) = moduleRes Q (vU j) s)
    (split : ∀ c : ∀ j l, K.obj.obj (op (V j ⊓ V l)),
      (∀ j l m (W : X.Opens) (wj : W ≤ V j) (wl : W ≤ V l) (wm : W ≤ V m),
        moduleRes K (le_inf wj wl) (c j l) + moduleRes K (le_inf wl wm) (c l m) =
          moduleRes K (le_inf wj wm) (c j m)) →
      ∃ b : ∀ j, K.obj.obj (op (V j)), ∀ j l,
        moduleRes K (inf_le_left : V j ⊓ V l ≤ V j) (b j) - moduleRes K inf_le_right (b l) = c j l) :
    ∃ a : M.obj.obj (op U), q.hom.app _ a = s := by
  let diff (j l : ι) := moduleRes M (inf_le_left : V j ⊓ V l ≤ V j) (t j) -
    moduleRes M (inf_le_right : V j ⊓ V l ≤ V l) (t l)
  have killed (j l : ι) : q.hom.app _ (diff j l) = 0 := by
    change (q.hom.app _).hom (_ - _) = 0
    rw [map_sub,moduleRes_map,moduleRes_map,ht,ht,moduleRes_comp,moduleRes_comp,sub_self]
  choose c hc using fun j l => (kernel_on_opens h _).2 (diff j l) (killed j l)
  have eqres (j l : ι) {W : X.Opens} (wj : W ≤ V j) (wl : W ≤ V l) :
      i.hom.app _ (moduleRes K (le_inf wj wl) (c j l)) = moduleRes M wj (t j) - moduleRes M wl (t l) := by
    rw [moduleRes_map,hc]
    change (moduleRes M _).hom (_ - _) = _
    rw [map_sub,moduleRes_comp,moduleRes_comp]
  obtain ⟨b,hb⟩ := split c (by
    intro j l m W wj wl wm
    apply (kernel_on_opens h _).1
    change (i.hom.app _).hom (_ + _) = _
    rw [map_add,eqres j l wj wl,eqres l m wl wm,eqres j m wj wm,sub_add_sub_cancel])
  let T (j : ι) := t j - i.hom.app _ (b j)
  have compat : TopCat.Presheaf.IsCompatible M.obj V T := by
    intro j l
    let W := V j ⊓ V l
    have H := congrArg (i.hom.app (op W)) (hb j l)
    change (i.hom.app _).hom (_ - _) = _ at H
    rw [map_sub,moduleRes_map,moduleRes_map,hc] at H
    change (moduleRes M _).hom (_ - _) = (moduleRes M _).hom (_ - _)
    rw [map_sub,map_sub]
    change moduleRes M inf_le_left (i.hom.app _ (b j)) - moduleRes M inf_le_right (i.hom.app _ (b l)) =
      moduleRes M inf_le_left (t j) - moduleRes M inf_le_right (t l) at H
    generalize moduleRes M (inf_le_left : W ≤ V j) (i.hom.app _ (b j)) = a₁ at H ⊢
    generalize moduleRes M (inf_le_right : W ≤ V l) (i.hom.app _ (b l)) = a₂ at H ⊢
    generalize moduleRes M (inf_le_left : W ≤ V j) (t j) = x₁ at H ⊢
    generalize moduleRes M (inf_le_right : W ≤ V l) (t l) = x₂ at H ⊢
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using (sub_eq_sub_iff_add_eq_add.mp H).symm)
  obtain ⟨v,hv,_⟩ := TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of X) M V U
    (fun j => homOfLE (vU j)) cover T compat
  refine ⟨v,TopCat.Sheaf.eq_of_locally_eq' (X := TopCat.of X) Q V U (fun j => homOfLE (vU j)) cover _ _ (fun j => ?_)⟩
  change moduleRes Q (vU j) (q.hom.app _ v) = _
  rw [← moduleRes_map,show moduleRes M (vU j) v = T j from hv j]
  change (q.hom.app _).hom (_ - _) = _
  have zero := congrArg (fun (l : K ⟶ Q) => l.hom.app (op (V j)) (b j)) z
  change q.hom.app _ (i.hom.app _ (b j)) = 0 at zero
  rw [map_sub,ht,zero,sub_zero]

/-- Taking sections on an affine open of any scheme is exact on short
exact sequences of sheaves whose kernel is the structure sheaf. -/
theorem arbitrary_affine_sections_surjective (a : A →+* Γ(X,⊤)) {M Q : moduleSheaf X A}
    {i : structureModule X a ⟶ M} {q : M ⟶ Q} {z : (i ≫ q) = 0}
    (h : (ShortComplex.mk i q z).ShortExact) (aff : IsAffineOpen U) : Function.Surjective (q.hom.app (op U)) := by
  classical
  intro s
  have : Epi q := h.epi_g
  obtain ⟨F,span,good⟩ := affine_cover_lifting q aff s
  choose t ht using fun j : F => (good j j.property).2
  apply lift_section_of_split_cocycles h s (fun j : F => X.basicOpen j.val) (fun j => X.basicOpen_le j.val)
    (aff.self_le_iSup_basicOpen_iff.mpr span) t ht
  exact split_affine_cech (fun j : F => j.val) aff (by
    rwa [show (Set.range fun j : F => j.val) = (F : Set Γ(X,U)) from Subtype.range_coe])

attribute [local instance] HasExt.standard

/-- A split two-affine cover has vanishing first cohomology, even if the
scheme or either affine chart is nonreduced. -/
theorem split_cover_H1_zero (a : A →+* Γ(X,⊤)) (cover : HasSplitAffineCover (⊤ : X.Opens)) :
    ∀ z : firstCohomology X A (structureModule X a), z = 0 := by
  obtain ⟨U,V,cov,hu,hv,_,split⟩ := cover
  let i := Injective.ι (structureModule X a)
  let q := cokernel.π i
  have h : (ShortComplex.mk i q (cokernel.condition i)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
  have sur := sections_surjective_on_two_opens cov i q h (arbitrary_affine_sections_surjective a h hu)
    (arbitrary_affine_sections_surjective a h hv) (fun c => by
      change Γ(X,U ⊓ V) at c
      obtain ⟨b,d,eq⟩ := split c
      refine ⟨b,-d,?_⟩
      have eq' : sectionRes (inf_le_left : U ⊓ V ≤ U) b - sectionRes (inf_le_right : U ⊓ V ≤ V) (-d) = c := by
        rwa [map_neg,sub_neg_eq_add]
      exact eq')
  let e := sectionsCokernelH1 h
  intro z
  obtain ⟨v,rfl⟩ := e.surjective z
  obtain ⟨s,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨t,ht⟩ := sur s
  exact (congrArg e ((Submodule.Quotient.mk_eq_zero _).mpr ⟨t,ht⟩)).trans e.map_zero

end Resolution.Lipman
