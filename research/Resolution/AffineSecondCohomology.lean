import research.Resolution.AffinePrincipalParts
import research.Resolution.TwoAffineVanishing

/-! Vanishing of second structure-sheaf cohomology for integral affine
schemes, with an arbitrary coefficient ring acting on global sections. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Opposite
universe u
attribute [local instance] HasExt.standard nonemptyOpenInf
variable {A : Type u} [CommRing A] {X : Scheme.{u}} [IsIntegral X] (a : A →+* Γ(X,⊤))
variable {M N : moduleSheaf X A} (i : principalParts a ⟶ M) (q : M ⟶ N) {z : (i ≫ q) = 0}
    (h : (ShortComplex.mk i q z).ShortExact)

private abbrev classImage (U : X.Opens) [Nonempty U] : X.functionField →+ M.obj.obj (op U) :=
  (i.hom.app (op U)).hom.toAddMonoidHom.comp (rationalClass a U)

private theorem classImage_res {U V : X.Opens} [Nonempty U] [Nonempty V] (inc : V ≤ U) (c : X.functionField) :
    moduleRes M inc (classImage a i U c) = classImage a i V c :=
  (moduleRes_map i inc (rationalClass a U c)).symm.trans
    (congrArg (i.hom.app (op V)) (rationalClass_res a inc c))

private theorem adjust_difference {B : Type*} [AddCommGroup B] {x y p q : B}
    (eq : p - q = x - y) : x - p = y - q := by
  rw [sub_eq_sub_iff_add_eq_add,add_comm y p]
  exact (sub_eq_sub_iff_add_eq_add.mp eq).symm

include h in
/-- Over an affine open, sections lift across every extension whose kernel
is the sheaf of rational functions modulo regular functions. -/
theorem principalParts_affine_sections_surjective {U : X.Opens} (aff : IsAffineOpen U) :
    Function.Surjective (q.hom.app (op U)) := by
  classical
  intro s
  by_cases ne : Nonempty U
  swap
  · exact ⟨0,TopCat.Presheaf.section_ext (X := TopCat.of X) N U _ _ (fun x hx => (ne ⟨⟨x,hx⟩⟩).elim)⟩
  have : Epi q := h.epi_g
  obtain ⟨F,span,good⟩ := affine_cover_lifting q aff s
  let V (j : F) := X.basicOpen j.val
  have vu (j : F) : V j ≤ U := X.basicOpen_le j.val
  have cover : U ≤ ⨆ j : F, V j := aff.self_le_iSup_basicOpen_iff.mpr span
  have hv (j : F) : Nonempty (V j) := (good j j.property).1
  have ha (j k : F) : IsAffineOpen (V j ⊓ V k) := by
    change IsAffineOpen (X.basicOpen j.val ⊓ X.basicOpen k.val)
    rw [← X.basicOpen_mul]
    exact aff.basicOpen _
  choose t ht using fun j : F => (good j j.property).2
  let diff (j k : F) := moduleRes M (inf_le_left : V j ⊓ V k ≤ V j) (t j) -
    moduleRes M (inf_le_right : V j ⊓ V k ≤ V k) (t k)
  have dq (j k : F) : q.hom.app _ (diff j k) = 0 := by
    change (q.hom.app _).hom (_ - _) = 0
    rw [map_sub,moduleRes_map,moduleRes_map,ht,ht,moduleRes_comp,moduleRes_comp,sub_self]
  have lifts (j k : F) : ∃ c : X.functionField, classImage a i (V j ⊓ V k) c = diff j k := by
    obtain ⟨d,hd⟩ := (kernel_on_opens h _).2 (diff j k) (dq j k)
    obtain ⟨c,hc⟩ := rationalClass_surjective a (ha j k) d
    exact ⟨c,(congrArg (i.hom.app _) hc).trans hd⟩
  choose c hc using lifts
  have eqres (j k : F) {W : X.Opens} [Nonempty W] (wj : W ≤ V j) (wk : W ≤ V k) :
      classImage a i W (c j k) = moduleRes M wj (t j) - moduleRes M wk (t k) := by
    rw [← classImage_res a i (le_inf wj wk), hc]
    change (moduleRes M _).hom (_ - _) = _
    rw [map_sub,moduleRes_comp,moduleRes_comp]
  have cycle (j k l : F) : rationalClass a ((V j ⊓ V k) ⊓ V l) (c k l - c j l + c j k) = 0 := by
    let W := (V j ⊓ V k) ⊓ V l
    have wj : W ≤ V j := inf_le_left.trans inf_le_left
    have wk : W ≤ V k := inf_le_left.trans inf_le_right
    have wl : W ≤ V l := inf_le_right
    apply (kernel_on_opens h W).1
    change classImage a i W (c k l - c j l + c j k) = (i.hom.app (op W)).hom 0
    rw [map_zero,map_add,map_sub,eqres k l wk wl,eqres j l wj wl,eqres j k wj wk]
    abel
  have span' : Ideal.span (Set.range fun j : F => j.val) = ⊤ := by
    rwa [show (Set.range fun j : F => j.val) = (F : Set Γ(X,U)) from Subtype.range_coe]
  have nh (j : F) : Nonempty (X.basicOpen j.val) := hv j
  obtain ⟨v,split⟩ := split_principal_parts a U aff (fun j : F => j.val) span' c cycle
  let b (j : F) := classImage a i (V j) (v j)
  let t' (j : F) := t j - b j
  have compat : TopCat.Presheaf.IsCompatible M.obj V t' := by
    intro j k
    let W := V j ⊓ V k
    have l : W ≤ V j := inf_le_left
    have r : W ≤ V k := inf_le_right
    have e : moduleRes M l (b j) - moduleRes M r (b k) = diff j k := by
      change moduleRes M l (classImage a i _ _) - moduleRes M r (classImage a i _ _) = _
      rw [classImage_res,classImage_res,← map_sub]
      exact (congrArg (i.hom.app (op W)) (split j k)).trans (hc j k)
    change (moduleRes M l).hom (t j - b j) = (moduleRes M r).hom (t k - b k)
    rw [map_sub,map_sub]
    change moduleRes M l (b j) - moduleRes M r (b k) = moduleRes M l (t j) - moduleRes M r (t k) at e
    exact adjust_difference e
  obtain ⟨w,hw,_⟩ := TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of X) M V U (fun j => homOfLE (vu j)) cover t' compat
  refine ⟨w,TopCat.Sheaf.eq_of_locally_eq' (X := TopCat.of X) N V U (fun j => homOfLE (vu j)) cover _ _ (fun j => ?_)⟩
  change moduleRes N (vu j) (q.hom.app _ w) = _
  rw [← moduleRes_map,show moduleRes M (vu j) w = t' j from hw j]
  have vanish : q.hom.app _ (b j) = 0 :=
    congrArg (fun (m : principalParts a ⟶ N) => m.hom.app (op (V j)) (rationalClass a (V j) (v j))) z
  change (q.hom.app _).hom (t j - b j) = _
  rw [map_sub,ht,vanish,sub_zero]

/-- Surjectivity on global sections in the injective presentation of
principal parts is enough to annihilate second cohomology. -/
theorem structure_H2_zero_of_principalParts_lifting
    (lift : Function.Surjective ((cokernel.π (Injective.ι (principalParts a))).hom.app (op (⊤ : X.Opens))))
    (x : Ext.{u+1} (unitSheaf (Opens.grothendieckTopology X) A) (structureModule X a) 2) : x = 0 := by
  have h := principalParts_exact a
  obtain ⟨w,hw⟩ := Ext.covariant_sequence_exact₁ _ h x
    (flasque_cohomology_zero 1 _ (rationalFunctions_flasque a) _) (rfl : 1+1=2)
  let j := Injective.ι (principalParts a)
  let S := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have hs : S.ShortExact := {exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel j)}
  let E := sectionsCokernelH1 hs
  obtain ⟨b,hb⟩ := E.surjective w
  obtain ⟨d,rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨b,hbd⟩ := lift d
  have wz : w = 0 := hb.symm.trans ((congrArg E ((Submodule.Quotient.mk_eq_zero _).mpr ⟨b,hbd⟩)).trans (map_zero E))
  rw [← hw,wz,Ext.zero_comp]

/-- The second cohomology of the structure sheaf of an integral affine
scheme vanishes for any coefficient ring acting on its global functions. -/
theorem affine_H2_zero [IsAffine X]
    (x : Ext.{u+1} (unitSheaf (Opens.grothendieckTopology X) A) (structureModule X a) 2) : x = 0 := by
  let j := Injective.ι (principalParts a)
  let S := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have h : S.ShortExact := {exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel j)}
  exact structure_H2_zero_of_principalParts_lifting a
    (principalParts_affine_sections_surjective a j (cokernel.π j) h (isAffineOpen_top _)) x

end Resolution.Lipman
