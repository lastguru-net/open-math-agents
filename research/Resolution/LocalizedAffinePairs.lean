import research.Resolution.TwoAffineVanishing

/-! Splitting functions on a two-chart cover commutes with restriction to
distinguished opens. Consequently the local computation controls pushforwards. -/

noncomputable section

namespace Resolution.Lipman

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

variable {X : Scheme.{u}}

abbrev sectionRes {U V : X.Opens} (i : V ≤ U) : Γ(X,U) →+* Γ(X,V) :=
  (X.presheaf.map (homOfLE i).op).hom

private theorem sectionRes_comp {U V W : X.Opens} (i : V ≤ U) (j : W ≤ V) (x : Γ(X,U)) :
    sectionRes j (sectionRes i x) = sectionRes (j.trans i) x :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE i).op (homOfLE j).op) x).symm

/-- All functions on the overlap are sums of functions on the two opens. -/
def SectionsSplit (U V : X.Opens) : Prop :=
  ∀ c : Γ(X,U ⊓ V), ∃ (s : Γ(X,U)) (t : Γ(X,V)),
    sectionRes (inf_le_left : U ⊓ V ≤ U) s + sectionRes (inf_le_right : U ⊓ V ≤ V) t = c

/-- Clearing a common power of the distinguished denominator preserves a splitting. -/
theorem SectionsSplit.basicOpen {U V D : X.Opens} (split : SectionsSplit U V)
    (aff : IsAffineOpen (U ⊓ V)) (uvD : U ⊓ V ≤ D) (f : Γ(X,D)) :
    SectionsSplit (U ⊓ X.basicOpen f) (V ⊓ X.basicOpen f) := by
  let B := X.basicOpen f
  let W := (U ⊓ B) ⊓ (V ⊓ B)
  let wU : W ≤ U ⊓ B := inf_le_left
  let wV : W ≤ V ⊓ B := inf_le_right
  let wB : W ≤ B := wU.trans inf_le_right
  let wUV : W ≤ U ⊓ V := le_inf (wU.trans inf_le_left) (wV.trans inf_le_left)
  let g := sectionRes uvD f
  let : Algebra Γ(X,U ⊓ V) Γ(X,W) := (sectionRes wUV).toAlgebra
  have eq : W = X.basicOpen g := by
    rw [show X.basicOpen g = (U ⊓ V) ⊓ B from X.basicOpen_res f (homOfLE uvD).op]
    exact le_antisymm (le_inf wUV wB)
      (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right))
  have loc : IsLocalization.Away g Γ(X,W) := aff.isLocalization_of_eq_basicOpen g (homOfLE wUV) eq
  intro c
  obtain ⟨n,y,hy⟩ := IsLocalization.Away.surj g c
  change c * sectionRes wUV g ^ n = sectionRes wUV y at hy
  obtain ⟨s,t,st⟩ := split y
  let bD : B ≤ D := X.basicOpen_le f
  have unit : IsUnit (sectionRes bD f) := X.toRingedSpace.isUnit_res_basicOpen f
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (unit.pow n)
  have cancel : sectionRes wUV g ^ n * sectionRes wB v = 1 := by
    have H := congrArg (sectionRes wB) hv
    rw [map_mul,map_pow,sectionRes_comp,map_one] at H
    simpa only [g,sectionRes_comp] using H
  refine ⟨sectionRes (inf_le_left : U ⊓ B ≤ U) s * sectionRes (inf_le_right : U ⊓ B ≤ B) v,
    sectionRes (inf_le_left : V ⊓ B ≤ V) t * sectionRes (inf_le_right : V ⊓ B ≤ B) v,?_⟩
  change sectionRes wU (_ * _) + sectionRes wV (_ * _) = c
  rw [map_mul,map_mul,sectionRes_comp,sectionRes_comp,sectionRes_comp,sectionRes_comp,← add_mul]
  have sum : sectionRes (wU.trans inf_le_left) s + sectionRes (wV.trans inf_le_left) t =
      sectionRes wUV y := by
    simpa only [map_add,sectionRes_comp] using congrArg (sectionRes wUV) st
  rw [sum,← hy,mul_assoc,cancel,mul_one]

/-- An open covered by two affine opens with affine intersection where the
restriction maps split all sections additively. -/
def HasSplitAffineCover (W : X.Opens) : Prop :=
  ∃ (U V : X.Opens), U ⊔ V = W ∧ IsAffineOpen U ∧ IsAffineOpen V ∧
    IsAffineOpen (U ⊓ V) ∧ SectionsSplit U V

theorem HasSplitAffineCover.basicOpen {D : X.Opens} (h : HasSplitAffineCover D) (f : Γ(X,D)) :
    HasSplitAffineCover (X.basicOpen f) := by
  obtain ⟨U,V,cover,affU,affV,affW,split⟩ := h
  have uD : U ≤ D := le_sup_left.trans_eq cover
  have vD : V ≤ D := le_sup_right.trans_eq cover
  have aff {P : X.Opens} (pD : P ≤ D) (hP : IsAffineOpen P) : IsAffineOpen (P ⊓ X.basicOpen f) :=
    X.basicOpen_res f (homOfLE pD).op ▸ hP.basicOpen (sectionRes pD f)
  refine ⟨_,_,?_, aff uD affU, aff vD affV, ?_, split.basicOpen affW (inf_le_left.trans uD) f⟩
  · rw [← inf_sup_right,cover,inf_eq_right.mpr (X.basicOpen_le f)]
  · convert aff (inf_le_left.trans uD) affW using 1
    exact inf_inf_distrib_right .. |>.symm

theorem HasSplitAffineCover.sections_surjective [IsIntegral X] {D : X.Opens}
    (hD : HasSplitAffineCover D) {A : Type u} [CommRing A] (a : A →+* Γ(X,⊤))
    {M N : moduleSheaf X A} (i : structureModule X a ⟶ M) (q : M ⟶ N) {z : (i ≫ q) = 0}
    (h : (ShortComplex.mk i q z).ShortExact) : Function.Surjective (q.hom.app (op D)) := by
  obtain ⟨U,V,cover,hU,hV,_,split⟩ := hD
  apply two_affine_sections_surjective a hU hV cover _ i q h
  intro c
  obtain ⟨s,t,st⟩ := split c
  refine ⟨s,-t,?_⟩
  change sectionRes inf_le_left s - sectionRes inf_le_right (-t) = _
  rw [map_neg]
  exact (sub_neg_eq_add _ _).trans st

theorem HasSplitAffineCover.of_affine {U : X.Opens} (aff : IsAffineOpen U) : HasSplitAffineCover U := by
  refine ⟨U,U,sup_idem _,aff,aff,(by simpa only [inf_idem] using aff),?_⟩
  intro c
  obtain ⟨s,hs⟩ := (ConcreteCategory.bijective_of_isIso
    (X.presheaf.map (eqToHom (inf_idem U)).op)).2 c
  exact ⟨s,0,(by rw [map_zero,add_zero]; exact hs)⟩

private theorem image_sections_split {Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    {U V : X.Opens} (split : SectionsSplit U V) (W : Y.Opens) (eq : W = j ''ᵁ (U ⊓ V))
    (l : W ≤ j ''ᵁ U) (r : W ≤ j ''ᵁ V) (c : Γ(Y,W)) :
    ∃ (s : Γ(Y,j ''ᵁ U)) (t : Γ(Y,j ''ᵁ V)), sectionRes l s + sectionRes r t = c := by
  subst W
  let E := j.appIso (U ⊓ V)
  obtain ⟨s,t,st⟩ := split (E.hom c)
  refine ⟨(j.appIso U).inv s,(j.appIso V).inv t,?_⟩
  have left := ConcreteCategory.congr_hom (j.appIso_inv_naturality (homOfLE (inf_le_left : U ⊓ V ≤ U)).op) s
  have right := ConcreteCategory.congr_hom (j.appIso_inv_naturality (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) t
  change E.inv (sectionRes inf_le_left s) = sectionRes l ((j.appIso U).inv s) at left
  change E.inv (sectionRes inf_le_right t) = sectionRes r ((j.appIso V).inv t) at right
  exact (congrArg₂ (· + ·) left.symm right.symm).trans
    ((map_add E.inv.hom _ _).symm.trans ((congrArg E.inv st).trans (ConcreteCategory.congr_hom E.hom_inv_id c)))

theorem HasSplitAffineCover.image {Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    {W : X.Opens} (h : HasSplitAffineCover W) : HasSplitAffineCover (j ''ᵁ W) := by
  obtain ⟨U,V,rfl,au,av,auv,split⟩ := h
  have sup : j ''ᵁ (U ⊔ V) = (j ''ᵁ U) ⊔ (j ''ᵁ V) := Opens.ext (Set.image_union ..)
  have inf : j ''ᵁ (U ⊓ V) = (j ''ᵁ U) ⊓ (j ''ᵁ V) := Opens.ext (Set.image_inter j.isOpenEmbedding.injective)
  refine ⟨_,_,sup.symm,au.image_of_isOpenImmersion j,av.image_of_isOpenImmersion j,
    inf ▸ auv.image_of_isOpenImmersion j,image_sections_split j split _ inf.symm inf_le_left inf_le_right⟩

variable {Y : Scheme.{u}} (p : Y ⟶ X)

/-- Each point in the base has an affine neighborhood whose inverse image
has a split affine cover. -/
def HasLocalSplitCovers : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ HasSplitAffineCover (p ⁻¹ᵁ U)

theorem split_cover_basis (h : HasLocalSplitCovers p) :
    Opens.IsBasis {U : X.Opens | HasSplitAffineCover (p ⁻¹ᵁ U)} := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro V x hx
  obtain ⟨U,hxU,hU,H⟩ := h x
  obtain ⟨f,sub,mem⟩ := hU.exists_basicOpen_le (⟨x,hx⟩ : V) hxU
  refine ⟨_,?_,mem,sub⟩
  change HasSplitAffineCover (p ⁻¹ᵁ X.basicOpen f)
  rw [p.preimage_basicOpen]
  exact H.basicOpen (p.app U f)

variable {A : Type u} [CommRing A]

theorem push_presentation_exact_of_split_covers [IsIntegral Y] (geo : HasLocalSplitCovers p)
    (a : A →+* Γ(Y,⊤)) {M N : moduleSheaf Y A} {i : structureModule Y a ⟶ M} {q : M ⟶ N}
    {z : (i ≫ q) = 0} (h : (ShortComplex.mk i q z).ShortExact) :
    ((ShortComplex.mk i q z).map (pushModules p A)).ShortExact := by
  let B := {U : X.Opens | HasSplitAffineCover (p ⁻¹ᵁ U)}
  apply shortExact_of_sections_on_basis (fun U : B => U.val)
    (by simpa only [Subtype.range_coe] using split_cover_basis p geo)
  intro U
  obtain ⟨inj,ker⟩ := kernel_on_opens h (p ⁻¹ᵁ U.val)
  have sur := HasSplitAffineCover.sections_surjective U.property a i q h
  exact ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).mpr ker)
    ((ModuleCat.mono_iff_injective _).mpr inj) ((ModuleCat.epi_iff_surjective _).mpr sur)

open CategoryTheory.Abelian

attribute [local instance] HasExt.standard

/-- Local splitting on affine charts computes first cohomology on the base
using the direct image of the structure sheaf. -/
def split_cover_H1_direct_image [IsIntegral Y] (geo : HasLocalSplitCovers p) (a : A →+* Γ(Y,⊤)) :
    firstCohomology X A ((pushModules p A).obj (structureModule Y a)) ≃ₗ[A]
      firstCohomology Y A (structureModule Y a) := by
  let i := Injective.ι (structureModule Y a)
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have h : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
  have := pushModules_preserves_injective (A := A) p
  let h' := push_presentation_exact_of_split_covers p geo a h
  exact (sectionsCokernelH1 h').symm.trans (sectionsCokernelH1 h)

/-- On a normal integral base the structure sheaf agrees with the direct
image along a proper birational modification, in every cohomological degree. -/
def normal_modification_direct_image_cohomology [IsIntegral X] [IsIntegral Y] [IsProper p]
    (bir : Scheme.BirationalOver p (𝟙 _)) (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (a : A →+* Γ(X,⊤)) (n : ℕ) :
    Ext.{u+1} (unitSheaf (Opens.grothendieckTopology X) A) (structureModule X a) n ≃ₗ[A]
      Ext.{u+1} (unitSheaf (Opens.grothendieckTopology X) A)
        ((pushModules p A).obj (structureModule Y (p.appTop.hom.comp a))) n := by
  let P := unitSheaf (Opens.grothendieckTopology X) A
  let ψ := modulePullback p (globalCoefficient X a)
  have : IsIso ψ := modulePullback_isIso_of_normal p bir normal a
  let φ : structureModule X a ⟶ (pushModules p A).obj (structureModule Y (p.appTop.hom.comp a)) :=
    ψ ≫ eqToHom (push_structure_coefficients p a)
  have : IsIso φ := IsIso.comp_isIso
  let α := (Ext.mk₀ φ).postcompOfLinear A P (add_zero n)
  let β := (Ext.mk₀ (inv φ)).postcompOfLinear A P (add_zero n)
  have left : Function.LeftInverse β α := by
    intro x
    change (x.comp (Ext.mk₀ φ) (add_zero n)).comp (Ext.mk₀ (inv φ)) (add_zero n) = x
    rw [Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,IsIso.hom_inv_id,Ext.comp_mk₀_id]
  have right : Function.RightInverse β α := by
    intro x
    change (x.comp (Ext.mk₀ (inv φ)) (add_zero n)).comp (Ext.mk₀ φ) (add_zero n) = x
    rw [Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,IsIso.inv_hom_id,Ext.comp_mk₀_id]
  exact LinearEquiv.ofBijective α ⟨left.injective,right.surjective⟩

/-- On a proper birational modification of a normal integral scheme, the
two-chart calculation identifies the first cohomology of both structure sheaves. -/
def split_cover_H1_equiv [IsIntegral X] [IsIntegral Y] [IsProper p]
    (bir : Scheme.BirationalOver p (𝟙 _)) (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (geo : HasLocalSplitCovers p) (a : A →+* Γ(X,⊤)) :
    firstCohomology X A (structureModule X a) ≃ₗ[A]
      firstCohomology Y A (structureModule Y (p.appTop.hom.comp a)) := by
  exact (normal_modification_direct_image_cohomology p bir normal a 1).trans
    (split_cover_H1_direct_image p geo _)

end Resolution.Lipman
