import research.Resolution.ResidualIdealSheaf

/-! Multiplication from a residual scheme into a divisor kernel, used in
the strict local colength estimate of Stacks 0AGT. -/
noncomputable section

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

variable {X : Scheme.{u}} (D E : X.IdealSheafData)

private abbrev sectionsOver (I : X.IdealSheafData) (U : X.Opens) :=
  Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U)

private theorem restrict_app {Y : Scheme.{u}} (j : Y ⟶ X) {U V : X.Opens} (i : V ≤ U)
    (s : Γ(X,U)) : sectionRes (j.preimage_mono i) (j.app U s) = j.app V (sectionRes i s) :=
  (ConcreteCategory.congr_hom (j.naturality (homOfLE i).op) s).symm

private theorem restrict_appTop {Y : Scheme.{u}} (j : Y ⟶ X) (U : X.Opens)
    (s : Γ(X,⊤)) : sectionRes (le_top : j ⁻¹ᵁ U ≤ ⊤) (j.appTop s) = j.app U (sectionRes le_top s) :=
  restrict_app j (le_top : U ≤ ⊤) s

private theorem restrict_top {U V : X.Opens} (i : V ≤ U) (s : Γ(X,⊤)) :
    sectionRes i (sectionRes (le_top : U ≤ ⊤) s) = sectionRes (le_top : V ≤ ⊤) s :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE (le_top : U ≤ ⊤)).op (homOfLE i).op) s).symm

private def colonMulOn (U : X.affineOpens) (c : Γ(X,U.val)) :
    sectionsOver (D.colon E) U.val → sectionsOver D U.val := fun s =>
  D.subschemeι.app U.val (((D.colon E).subschemeι_app_surjective U s).choose * c)

private theorem colonMulOn_lift (U : X.affineOpens) (c : Γ(X,U.val)) (hc : c ∈ E.ideal U)
    (r : Γ(X,U.val)) : colonMulOn D E U c ((D.colon E).subschemeι.app U.val r) =
      D.subschemeι.app U.val (r*c) := by
  let J := D.colon E
  let q := J.subschemeι.app U.val
  let p := D.subschemeι.app U.val
  let v := (J.subschemeι_app_surjective U (q r)).choose
  have eq : q v = q r := (J.subschemeι_app_surjective U (q r)).choose_spec
  have mem : v-r ∈ J.ideal U := by
    rw [← J.ker_subschemeι_app U]
    change q (v-r) = 0
    rw [map_sub q.hom,eq,sub_self]
  have zero : (v-r)*c ∈ RingHom.ker p.hom := by
    rw [D.ker_subschemeι_app U]
    exact Submodule.mem_colon.mp (D.ideal_colon_le E U mem) c hc
  change p (v*c) = p (r*c)
  apply sub_eq_zero.mp
  rw [← map_sub p.hom,← sub_mul]
  exact zero

private theorem colonMulOn_res {U V : X.affineOpens} (i : V.val ≤ U.val)
    (c : Γ(X,⊤)) (hc : ∀ W : X.affineOpens, sectionRes (le_top : W.val ≤ ⊤) c ∈ E.ideal W)
    (t : sectionsOver (D.colon E) U.val) :
    sectionRes (D.subschemeι.preimage_mono i) (colonMulOn D E U (sectionRes le_top c) t) =
      colonMulOn D E V (sectionRes le_top c) (sectionRes ((D.colon E).subschemeι.preimage_mono i) t) := by
  obtain ⟨r,rfl⟩ := (D.colon E).subschemeι_app_surjective U t
  rw [colonMulOn_lift D E U _ (hc U),restrict_app D.subschemeι i,restrict_app (D.colon E).subschemeι i,colonMulOn_lift D E V _ (hc V),
    map_mul,restrict_top i]

private theorem colonMulOn_injective (U : X.affineOpens) (c : Γ(X,U.val)) (gen : E.ideal U = Ideal.span {c})
    (fg : ∀ W : X.affineOpens, (E.ideal W).FG) : Function.Injective (colonMulOn D E U c) := by
  have hc : c ∈ E.ideal U := gen ▸ Ideal.mem_span_singleton_self c
  intro t s eq
  obtain ⟨v,rfl⟩ := (D.colon E).subschemeι_app_surjective U t
  obtain ⟨w,rfl⟩ := (D.colon E).subschemeι_app_surjective U s
  rw [colonMulOn_lift D E U _ hc,colonMulOn_lift D E U _ hc] at eq
  have h : (v-w)*c ∈ D.ideal U := by
    rw [← D.ker_subschemeι_app U,RingHom.mem_ker,sub_mul,map_sub,sub_eq_zero]
    exact eq
  have mem : v-w ∈ (D.colon E).ideal U := by
    rw [D.ideal_colon_of_fg E fg U,gen,Ideal.colon_span]
    exact Submodule.mem_colon.mpr (fun z hz => (show z = c from hz) ▸ h)
  rw [← (D.colon E).ker_subschemeι_app U,RingHom.mem_ker,map_sub,sub_eq_zero] at mem
  exact mem

private theorem sectionsOver_cover {U V : X.Opens} (cover : U ⊔ V = ⊤) (I : X.IdealSheafData) :
    (I.subschemeι ⁻¹ᵁ U) ⊔ (I.subschemeι ⁻¹ᵁ V) = ⊤ := by
  rw [← Scheme.Hom.preimage_sup,cover,Scheme.Hom.preimage_top]

private theorem exists_colonMul (U V : X.affineOpens) (cover : U.val ⊔ V.val = ⊤)
    (aff : IsAffineOpen (U.val ⊓ V.val)) (c : Γ(X,⊤))
    (hc : ∀ W : X.affineOpens, sectionRes (le_top : W.val ≤ ⊤) c ∈ E.ideal W)
    (s : Γ((D.colon E).subscheme,⊤)) :
    ∃ t : Γ(D.subscheme,⊤), sectionRes (le_top : D.subschemeι ⁻¹ᵁ U.val ≤ ⊤) t =
        colonMulOn D E U (sectionRes le_top c) (sectionRes le_top s) ∧
      sectionRes (le_top : D.subschemeι ⁻¹ᵁ V.val ≤ ⊤) t =
        colonMulOn D E V (sectionRes le_top c) (sectionRes le_top s) := by
  let W : X.affineOpens := ⟨U.val ⊓ V.val,aff⟩
  let l : W.val ≤ U.val := inf_le_left
  let r : W.val ≤ V.val := inf_le_right
  let J := D.colon E
  let t (B : X.affineOpens) := colonMulOn D E B (sectionRes le_top c) (sectionRes le_top s)
  have agree : sectionRes (D.subschemeι.preimage_mono l) (t U) =
      sectionRes (D.subschemeι.preimage_mono r) (t V) := by
    unfold t
    rw [colonMulOn_res D E (V := W) l c hc,colonMulOn_res D E (V := W) r c hc,restrict_top,restrict_top]
  exact glue_module_pair (structureModule D.subscheme (RingHom.id Γ(D.subscheme,⊤)))
    (sectionsOver_cover cover D) (t U) (t V) agree

private theorem colonMulOn_add (U : X.affineOpens) (c : Γ(X,U.val)) (hc : c ∈ E.ideal U)
    (s t : sectionsOver (D.colon E) U.val) :
    colonMulOn D E U c (s+t) = colonMulOn D E U c s + colonMulOn D E U c t := by
  let q := (D.colon E).subschemeι.app U.val
  obtain ⟨v,hv⟩ := (D.colon E).subschemeι_app_surjective U s
  obtain ⟨w,hw⟩ := (D.colon E).subschemeι_app_surjective U t
  change q v = s at hv
  change q w = t at hw
  rw [← hv,← hw,← map_add q.hom,colonMulOn_lift D E U _ hc,colonMulOn_lift D E U _ hc,
    colonMulOn_lift D E U _ hc,add_mul,map_add]

private theorem colonMulOn_scalar (U : X.affineOpens) (c : Γ(X,U.val)) (hc : c ∈ E.ideal U)
    (x : Γ(X,U.val)) (s : sectionsOver (D.colon E) U.val) :
    colonMulOn D E U c ((D.colon E).subschemeι.app U.val x * s) =
      D.subschemeι.app U.val x * colonMulOn D E U c s := by
  obtain ⟨v,rfl⟩ := (D.colon E).subschemeι_app_surjective U s
  rw [← map_mul ((D.colon E).subschemeι.app U.val).hom,colonMulOn_lift D E U _ hc,
    colonMulOn_lift D E U _ hc,mul_assoc,map_mul]

private theorem sections_ext_cover (U V : X.affineOpens) (cover : U.val ⊔ V.val = ⊤)
    (D : X.IdealSheafData) {s t : Γ(D.subscheme,⊤)}
    (hu : sectionRes (le_top : D.subschemeι ⁻¹ᵁ U.val ≤ ⊤) s = sectionRes le_top t)
    (hv : sectionRes (le_top : D.subschemeι ⁻¹ᵁ V.val ≤ ⊤) s = sectionRes le_top t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq₂ (X := TopCat.of D.subscheme) D.subscheme.sheaf
    (homOfLE (le_top : D.subschemeι ⁻¹ᵁ U.val ≤ ⊤)) (homOfLE (le_top : D.subschemeι ⁻¹ᵁ V.val ≤ ⊤))
    (sectionsOver_cover cover D).ge s t hu hv

private theorem colonMulOn_killed (order : D ≤ E) (U : X.affineOpens) (c : Γ(X,U.val))
    (hc : c ∈ E.ideal U) (s : sectionsOver (D.colon E) U.val) :
    (Scheme.IdealSheafData.inclusion order).app (D.subschemeι ⁻¹ᵁ U.val) (colonMulOn D E U c s) = 0 := by
  obtain ⟨r,rfl⟩ := (D.colon E).subschemeι_app_surjective U s
  rw [colonMulOn_lift D E U _ hc]
  let i := Scheme.IdealSheafData.inclusion order
  have eq := Scheme.Hom.congr_app (Scheme.IdealSheafData.inclusion_subschemeι order) U.val
  change (i ≫ D.subschemeι).app U.val (r*c) = 0
  have H : r*c ∈ RingHom.ker (E.subschemeι.app U.val).hom := by
    rw [E.ker_subschemeι_app U]
    exact (E.ideal U).mul_mem_left _ hc
  refine (ConcreteCategory.congr_hom eq (r*c)).trans ?_
  change E.subscheme.presheaf.map _ (E.subschemeι.app U.val (r*c)) = 0
  rw [show E.subschemeι.app U.val (r*c) = 0 from H,map_zero]

variable {A : Type u} [CommRing A]

private theorem exists_linear_colonMul (U V : X.affineOpens) (cover : U.val ⊔ V.val = ⊤)
    (aff : IsAffineOpen (U.val ⊓ V.val)) (c : Γ(X,⊤))
    (hc : ∀ W : X.affineOpens, sectionRes (le_top : W.val ≤ ⊤) c ∈ E.ideal W)
    (θ : A →+* Γ(X,⊤)) :
    let J := D.colon E
    letI := (J.subschemeι.appTop.hom.comp θ).toAlgebra
    letI := (D.subschemeι.appTop.hom.comp θ).toAlgebra
    ∃ f : Γ(J.subscheme,⊤) →ₗ[A] Γ(D.subscheme,⊤), ∀ s,
      (∀ W : X.affineOpens, W = U ∨ W = V →
        sectionRes (le_top : D.subschemeι ⁻¹ᵁ W.val ≤ ⊤) (f s) =
          colonMulOn D E W (sectionRes le_top c) (sectionRes le_top s)) := by
  let J := D.colon E
  let := (J.subschemeι.appTop.hom.comp θ).toAlgebra
  let := (D.subschemeι.appTop.hom.comp θ).toAlgebra
  choose f H using exists_colonMul D E U V cover aff c hc
  have spec (s) (W : X.affineOpens) (hw : W = U ∨ W = V) :
      sectionRes (le_top : D.subschemeι ⁻¹ᵁ W.val ≤ ⊤) (f s) =
        colonMulOn D E W (sectionRes le_top c) (sectionRes le_top s) := by
    obtain rfl | rfl := hw
    · exact (H s).1
    · exact (H s).2
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ },spec⟩
  · intro s t
    have localAdd (W : X.affineOpens) (hw : W = U ∨ W = V) :
        sectionRes (le_top : D.subschemeι ⁻¹ᵁ W.val ≤ ⊤) (f (s+t)) = sectionRes le_top (f s + f t) := by
      rw [spec _ W hw,map_add,map_add,spec _ W hw,spec _ W hw,colonMulOn_add D E W _ (hc W)]
    exact sections_ext_cover U V cover D (localAdd U (.inl rfl)) (localAdd V (.inr rfl))
  · intro a s
    have localSmul (W : X.affineOpens) (hw : W = U ∨ W = V) :
        sectionRes (le_top : D.subschemeι ⁻¹ᵁ W.val ≤ ⊤) (f (a • s)) = sectionRes le_top (a • f s) := by
      change sectionRes _ (f (J.subschemeι.appTop (θ a) * s)) =
        sectionRes (le_top : D.subschemeι ⁻¹ᵁ W.val ≤ ⊤) (D.subschemeι.appTop (θ a) * f s)
      rw [spec _ W hw,map_mul,map_mul,restrict_appTop J.subschemeι W.val,
        restrict_appTop D.subschemeι W.val,spec _ W hw,colonMulOn_scalar D E W _ (hc W)]
    exact sections_ext_cover U V cover D (localSmul U (.inl rfl)) (localSmul V (.inr rfl))

/-- Restriction of global functions on the closed subscheme to an ambient affine open. -/
abbrev subschemeRestrictTo (I : X.IdealSheafData) (U : X.affineOpens) :=
  sectionRes (le_top : I.subschemeι ⁻¹ᵁ U.val ≤ ⊤)

/-- Multiplication by a section of the exceptional ideal takes residual
functions into the restriction kernel. On a chart where the section
generates the exceptional ideal it detects vanishing. -/
theorem exists_residual_multiplier (U V : X.affineOpens) (cover : U.val ⊔ V.val = ⊤)
    (aff : IsAffineOpen (U.val ⊓ V.val)) (c : Γ(X,⊤))
    (hc : ∀ W : X.affineOpens, sectionRes (le_top : W.val ≤ ⊤) c ∈ E.ideal W)
    (order : D ≤ E) (fg : ∀ W : X.affineOpens, (E.ideal W).FG) (θ : A →+* Γ(X,⊤)) :
    let J := D.colon E
    let i := Scheme.IdealSheafData.inclusion order
    letI := (J.subschemeι.appTop.hom.comp θ).toAlgebra
    letI := (D.subschemeι.appTop.hom.comp θ).toAlgebra
    ∃ f : Γ(J.subscheme,⊤) →ₗ[A] Γ(D.subscheme,⊤),
      (∀ s, i.appTop (f s) = 0) ∧ ∀ (s) (W : X.affineOpens), W = U ∨ W = V →
        (subschemeRestrictTo J W s = 0 → subschemeRestrictTo D W (f s) = 0) ∧
        (E.ideal W = Ideal.span {sectionRes le_top c} → subschemeRestrictTo D W (f s) = 0 → subschemeRestrictTo J W s = 0) := by
  let J := D.colon E
  let i := Scheme.IdealSheafData.inclusion order
  let := (J.subschemeι.appTop.hom.comp θ).toAlgebra
  let := (D.subschemeι.appTop.hom.comp θ).toAlgebra
  obtain ⟨f,spec⟩ := exists_linear_colonMul D E U V cover aff c hc θ
  refine ⟨f,?_,?_⟩
  · intro s
    have H (W : X.affineOpens) (hw : W = U ∨ W = V) : subschemeRestrictTo E W (i.appTop (f s)) = subschemeRestrictTo E W 0 := by
      have hh := restrict_appTop i (D.subschemeι ⁻¹ᵁ W.val) (f s)
      have kill := colonMulOn_killed D E order W (sectionRes le_top c) (hc W) (subschemeRestrictTo J W s)
      rw [← spec s W hw] at kill
      have van := hh.trans kill
      have eq := congrArg (fun (j : E.subscheme ⟶ X) => j ⁻¹ᵁ W.val)
        (Scheme.IdealSheafData.inclusion_subschemeι order)
      change i ⁻¹ᵁ (D.subschemeι ⁻¹ᵁ W.val) = E.subschemeι ⁻¹ᵁ W.val at eq
      rw [map_zero]
      exact Eq.mp (congrArg (fun W' : E.subscheme.Opens =>
        sectionRes (le_top : W' ≤ ⊤) (i.appTop (f s)) = 0) eq) van
    exact sections_ext_cover U V cover E (H U (.inl rfl)) (H V (.inr rfl))
  · intro s W hw
    have zero := spec 0 W hw
    rw [map_zero,map_zero,map_zero] at zero
    constructor
    · intro h
      exact (spec s W hw).trans ((congrArg (colonMulOn D E W _) h).trans zero.symm)
    · intro gen h
      apply colonMulOn_injective D E W _ gen fg
      exact (spec s W hw).symm.trans (h.trans zero)

end Resolution.Lipman
