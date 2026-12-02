import research.Resolution.LipmanModelComparison

/-! Sections of a module sheaf supported at finitely many closed points,
as used to pass from global to local lengths in Stacks 0AGT. -/
noncomputable section

namespace Resolution.Lipman

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

variable {X : Scheme.{u}} {A : Type u} [CommRing A]

private theorem isClosed_finset_of_closed_points (F : Finset X)
    (closed : ∀ x ∈ F, IsClosed ({x} : Set X)) : IsClosed (F : Set X) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa only [Finset.coe_empty] using (isClosed_empty : IsClosed (∅ : Set X))
  | insert x F hx ih =>
    rw [Finset.coe_insert,Set.insert_eq]
    exact (closed x (Finset.mem_insert_self _ _)).union (ih (fun y hy => closed y (Finset.mem_insert_of_mem hy)))

/-- Germs at the points of a finite closed support determine the global
section, and every tuple of such germs comes from a global section. -/
def finiteSupportSectionsEquiv (M : moduleSheaf X A) (F : Finset X)
    (closed : ∀ x ∈ F, IsClosed ({x} : Set X))
    (outside : ∀ x ∉ F, Subsingleton (TopCat.Presheaf.stalk (C := ModuleCat.{u} A) (X := TopCat.of X) M.obj x)) :
    M.obj.obj (op (⊤ : X.Opens)) ≃ₗ[A] (∀ x : F, TopCat.Presheaf.stalk (C := ModuleCat.{u} A) (X := TopCat.of X) M.obj x.val) := by
  classical
  let germ (U : X.Opens) (x : X) (hx : x ∈ U) := TopCat.Presheaf.germ (X := TopCat.of X) M.obj U x hx
  let e := LinearMap.pi (fun x : F => (germ ⊤ x.val trivial).hom)
  refine LinearEquiv.ofBijective e ⟨?_,?_⟩
  · intro s t eq
    apply TopCat.Presheaf.section_ext (X := TopCat.of X) M ⊤
    intro x _
    by_cases hx : x ∈ F
    · exact congrFun eq ⟨x,hx⟩
    · exact (outside x hx).elim _ _
  · intro t
    have localSurj (x : X) : ∃ (U : X.Opens) (_ : x ∈ U) (s : M.obj.obj (op U)),
        ∀ (y : F) (hy : y.val ∈ U), germ U y.val hy s = t y := by
      let tx : TopCat.Presheaf.stalk (C := ModuleCat.{u} A) (X := TopCat.of X) M.obj x :=
        if hx : x ∈ F then t ⟨x,hx⟩ else 0
      obtain ⟨V,hv,b,hb⟩ := TopCat.Presheaf.exists_germ_eq (X := TopCat.of X) M.obj tx
      let O : X.Opens := ⟨((F.erase x : Finset X) : Set X)ᶜ,
        (isClosed_finset_of_closed_points (F.erase x) (fun y hy => closed y (Finset.mem_of_mem_erase hy))).isOpen_compl⟩
      let U := V ⊓ O
      have inc : U ≤ V := inf_le_left
      refine ⟨U,⟨hv,Finset.notMem_erase x F⟩,moduleRes M inc b,?_⟩
      rintro ⟨y,hy⟩ hyU
      have eq : y = x := by
        by_contra ne
        exact hyU.2 (Finset.mem_erase.mpr ⟨ne,hy⟩)
      subst y
      exact (TopCat.Presheaf.germ_res_apply (X := TopCat.of X) M.obj (homOfLE inc) x hyU b).trans
        (hb.trans (dif_pos hy))
    choose U hu s agrees using localSurj
    have compatible : TopCat.Presheaf.IsCompatible (X := TopCat.of X) M.obj U s := by
      intro i j
      apply TopCat.Presheaf.section_ext (X := TopCat.of X) M
      intro x hx
      by_cases h : x ∈ F
      · exact (TopCat.Presheaf.germ_res_apply (X := TopCat.of X) M.obj _ x hx (s i)).trans
          ((agrees i ⟨x,h⟩ hx.1).trans ((agrees j ⟨x,h⟩ hx.2).symm.trans
            (TopCat.Presheaf.germ_res_apply (X := TopCat.of X) M.obj _ x hx (s j)).symm))
      · exact (outside x h).elim _ _
    obtain ⟨g,hg,-⟩ := TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of X) M U ⊤ (fun i => homOfLE le_top)
      (fun x _ => Opens.mem_iSup.mpr ⟨x,hu x⟩) s compatible
    refine ⟨g,funext (fun x => ?_)⟩
    exact (TopCat.Presheaf.germ_res_apply (X := TopCat.of X) M.obj (homOfLE (le_top : U x.val ≤ ⊤))
      x.val (hu x.val) g).symm.trans ((congrArg (germ (U x.val) x.val (hu x.val)) (hg x.val)).trans
        (agrees x.val x (hu x.val)))

/-- The length of sections of a sheaf supported on finitely many closed
points is the sum of its stalk lengths over the same base ring. -/
theorem finite_support_sections_length (M : moduleSheaf X A) (F : Finset X)
    (closed : ∀ x ∈ F, IsClosed ({x} : Set X))
    (outside : ∀ x ∉ F, Subsingleton (TopCat.Presheaf.stalk (C := ModuleCat.{u} A) (X := TopCat.of X) M.obj x)) :
    Module.length A (M.obj.obj (op (⊤ : X.Opens))) =
      ∑ x : F, Module.length A (TopCat.Presheaf.stalk (C := ModuleCat.{u} A) (X := TopCat.of X) M.obj x.val) := by
  rw [(finiteSupportSectionsEquiv M F closed outside).length_eq,Module.length_pi_of_fintype]

end Resolution.Lipman
