import research.Resolution.ExceptionalLayerCohomology

/-! The length of the functions on the first infinitesimal layer of the
exceptional divisor on a rational point blowup detects regularity. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
  Scheme.IdealSheafData Opposite
universe u

variable {X Y : Scheme.{u}} {A : Type u} [CommRing A]

/-- Pull sections of the ideal of a closed immersion back through a
compatible quotient presentation of the global functions on the ambient scheme. -/
theorem ideal_sections_of_quotient_presentation (j : Y ⟶ X) [IsClosedImmersion j]
    (a : A →+* Γ(X,⊤)) (I : Ideal A) (e : A ⧸ I ≃+* Γ(X,⊤))
    (eq : e.toRingHom.comp (Ideal.Quotient.mk I) = a) (L : Ideal (A ⧸ I))
    (ker : (RingHom.ker j.appTop.hom).comap e.toRingHom = L) :
    let q := modulePullback j (globalCoefficient X a)
    ∃ F : (kernel q).obj.obj (op (⊤ : X.Opens)) ≃ₗ[A] ↥L,
      ∀ s, e (F s).val = (kernel.ι q).hom.app (op ⊤) s := by
  intro q
  let f : A ⧸ I →ₗ[A] (structureModule X a).obj.obj (op (⊤ : X.Opens)) := {
    toFun := e
    map_add' := e.map_add
    map_smul' := fun t v => by
      change e (Ideal.Quotient.mk I t * v) = restrictTop X ⊤ (a t) * e v
      rw [map_mul,show e (Ideal.Quotient.mk I t) = a t from DFunLike.congr_fun eq t]
      exact congrArg (· * e v) (ConcreteCategory.congr_hom (X.presheaf.map_id (op ⊤)) (a t)).symm }
  let g := LinearEquiv.ofBijective f e.bijective
  let l := ((kernel.ι q).hom.app (op (⊤ : X.Opens))).hom
  let v := g.symm.toLinearMap.comp l
  have val (s) : e (v s) = l s := g.apply_symm_apply (l s)
  have mem (s) : v s ∈ L := by
    rw [← ker]
    change j.appTop (e (v s)) = 0
    rw [val]
    exact congrArg (fun (t : kernel q ⟶ _) => t.hom.app (op ⊤) s) (kernel.condition q)
  let v' := v.codRestrict (L.restrictScalars A) mem
  have on := kernel_on_opens (closed_immersion_restriction_exact j a) (⊤ : X.Opens)
  have inj : Function.Injective v' := fun _ _ h => on.1 (g.symm.injective (congrArg Subtype.val h))
  have onto : Function.Surjective v' := by
    intro t
    have inside : (t.val : A ⧸ I) ∈ (RingHom.ker j.appTop.hom).comap e.toRingHom := ker ▸ t.property
    obtain ⟨s,hs⟩ := on.2 (e t.val) inside
    exact ⟨s,Subtype.ext (e.injective ((val s).trans hs))⟩
  exact ⟨LinearEquiv.ofBijective v' ⟨inj,onto⟩,val⟩

variable [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A] [IsNoetherianRing A]

/-- The order-one functions on the second thickening which vanish on the
exceptional divisor identify, as an A-module, with the cotangent space of A. -/
theorem exceptional_cotangent_sections (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A) :
    let I := maximalIdeal A
    let p := affineBlowupMap I
    let J := extendedBaseIdeal p (I^2)
    let j := inclusion (extendedBaseIdeal_mono p (Ideal.pow_le_pow_right (I := I) (by decide : 1 ≤ 2)))
    let a := J.subschemeι.appTop.hom.comp (baseToGlobal p)
    let K := kernel (modulePullback j (globalCoefficient J.subscheme a))
    Nonempty (K.obj.obj (op (⊤ : J.subscheme.Opens)) ≃ₗ[A] CotangentSpace A) := by
  intro I p J j a K
  obtain ⟨e,eq,ker⟩ := rational_exceptional_graded_sections k dim rat
  have h : (RingHom.ker j.appTop.hom).comap (e 2).toRingHom = I.cotangentIdeal := by
    rw [show (RingHom.ker j.appTop.hom).comap (e 2).toRingHom = _ from ker 1,pow_one,
      Ideal.map_eq_submodule_map]
    rfl
  obtain ⟨F,_⟩ := ideal_sections_of_quotient_presentation j a (I^2) (e 2) (eq 2) I.cotangentIdeal h
  exact ⟨F.trans I.cotangentEquivIdeal.symm⟩

/-- The first exceptional layer has length at least two. It has length
two exactly at a regular point. This is the numerical regularity
criterion underlying the degree bound in Stacks 54.9.5. -/
theorem exceptional_cotangent_length (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A) :
    let I := maximalIdeal A
    let p := affineBlowupMap I
    let J := extendedBaseIdeal p (I^2)
    let j := inclusion (extendedBaseIdeal_mono p (Ideal.pow_le_pow_right (I := I) (by decide : 1 ≤ 2)))
    let K := kernel (modulePullback j (globalCoefficient J.subscheme (J.subschemeι.appTop.hom.comp (baseToGlobal p))))
    let L := Module.length A (K.obj.obj (op (⊤ : J.subscheme.Opens)))
    2 ≤ L ∧ (L = 2 ↔ IsRegularLocalRing A) := by
  intro I p J j K L
  obtain ⟨F⟩ := exceptional_cotangent_sections k dim rat
  let d := Module.finrank (ResidueField A) (CotangentSpace A)
  have length : L = (d : ℕ∞) :=
    F.length_eq.trans ((Module.length_eq_of_surjective (M := CotangentSpace A)
      (R := ResidueField A) (S := A) residue_surjective).trans (Module.length_eq_finrank _ _))
  have bound := ringKrullDim_le_spanFinrank_maximalIdeal A
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,dim] at bound
  have two : (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := rfl
  change (2 : WithBot ℕ∞) ≤ ((d : ℕ∞) : WithBot ℕ∞) at bound
  rw [length]
  refine ⟨WithBot.coe_le_coe.mp (two ▸ bound),?_⟩
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace,dim,two]
  change ((d : ℕ∞) = 2) ↔ ((↑(d : ℕ∞) : WithBot ℕ∞) = ↑(2 : ℕ∞))
  exact WithBot.coe_inj.symm

end Resolution.Lipman
