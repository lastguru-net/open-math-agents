/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
import research.Resolution.ColonMultiplication
import research.Resolution.DiscreteSchemeSections

/-! The strict residual colength decrease on a regular surface point
blowup, as in Stacks 0AGT. -/
noncomputable section

/- The stalk identification below is from resolutionorg/hironaka,
`Hironaka/Scheme/Smooth/SubschemeStalk.lean`, revision 29f3df9. -/
namespace AlgebraicGeometry.Scheme.IdealSheafData
open CategoryTheory IsLocalRing TopologicalSpace
universe u
variable {X : Scheme.{u}} (Z : X.IdealSheafData)

/-- The kernel of the stalk map of the closed immersion `V(Z) ⟶ X` at `z` is the stalk of `Z`
at `ι z`. -/
theorem ker_stalkMap_subschemeι (z : Z.subscheme) :
    RingHom.ker (Z.subschemeι.stalkMap z).hom = Z.stalkIdeal (Z.subschemeι z) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (Z.subschemeι z)) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have hV : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) := hU.preimage Z.subschemeι
  have hzV : z ∈ Z.subschemeι ⁻¹ᵁ U := hxU
  let := X.presheaf.algebra_section_stalk ⟨Z.subschemeι z, hxU⟩
  let := Z.subscheme.presheaf.algebra_section_stalk ⟨z, hzV⟩
  have hlocX := hU.isLocalization_stalk ⟨Z.subschemeι z, hxU⟩
  have hlocZ := hV.isLocalization_stalk ⟨z, hzV⟩
  set p := (hU.primeIdealOf ⟨Z.subschemeι z, hxU⟩).asIdeal with hp
  set q := (hV.primeIdealOf ⟨z, hzV⟩).asIdeal with hq
  set g := (Z.subschemeι.app U).hom with hg
  have hgs : Function.Surjective g := Z.subschemeι_app_surjective ⟨U, hU⟩
  have hker : RingHom.ker g = Z.ideal ⟨U, hU⟩ := Z.ker_subschemeι_app ⟨U, hU⟩
  have hcomap : q.comap g = p := by
    have h := IsAffineOpen.comap_primeIdealOf_appLE U hU (Z.subschemeι ⁻¹ᵁ U) hV le_rfl hzV
    have h' := congrArg PrimeSpectrum.asIdeal h
    rw [PrimeSpectrum.comap_asIdeal] at h'
    rw [hg, Scheme.Hom.app_eq_appLE]
    exact h'
  have hT : Submonoid.map g p.primeCompl = q.primeCompl := by
    have h := Ideal.map_primeCompl_comap_of_surjective g hgs q
    convert h using 3
    exact hcomap.symm
  have hmap : (Z.subschemeι.stalkMap z).hom =
      IsLocalization.map (Z.subscheme.presheaf.stalk z) g
        (hT.symm ▸ p.primeCompl.le_comap_map) := by
    apply IsLocalization.ringHom_ext p.primeCompl
    ext s
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.map_eq]
    exact Z.subschemeι.germ_stalkMap_apply U z hxU s
  rw [hmap, IsLocalization.ker_map (Q := Z.subscheme.presheaf.stalk z) (g := g) (M := p.primeCompl)
    (T := q.primeCompl) hT, hker,
    stalkIdeal_eq_map_germ Z ⟨U, hU⟩ hxU]
  rfl

/-- `𝒪_{V(Z),z} ≅ 𝒪_{X,ι z} / Z_{ι z}`: the stalk of the closed subscheme is the quotient of the
stalk of `X` by the stalk of the ideal sheaf. -/
noncomputable def stalkQuotientEquiv (z : Z.subscheme) :
    (X.presheaf.stalk (Z.subschemeι z) ⧸ Z.stalkIdeal (Z.subschemeι z)) ≃+*
      Z.subscheme.presheaf.stalk z :=
  (Ideal.quotEquivOfEq (ker_stalkMap_subschemeι Z z).symm).trans
    (RingHom.quotientKerEquivOfSurjective (Z.subschemeι.stalkMap_surjective z))

theorem stalkQuotientEquiv_mk (z : Z.subscheme) (a : X.presheaf.stalk (Z.subschemeι z)) :
    stalkQuotientEquiv Z z (Ideal.Quotient.mk _ a) = Z.subschemeι.stalkMap z a :=
  rfl

end AlgebraicGeometry.Scheme.IdealSheafData

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite IsLocalRing

universe u

variable {X : Scheme.{u}} {A : Type u} [CommRing A]

/-- On a discrete residual scheme the two local exceptional generators
give one injection into the divisor restriction kernel. Use the first
generator on the first chart and the second on the remaining points. -/
theorem discrete_residual_length_le_kernel (D E : X.IdealSheafData) (order : D ≤ E)
    [DiscreteTopology (D.colon E).subscheme] (fg : ∀ W : X.affineOpens, (E.ideal W).FG)
    (U V : X.affineOpens) (cover : U.val ⊔ V.val = ⊤) (aff : IsAffineOpen (U.val ⊓ V.val))
    (c d : Γ(X,⊤)) (hc : ∀ W : X.affineOpens, sectionRes (le_top : W.val ≤ ⊤) c ∈ E.ideal W)
    (hd : ∀ W : X.affineOpens, sectionRes (le_top : W.val ≤ ⊤) d ∈ E.ideal W)
    (genU : E.ideal U = Ideal.span {sectionRes le_top c})
    (genV : E.ideal V = Ideal.span {sectionRes le_top d}) (θ : A →+* Γ(X,⊤)) :
    let J := D.colon E
    let i := Scheme.IdealSheafData.inclusion order
    letI := (J.subschemeι.appTop.hom.comp θ).toAlgebra
    letI := (D.subschemeι.appTop.hom.comp θ).toAlgebra
    Module.length A Γ(J.subscheme,⊤) ≤ Module.length A (RingHom.ker i.appTop.hom) := by
  let J := D.colon E
  let i := Scheme.IdealSheafData.inclusion order
  let := (J.subschemeι.appTop.hom.comp θ).toAlgebra
  let := (D.subschemeι.appTop.hom.comp θ).toAlgebra
  obtain ⟨f,kf,hf⟩ := exists_residual_multiplier D E U V cover aff c hc order fg θ
  obtain ⟨g,kg,hg⟩ := exists_residual_multiplier D E U V cover aff d hd order fg θ
  let Z := J.subscheme
  let O := J.subschemeι ⁻¹ᵁ U.val
  let P := LinearMap.mulLeft A (discreteOpenIndicator Z O)
  let Q := LinearMap.id (R := A) (M := Γ(Z,⊤)) - P
  have resP (s) : subschemeRestrictTo J U (P s) = subschemeRestrictTo J U s := by
    change subschemeRestrictTo J U (discreteOpenIndicator Z O * s) = _
    rw [map_mul,show subschemeRestrictTo J U (discreteOpenIndicator Z O) = 1 from
      discreteOpenIndicator_restrict Z O,one_mul]
  have resQ (s) : subschemeRestrictTo J U (Q s) = 0 := by
    change subschemeRestrictTo J U (s-P s) = 0
    rw [map_sub,resP,sub_self]
  let L := f.comp P + g.comp Q
  have killed (s) : L s ∈ RingHom.ker i.appTop.hom := by
    change i.appTop (f (P s) + g (Q s)) = 0
    rw [map_add i.appTop.hom,kf,kg,add_zero]
  let K := (RingHom.ker i.appTop.hom).restrictScalars A
  let F := L.codRestrict K killed
  apply Module.length_le_of_injective F
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro s zero
  have eq : f (P s) + g (Q s) = 0 := congrArg Subtype.val zero
  have onU := congrArg (subschemeRestrictTo D U) eq
  rw [map_add,(hg _ U (.inl rfl)).1 (resQ s),add_zero,map_zero] at onU
  have pU := (hf _ U (.inl rfl)).2 genU onU
  have p : P s = 0 := discreteOpenIndicator_mul_zero Z O s pU
  have q : Q s = s := by change s - P s = s; rw [p,sub_zero]
  rw [p,map_zero,zero_add,q] at eq
  have sV := (hg s V (.inr rfl)).2 genV (by rw [eq,map_zero])
  have sU := (resP s).symm.trans pU
  have cov : (J.subschemeι ⁻¹ᵁ U.val) ⊔ (J.subschemeι ⁻¹ᵁ V.val) = ⊤ := by
    rw [← Scheme.Hom.preimage_sup,cover,Scheme.Hom.preimage_top]
  exact TopCat.Sheaf.eq_of_locally_eq₂ (X := TopCat.of Z) Z.sheaf
    (homOfLE (le_top : J.subschemeι ⁻¹ᵁ U.val ≤ ⊤)) (homOfLE (le_top : J.subschemeι ⁻¹ᵁ V.val ≤ ⊤))
    cov.ge s 0 (sU.trans (map_zero (subschemeRestrictTo J U)).symm)
      (sV.trans (map_zero (subschemeRestrictTo J V)).symm)

/-- Length of the local quotient measured over the ambient local ring
equals the length of the residual local ring over itself. -/
theorem subscheme_stalk_quotient_length (J : X.IdealSheafData) (z : J.subscheme) :
    Module.length (X.presheaf.stalk (J.subschemeι z))
      (X.presheaf.stalk (J.subschemeι z) ⧸ J.stalkIdeal (J.subschemeι z)) =
      Module.length (J.subscheme.presheaf.stalk z) (J.subscheme.presheaf.stalk z) := by
  let R := X.presheaf.stalk (J.subschemeι z)
  let S := J.subscheme.presheaf.stalk z
  let := (J.subschemeι.stalkMap z).hom.toAlgebra
  let e : (R ⧸ J.stalkIdeal (J.subschemeι z)) →ₐ[R] S :=
    ⟨(J.stalkQuotientEquiv z).toRingHom,J.stalkQuotientEquiv_mk z⟩
  let l := (AlgEquiv.ofBijective e (J.stalkQuotientEquiv z).bijective).toLinearEquiv
  exact l.length_eq.trans (Module.length_eq_of_surjective (M := S) (J.subschemeι.stalkMap_surjective z))

set_option maxHeartbeats 1000000 in
/-- The two inequalities of Stacks 0AGT for the blowup of a regular local surface.
The sum uses the lengths of the ambient local rings modulo the weak transform. -/
theorem regular_point_residual_colength [IsRegularLocalRing A] (dim : ringKrullDim A = 2)
    (M : Ideal A) {n d : ℕ} (contains : maximalIdeal A ^ n ≤ M) (small : M ≤ maximalIdeal A)
    (pos : 0 < d)
    (order : extendedBaseIdeal (affineBlowupMap (maximalIdeal A)) M ≤
      extendedBaseIdeal (affineBlowupMap (maximalIdeal A)) (maximalIdeal A ^ d))
    (maximal : ¬ extendedBaseIdeal (affineBlowupMap (maximalIdeal A)) M ≤
      extendedBaseIdeal (affineBlowupMap (maximalIdeal A)) (maximalIdeal A ^ (d+1))) :
    let m := maximalIdeal A
    let X := affineBlowup m
    let p := affineBlowupMap m
    let J := residualIdealSheaf p M (m^d)
    letI := (J.subschemeι.appTop.hom.comp (baseToGlobal p)).toAlgebra
    Module.length A Γ(J.subscheme,⊤) < Module.length A (A ⧸ M) ∧
      ∀ _ : Fintype J.subscheme,
        (∑ z : J.subscheme, Module.length (X.presheaf.stalk (J.subschemeι z))
          (X.presheaf.stalk (J.subschemeι z) ⧸ J.stalkIdeal (J.subschemeι z))) ≤
          Module.length A Γ(J.subscheme,⊤) := by
  let m := maximalIdeal A
  let p := affineBlowupMap m
  let E := extendedBaseIdeal p (m^d)
  let D := extendedBaseIdeal p M
  let J := D.colon E
  let θ := baseToGlobal p
  let := (J.subschemeι.appTop.hom.comp θ).toAlgebra
  let := (D.subschemeι.appTop.hom.comp θ).toAlgebra
  obtain ⟨_,disc,_,_⟩ := regular_point_residual_finite dim M contains order maximal
  have : DiscreteTopology J.subscheme := disc
  obtain ⟨a,b,gen,-⟩ := regular_surface_maximalIdeal_generators dim
  obtain ⟨U,V,cover,aff,genU,genV⟩ := point_blowup_exceptional_generating_cover a b gen d
  have mem (v : m) (W : (affineBlowup m).affineOpens) :
      sectionRes (le_top : W.val ≤ ⊤) (θ (v.val^d)) ∈ E.ideal W :=
    Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem θ (Ideal.pow_mem_pow v.property _))
  have fg (W : (affineBlowup m).affineOpens) : (E.ideal W).FG :=
    Ideal.FG.map (Ideal.FG.map (IsNoetherian.noetherian (m^d)) θ) (sectionRes (le_top : W.val ≤ ⊤))
  constructor
  · have lower := discrete_residual_length_le_kernel (X := affineBlowup m) (A := A) D E order fg
      U V cover aff (θ (a.val^d)) (θ (b.val^d)) (mem a) (mem b) genU genV θ
    have upper := exceptional_restriction_kernel_length_lt (A := A) (M := M) (d := d) dim contains small pos.ne' order
    exact lt_of_le_of_lt lower upper
  · intro inst
    simp_rw [subscheme_stalk_quotient_length]
    exact sum_local_lengths_le_global J.subscheme (J.subschemeι.appTop.hom.comp θ)

end Resolution.Lipman
