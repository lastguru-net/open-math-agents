import research.Resolution.FiniteSupportSections

/-! Local lengths of a discrete residual scheme as in Stacks 0AGT. -/
noncomputable section

namespace Resolution.Lipman

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

variable (Z : Scheme.{u}) [DiscreteTopology Z]

/-- On a discrete scheme, evaluating germs identifies the ring of global
functions with the product of its local rings. -/
def discreteSchemeSectionsEquiv :
    Γ(Z,⊤) ≃+* (∀ z : Z, Z.presheaf.stalk z) := by
  let e := RingHom.pi (fun z : Z => (Z.presheaf.germ ⊤ z trivial).hom)
  refine RingEquiv.ofBijective e ⟨?_,?_⟩
  · intro s t eq
    exact TopCat.Presheaf.section_ext Z.sheaf ⊤ s t (fun z _ => congrFun eq z)
  · intro t
    choose V hv s hs using fun z => Z.presheaf.exists_germ_eq (t z)
    let U (z : Z) : Z.Opens := ⟨{z},isOpen_discrete _⟩
    have self (z : Z) : z ∈ U z := rfl
    have inc (z : Z) : U z ≤ V z := fun x hx => (show x = z from hx) ▸ hv z
    let r (z : Z) := Z.presheaf.map (homOfLE (inc z)).op (s z)
    have gr (z : Z) : Z.presheaf.germ (U z) z (self z) (r z) = t z :=
      (Z.presheaf.germ_res_apply (homOfLE (inc z)) z (self z) (s z)).trans (hs z)
    have compatible : TopCat.Presheaf.IsCompatible Z.presheaf U r := by
      intro i j
      apply TopCat.Presheaf.section_ext Z.sheaf
      intro x hx
      have eq : i = j := (show x = i from hx.1).symm.trans hx.2
      subst j
      rfl
    obtain ⟨g,hg,-⟩ := Z.sheaf.existsUnique_gluing' U ⊤ (fun i => homOfLE le_top)
      (fun z _ => Opens.mem_iSup.mpr ⟨z,self z⟩) r compatible
    refine ⟨g,funext (fun z => ?_)⟩
    exact (Z.presheaf.germ_res_apply (homOfLE (le_top : U z ≤ ⊤)) z (self z) g).symm.trans
      ((congrArg (Z.presheaf.germ (U z) z (self z)) (hg z)).trans (gr z))

@[simp] theorem discreteSchemeSectionsEquiv_apply (s : Γ(Z,⊤)) (z : Z) :
    discreteSchemeSectionsEquiv Z s z = Z.presheaf.germ ⊤ z trivial s := rfl

/-- The idempotent equal to one on the given open and zero elsewhere. -/
def discreteOpenIndicator (U : Z.Opens) : Γ(Z,⊤) := by
  classical
  exact (discreteSchemeSectionsEquiv Z).symm (fun z => if z ∈ U then 1 else 0)

private theorem germ_indicator (U : Z.Opens) (z : Z) [Decidable (z ∈ U)] :
    Z.presheaf.germ ⊤ z trivial (discreteOpenIndicator Z U) = if z ∈ U then 1 else 0 := by
  classical
  convert congrFun ((discreteSchemeSectionsEquiv Z).apply_symm_apply (fun x : Z => if x ∈ U then 1 else 0)) z using 1
  · rfl
  · by_cases h : z ∈ U <;> simp [h]

theorem discreteOpenIndicator_restrict (U : Z.Opens) :
    Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (discreteOpenIndicator Z U) = 1 := by
  classical
  apply TopCat.Presheaf.section_ext Z.sheaf
  intro z hz
  refine (Z.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) z hz (discreteOpenIndicator Z U)).trans ?_
  exact (germ_indicator Z U z).trans ((if_pos hz).trans (map_one (Z.presheaf.germ U z hz).hom).symm)

/-- A function obtained by multiplying by the indicator is determined by
its restriction to that open. -/
theorem discreteOpenIndicator_mul_zero (U : Z.Opens) (s : Γ(Z,⊤))
    (h : Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (discreteOpenIndicator Z U * s) = 0) :
    discreteOpenIndicator Z U * s = 0 := by
  classical
  apply TopCat.Presheaf.section_ext Z.sheaf
  intro z _
  change (Z.presheaf.germ ⊤ z trivial).hom (discreteOpenIndicator Z U * s) = (Z.presheaf.germ ⊤ z trivial).hom 0
  by_cases hz : z ∈ U
  · refine (Z.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) z hz (discreteOpenIndicator Z U * s)).symm.trans ?_
    rw [h,map_zero (Z.presheaf.germ U z hz).hom,map_zero]
  · rw [map_mul,show (Z.presheaf.germ ⊤ z trivial).hom (discreteOpenIndicator Z U) = 0 from
          (germ_indicator Z U z).trans (if_neg hz),zero_mul,map_zero]

/-- Each stalk is measured over its own local ring. Forgetting scalars to
the base can only increase the sum of those lengths. -/
theorem sum_local_lengths_le_global [Fintype Z] {A : Type u} [CommRing A] (θ : A →+* Γ(Z,⊤)) :
    letI := θ.toAlgebra
    ∑ z : Z, Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z) ≤ Module.length A Γ(Z,⊤) := by
  let := θ.toAlgebra
  let alg (z : Z) := ((Z.presheaf.germ ⊤ z trivial).hom.comp θ).toAlgebra
  let e : Γ(Z,⊤) →ₐ[A] (∀ z : Z, Z.presheaf.stalk z) :=
    ⟨(discreteSchemeSectionsEquiv Z).toRingHom, fun _ => rfl⟩
  let l := (AlgEquiv.ofBijective e (discreteSchemeSectionsEquiv Z).bijective).toLinearEquiv
  rw [l.length_eq,Module.length_pi_of_fintype]
  apply Finset.sum_le_sum
  intro z _
  let P := (⊤ : Submodule (Z.presheaf.stalk z) (Z.presheaf.stalk z))
  have h := Submodule.length_le_length_restrictScalars A P
  rw [show Module.length (Z.presheaf.stalk z) P = _ from Module.length_top] at h
  exact h.trans (Module.length_le_of_injective (P.restrictScalars A).subtype Subtype.val_injective)

end Resolution.Lipman
