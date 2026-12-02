import research.Resolution.ResidualColength

/-! The weak transform and the decrease used in surface principalization
(Stacks Project, Lemma 54.3.5). -/
noncomputable section

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
universe u

variable {A : Type u} [CommRing A]

set_option maxHeartbeats 600000 in
/-- For every point-supported ideal in a regular local surface, choose its
exceptional order, factor the extended ideal, and strictly decrease the
total colength of the remaining closed points. -/
theorem regular_point_weak_transform [IsRegularLocalRing A] (dim : ringKrullDim A = 2)
    (M : Ideal A) {n : ℕ} (contains : maximalIdeal A ^ n ≤ M) (small : M ≤ maximalIdeal A) :
    let m := maximalIdeal A
    let X := affineBlowup m
    let p := affineBlowupMap m
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧
      (∀ e : ℕ, extendedBaseIdeal p M ≤ extendedBaseIdeal p (m^e) → e ≤ d) ∧
      let E := extendedBaseIdeal p (m^d)
      let J := residualIdealSheaf p M (m^d)
      letI := (J.subschemeι.appTop.hom.comp (baseToGlobal p)).toAlgebra
      J * E = extendedBaseIdeal p M ∧ (J.support : Set X).Finite ∧
        (∀ x ∈ J.support, IsClosed ({x} : Set X)) ∧ ∃ _ : Fintype J.subscheme,
          (∑ z : J.subscheme, Module.length (X.presheaf.stalk (J.subschemeι z))
            (X.presheaf.stalk (J.subschemeι z) ⧸ J.stalkIdeal (J.subschemeι z))) ≤
              Module.length A Γ(J.subscheme,⊤) ∧ Module.length A Γ(J.subscheme,⊤) < Module.length A (A ⧸ M) := by
  let m := maximalIdeal A
  let p := affineBlowupMap m
  obtain ⟨d,pos,bound,order,maximal⟩ := regular_point_exceptional_order dim contains small
  have next : ¬ extendedBaseIdeal p M ≤ extendedBaseIdeal p (m^(d+1)) :=
    fun h => (Nat.not_succ_le_self d) (maximal _ h)
  let E := extendedBaseIdeal p (m^d)
  let J := residualIdealSheaf p M (m^d)
  obtain ⟨finite,_,support,closed⟩ := regular_point_residual_finite dim M contains order next
  obtain ⟨strict,sum⟩ := regular_point_residual_colength dim M contains small pos order next
  obtain ⟨a,b,gen,-⟩ := regular_surface_maximalIdeal_generators dim
  obtain ⟨U,V,cover,_,genU,genV⟩ := point_blowup_exceptional_generating_cover a b gen d
  have fg (W : (affineBlowup m).affineOpens) : (E.ideal W).FG :=
    Ideal.FG.map (Ideal.FG.map (IsNoetherian.noetherian (m^d)) (baseToGlobal p)) (sectionRes (le_top : W.val ≤ ⊤))
  have factor := colon_mul_eq_of_principal_cover (extendedBaseIdeal p M) E order fg U V cover _ _ genU genV
  let F : Fintype J.subscheme := Fintype.ofFinite _
  exact ⟨d,pos,bound,maximal,factor,support,closed,F,sum F,strict⟩

end Resolution.Lipman
