/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
import research.Resolution.PointBlowupStalk

/-! Pullback of the residual ideal from a point blowup to the blowup
of its local ring. The stalk lemmas are from resolutionorg/hironaka at
29f3df9, from BlowUp/{Descent,FlatColon} and IdealSheaf/StalkLe. -/

noncomputable section
namespace AlgebraicGeometry.Scheme.IdealSheafData
open CategoryTheory TopologicalSpace AlgebraicGeometry
universe u

variable {X : Scheme.{u}}

/-- Off the support the stalk ideal is the unit ideal: some section of `J` over an affine
neighbourhood is a unit at `x` (Mathlib's `mem_zeroLocus_iff`, `mem_basicOpen`). -/
theorem stalkIdeal_eq_top_of_notMem_support (J : X.IdealSheafData) {x : X}
    (hx : x ∉ J.support) : J.stalkIdeal x = ⊤ := by
  obtain ⟨V, hxV⟩ := exists_affineOpens_mem x
  rw [mem_support_iff_of_mem hxV, mem_zeroLocus_iff] at hx
  push Not at hx
  obtain ⟨s, hs, hxs⟩ := hx
  rw [stalkIdeal_eq_map_germ J V hxV]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hs)
    ((Scheme.mem_basicOpen X s x hxV).mp hxs)

/-- Monotonicity of the stalk ideal. -/
theorem stalkIdeal_mono {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    I.stalkIdeal x ≤ J.stalkIdeal x := by
  obtain ⟨V, hxV⟩ := exists_affineOpens_mem x
  rw [stalkIdeal_eq_map_germ I V hxV, stalkIdeal_eq_map_germ J V hxV]
  exact Ideal.map_mono (ideal_mono h V)

/-- An ideal sheaf is bounded by another as soon as its stalk ideals are: on an affine open `V`
the stalk at the point of a maximal ideal `𝔪` of `Γ(V)` is the localization at `𝔪`, and an ideal
is determined by its localizations at the maximal ideals (`Ideal.le_of_localization_maximal`). -/
theorem le_of_stalkIdeal_le {I J : X.IdealSheafData} (h : ∀ x, I.stalkIdeal x ≤ J.stalkIdeal x) :
    I ≤ J := by
  refine le_of_iSup_eq_top (fun V : X.affineOpens => V) (iSup_affineOpens_eq_top X) fun V => ?_
  have hV : IsAffineOpen V.1 := V.2
  refine Ideal.le_of_localization_maximal fun P hP => ?_
  have hPp : P.IsPrime := hP.isPrime
  set y : PrimeSpectrum Γ(X, V) := ⟨P, hPp⟩ with hy
  have hxV : hV.fromSpec y ∈ V.1 := by
    rw [← SetLike.mem_coe, ← hV.range_fromSpec]
    exact Set.mem_range_self y
  set x := hV.fromSpec y with hx
  let _ : Algebra Γ(X, V) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxV⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) P := hV.isLocalization_stalk' y hxV
  set e := IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (X.presheaf.stalk x)
  set e' : Localization.AtPrime P →+* X.presheaf.stalk x := e.toAlgHom.toRingHom
  have key : ∀ K : Ideal Γ(X, V),
      K.map (algebraMap Γ(X, V) (X.presheaf.stalk x)) =
        (K.map (algebraMap Γ(X, V) (Localization.AtPrime P))).map e' := fun K => by
    rw [Ideal.map_map]
    congr 1
    exact RingHom.ext fun r => (e.commutes r).symm
  have hle := h x
  rw [stalkIdeal_eq_map_germ I V hxV, stalkIdeal_eq_map_germ J V hxV,
    ← TopCat.Presheaf.stalk_open_algebraMap X.presheaf ⟨x, hxV⟩, key, key] at hle
  have := Ideal.comap_mono (f := e') hle
  rwa [Ideal.comap_map_of_bijective e' e.bijective,
    Ideal.comap_map_of_bijective e' e.bijective] at this

/-- Extensionality by stalks: ideal sheaves with equal stalk ideals at every point are equal. -/
theorem ext_stalkIdeal {I J : X.IdealSheafData} (h : ∀ x, I.stalkIdeal x = J.stalkIdeal x) :
    I = J :=
  le_antisymm (le_of_stalkIdeal_le fun x => (h x).le) (le_of_stalkIdeal_le fun x => (h x).ge)

/-- The stalk of the unit ideal sheaf is the unit ideal. -/
theorem stalkIdeal_top (x : X) : (⊤ : X.IdealSheafData).stalkIdeal x = ⊤ := by
  obtain ⟨U, hx⟩ := exists_affineOpens_mem x
  rw [stalkIdeal_eq_map_germ _ U hx]
  exact Ideal.map_top _

/-- The stalk of the zero ideal sheaf is zero. -/
theorem stalkIdeal_bot (x : X) : (⊥ : X.IdealSheafData).stalkIdeal x = ⊥ := by
  refine le_bot_iff.mp (iSup₂_le fun U hx => ?_)
  rw [show (⊥ : X.IdealSheafData).ideal U = ⊥ from rfl, Ideal.map_bot]

/-- The stalk of a product is the product of the stalks. -/
theorem stalkIdeal_mul (I J : X.IdealSheafData) (x : X) :
    (I * J).stalkIdeal x = I.stalkIdeal x * J.stalkIdeal x := by
  obtain ⟨U, hx⟩ := exists_affineOpens_mem x
  rw [stalkIdeal_eq_map_germ _ U hx, stalkIdeal_eq_map_germ I U hx, stalkIdeal_eq_map_germ J U hx,
    ideal_mul, Pi.mul_apply, Ideal.map_mul]

/-- The stalk of a power is the power of the stalk. -/
theorem stalkIdeal_pow (I : X.IdealSheafData) (n : ℕ) (x : X) :
    (I ^ n).stalkIdeal x = I.stalkIdeal x ^ n := by
  obtain ⟨U, hx⟩ := exists_affineOpens_mem x
  rw [stalkIdeal_eq_map_germ _ U hx, stalkIdeal_eq_map_germ I U hx, ideal_pow, Pi.pow_apply,
    Ideal.map_pow]

/-- On a locally Noetherian scheme every ideal sheaf is finitely generated on affine opens, so the
stalk of a colon is the colon of the stalks (`ideal_colon_of_fg` of
`Hironaka.Scheme.BlowUp.Transform`, the colon commuting with localization for a finitely generated
divisor). -/
theorem stalkIdeal_colon_of_isLocallyNoetherian [IsLocallyNoetherian X] (I K : X.IdealSheafData)
    (x : X) :
    (I.colon K).stalkIdeal x =
      (I.stalkIdeal x).colon (K.stalkIdeal x : Set (X.presheaf.stalk x)) := by
  obtain ⟨U, hx⟩ := exists_affineOpens_mem x
  let _ := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  have := U.2.isLocalization_stalk ⟨x, hx⟩
  have hfg : ∀ V : X.affineOpens, (K.ideal V).FG := fun V => by
    have := IsLocallyNoetherian.component_noetherian (X := X) V
    exact IsNoetherian.noetherian (K.ideal V)
  rw [stalkIdeal_eq_map_germ _ U hx, stalkIdeal_eq_map_germ I U hx, stalkIdeal_eq_map_germ K U hx,
    ideal_colon_of_fg I K hfg U]
  exact map_colon_of_fg (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ _ (hfg U)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Scheme.IdealSheafData
universe u

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}}

/-- Extending an ideal from the coefficient ring is pullback of its
associated ideal sheaf on the spectrum. -/
theorem extendedBaseIdeal_eq_comap (p : X ⟶ Spec (.of A)) (M : Ideal A) :
    extendedBaseIdeal p M = (specIdealSheaf M).comap p := by
  apply Scheme.IdealSheafData.ext
  funext W
  rw [ideal_comap_specIdealSheaf]
  change ((M.map (baseToGlobal p)).map (sectionRes (le_top : W.val ≤ ⊤))) = M.map (sectionsHom p W.val)
  rw [Ideal.map_map]
  rfl

/-- Pullback along a morphism inducing isomorphisms on stalks commutes
with taking the ideal quotient on locally Noetherian schemes. -/
theorem colon_comap_of_stalk_iso [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : Y ⟶ X)
    (iso : ∀ y, IsIso (f.stalkMap y)) (D E : X.IdealSheafData) :
    (D.colon E).comap f = (D.comap f).colon (E.comap f) := by
  apply ext_stalkIdeal
  intro y
  rw [stalkIdeal_comap,stalkIdeal_colon_of_isLocallyNoetherian,stalkIdeal_colon_of_isLocallyNoetherian,
    stalkIdeal_comap,stalkIdeal_comap]
  exact colon_map_equiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv _ _

/-- The global residual ideal at exponent d on the blowup of a reduced
closed point. -/
abbrev pointResidualIdeal (x : X) (closed : IsClosed {x}) (I : X.IdealSheafData) (d : ℕ) :=
  let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
  let π := blowUpπ C
  (I.comap π).colon ((C^d).comap π)

/-- Pulling a global ideal through the point-blowup square extends its
stalk at the center to the actual local blowup. -/
theorem point_blowup_comap_square {x : X} {closed : IsClosed {x}}
    (I : X.IdealSheafData) :
    let A := X.presheaf.stalk x
    let m := maximalIdeal A
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    ∀ (φ : affineBlowup m ⟶ blowUp C),
      IsPullback φ (affineBlowupMap m) (blowUpπ C) (X.fromSpecStalk x) →
        (I.comap (blowUpπ C)).comap φ = extendedBaseIdeal (affineBlowupMap m) (I.stalkIdeal x) := by
  intro A m C φ H
  rw [← Scheme.IdealSheafData.comap_comp, H.w, Scheme.IdealSheafData.comap_comp,
    comap_fromSpecStalk_eq_specIdealSheaf,extendedBaseIdeal_eq_comap]

/-- Pullback identifies the global weak transform with the local one on
the point-blowup square; the exponent is arbitrary. -/
theorem point_residual_comap_square [IsLocallyNoetherian X] (x : X) (closed : IsClosed {x})
    (I : X.IdealSheafData) (d : ℕ) :
    let A := X.presheaf.stalk x
    let m := maximalIdeal A
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    ∀ (φ : affineBlowup m ⟶ blowUp C),
      IsPullback φ (affineBlowupMap m) (blowUpπ C) (X.fromSpecStalk x) →
      (pointResidualIdeal x closed I d).comap φ = residualIdealSheaf (affineBlowupMap m) (I.stalkIdeal x) (m^d) := by
  intro A m C φ H
  have : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))
  have : IsProper (affineBlowupMap m) := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have := LocallyOfFiniteType.isLocallyNoetherian (affineBlowupMap m)
  have := blowUp.isProper_π C
  have := LocallyOfFiniteType.isLocallyNoetherian (blowUpπ C)
  unfold pointResidualIdeal residualIdealSheaf
  rw [colon_comap_of_stalk_iso φ (isIso_stalkMap_of_isPullback_fromSpecStalk H),
    point_blowup_comap_square (x := x) (closed := closed) I φ H,
    point_blowup_comap_square (x := x) (closed := closed) (C^d) φ H,stalkIdeal_pow,point_ideal_stalk]

end Resolution.Lipman
