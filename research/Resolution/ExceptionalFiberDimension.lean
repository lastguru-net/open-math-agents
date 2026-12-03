import research.Resolution.ExceptionalFiber
import Mathlib.AlgebraicGeometry.Artinian

/-! A surface modification that makes the maximal ideal invertible has
no quasi-finite point over the closed point. Its exceptional fiber has
dimension exactly one. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
universe u

variable {X : Scheme.{u}} {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [IsLocalRing A] [IsIntegral X] (p : X ⟶ Spec (.of A))
    [IsProper p] (bir : Scheme.BirationalOver p (𝟙 _))

omit [IsNoetherianRing A] in
include bir in
private theorem scalarStalk_bijective_of_quasiFiniteAt (x : X) (hx : p x = closedPoint A)
    (qf : p.QuasiFiniteAt x) : Function.Bijective (scalarStalk p x) := by
  let V := p.quasiFiniteLocus
  let w : V.toScheme := ⟨x,qf⟩
  have : IsOpenImmersion (V.ι ≫ p) := openImmersion_quasiFiniteLocus p bir
  have : IsIso (V.ι.stalkMap w) := inferInstanceAs (IsIso (Scheme.Hom.stalkMap V.ι w))
  have : IsIso (p.stalkMap (V.ι w) ≫ V.ι.stalkMap w) :=
    (Scheme.Hom.stalkMap_comp V.ι p w) ▸ (inferInstance : IsIso ((V.ι ≫ p).stalkMap w))
  have : IsIso (p.stalkMap x) := IsIso.of_isIso_comp_right (p.stalkMap (V.ι w)) (V.ι.stalkMap w)
  have st : Function.Bijective (StructureSheaf.toStalk A (p x)) := by
    rw [hx]
    change Function.Bijective (StructureSheaf.toStalk (CommRingCat.of A) (closedPoint A))
    rw [← stalkClosedPointIso_inv]
    exact (stalkClosedPointIso (.of A)).commRingCatIsoToRingEquiv.symm.bijective
  have comp : scalarStalk p x = (p.stalkMap x).hom.comp (StructureSheaf.toStalk A (p x)).hom := by
    ext t
    exact (ConcreteCategory.congr_hom (p.germ_stalkMap ⊤ x trivial) ((Scheme.ΓSpecIso (.of A)).inv t)).symm
  rw [comp]
  exact (ConcreteCategory.bijective_of_isIso (p.stalkMap x)).comp st

include bir in
/-- A quasi-finite point over the closed point of a normal local surface
would identify its local ring with the original ring, forcing the maximal
ideal to be principal. -/
theorem not_quasiFiniteAt_over_surface_center (dim : ringKrullDim A = 2)
    (inv : (extendedBaseIdeal p (maximalIdeal A)).IsInvertible) (x : X) (hx : p x = closedPoint A) :
    ¬ p.QuasiFiniteAt x := by
  intro qf
  let e := RingEquiv.ofBijective (scalarStalk p x) (scalarStalk_bijective_of_quasiFiniteAt p bir x hx qf)
  obtain ⟨r,_,gen⟩ := inv.exists_mem_nonZeroDivisors_stalkIdeal_eq_span x
  rw [stalkIdeal_extendedBaseIdeal] at gen
  have g : (maximalIdeal A).map e.toRingHom = Ideal.span {r} := gen
  have back : maximalIdeal A = Ideal.span {e.symm r} := by
    have H := congrArg (Ideal.map e.symm.toRingHom) g
    have id : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := by ext t; exact e.symm_apply_apply t
    rwa [Ideal.map_map,id,Ideal.map_id,Ideal.map_span,Set.image_singleton] at H
  have nu : ¬ IsUnit (e.symm r) := by
    intro u
    exact (maximalIdeal.isMaximal A).ne_top (back.trans (Ideal.span_singleton_eq_top.mpr u))
  have low : (maximalIdeal A).height ≤ 1 := back ▸ Ideal.height_span_singleton_le_one nu
  have high : ((maximalIdeal A).height : WithBot ℕ∞) = 2 := (maximalIdeal_height_eq_ringKrullDim (R := A)).trans dim
  have bound : ((maximalIdeal A).height : WithBot ℕ∞) ≤ 1 := WithBot.coe_le_coe.mpr low
  exact (by decide : ¬ ((2 : WithBot ℕ∞) ≤ 1)) (high ▸ bound)

include bir in
/-- The nonreduced exceptional fiber has dimension exactly one whenever the
base is a normal local surface and the extended maximal ideal is invertible. -/
theorem exceptional_fiber_dimension (dim : ringKrullDim A = 2)
    (inv : (extendedBaseIdeal p (maximalIdeal A)).IsInvertible) :
    topologicalKrullDim (extendedBaseIdeal p (maximalIdeal A)).subscheme = 1 := by
  let J := extendedBaseIdeal p (maximalIdeal A)
  let E := J.subscheme
  have bound := extended_maximal_dimension_le p bir dim
  by_contra ne
  have small : topologicalKrullDim E < 1 := lt_of_le_of_ne bound ne
  have zero : topologicalKrullDim E ≤ 0 := by
    cases hd : topologicalKrullDim E with
    | bot => exact bot_le
    | coe d =>
      rw [hd] at small
      have h : d < 1 := WithBot.coe_lt_coe.mp small
      rw [Order.lt_one_iff.mp h]
      rfl
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsLocallyNoetherian E := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  have : IsLocallyArtinian E := IsLocallyArtinian.of_topologicalKrullDim_le_zero zero
  let e : E ≃ₜ (p ⁻¹' {closedPoint A}) := J.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (.setCongr (range_extended_maximal p))
  have : DiscreteTopology (p ⁻¹' {closedPoint A}) := e.symm.isEmbedding.discreteTopology
  have : DiscreteTopology (p.fiber (closedPoint A)) := (p.fiberHomeo _).isEmbedding.discreteTopology
  have sur := Scheme.surjective_of_birationalOver_id p bir
  obtain ⟨x,hx⟩ := sur (closedPoint A)
  have : DiscreteTopology (p.fiber (p x)) := hx ▸ (inferInstance : DiscreteTopology (p.fiber (closedPoint A)))
  exact not_quasiFiniteAt_over_surface_center p bir dim inv x hx
    (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _))

end Resolution.Lipman
