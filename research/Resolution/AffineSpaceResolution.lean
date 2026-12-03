import FormalConjectures.Wikipedia.ResolutionOfSingularities

/-! A proper smooth birational model extends to the relative affine space
of any finite dimension. In particular a resolution of a surface gives a
resolution of its product with the affine line over the ground field. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory Limits
universe u

set_option backward.isDefEq.respectTransparency.types false in
private theorem affineSpace_smooth_over (n : Type u) [Finite n] (S : Scheme.{u}) :
    Smooth (𝔸(n; S) ↘ S) := by
  change Smooth (pullback.fst _ _)
  refine MorphismProperty.pullback_fst (P := @Smooth.{u}) _ _ ?_
  have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
  rw [← terminal.comp_from (Spec.map (CommRingCat.ofHom MvPolynomial.C)),
    MorphismProperty.cancel_right_of_respectsIso (P := @Smooth),
    HasRingHomProperty.Spec_iff (P := @Smooth), RingHom.Smooth]
  have smooth : Algebra.Smooth (ULift.{u} ℤ) (MvPolynomial n (ULift.{u} ℤ)) := ⟨inferInstance,inferInstance⟩
  convert! smooth
  exact Algebra.algebra_ext _ _ fun _ ↦ rfl

private theorem affineSpace_dense_open (n : Type u) {X : Scheme.{u}} (U : X.Opens)
    (dense : Dense (U : Set X)) : DenseRange (AffineSpace.map n U.ι) := by
  apply (dense.preimage (AffineSpace.isOpenMap_over (n := n) X)).mono
  intro p hp
  obtain ⟨y,hy,_⟩ := Scheme.exists_preimage_of_isPullback (AffineSpace.isPullback_map (n := n) U.ι)
    p ⟨(𝔸(n; X) ↘ X) p,hp⟩ rfl
  exact ⟨y,hy⟩

private theorem affineSpace_birational (n : Type u) {X Y : Scheme.{u}} (p : Y ⟶ X)
    (h : Scheme.BirationalOver p (𝟙 X)) : Scheme.BirationalOver (AffineSpace.map n p) (𝟙 _) := by
  obtain ⟨e,he⟩ := h
  let a := AffineSpace.map n e.source.ι
  let b := AffineSpace.map n e.target.ι
  let : IsOpenImmersion a := MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := n) e.source.ι).flip inferInstance
  let : IsOpenImmersion b := MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := n) e.target.ι).flip inferInstance
  let E : 𝔸(n; e.source.toScheme) ≅ 𝔸(n; e.target.toScheme) := ((AffineSpace.functor.obj (Opposite.op n)).mapIso e.iso)
  refine ⟨⟨a.opensRange,affineSpace_dense_open n _ e.dense_source,b.opensRange,
    affineSpace_dense_open n _ e.dense_target,a.isoOpensRange.symm ≪≫ E ≪≫ b.isoOpensRange⟩,?_⟩
  have compat : (e.iso.hom ≫ e.target.ι) = (e.source.ι ≫ p) := by simpa [Scheme.PartialIso.IsOver] using he
  have mapped : (E.hom ≫ b) = (a ≫ AffineSpace.map n p) := by
    change (AffineSpace.map n e.iso.hom ≫ AffineSpace.map n e.target.ι) = _
    rw [← AffineSpace.map_comp, compat, AffineSpace.map_comp]
  change ((a.isoOpensRange.inv ≫ E.hom ≫ b.isoOpensRange.hom) ≫ b.opensRange.ι ≫ 𝟙 _) =
    (a.opensRange.ι ≫ AffineSpace.map n p)
  rw [Category.comp_id, Category.assoc a.isoOpensRange.inv,
    Category.assoc E.hom b.isoOpensRange.hom b.opensRange.ι,
    b.isoOpensRange_hom_ι, mapped, ← Category.assoc, a.isoOpensRange_inv_comp]

/-- Every resolution induces a resolution after taking a product with affine
space over the base, in any characteristic. -/
theorem hasResolution_affineSpace (n : Type u) [Finite n] {X S : Scheme.{u}} (s : X ⟶ S)
    (h : Scheme.HasResolution s) : Scheme.HasResolution ((𝔸(n; X) ↘ X) ≫ s) := by
  obtain ⟨Y,p,_,proper,smooth,bir⟩ := h
  refine ⟨𝔸(n; Y), AffineSpace.map n p, inferInstance,
    MorphismProperty.of_isPullback (P := @IsProper) (AffineSpace.isPullback_map (n := n) p).flip proper, ?_,
    affineSpace_birational n p bir⟩
  rw [← Category.assoc,AffineSpace.map_over,Category.assoc]
  let := affineSpace_smooth_over n Y
  infer_instance

end Resolution
