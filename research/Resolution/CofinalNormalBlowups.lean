import research.Resolution.SeparableSurfaceTransfer

/-! Normal finite covers birational to affine blowups give a cofinal family
among the proper birational models of an essentially finite type domain. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory
universe u

/-- Any proper birational model of an essentially finite type domain over
a field is dominated by a normal model finite and birational over the
blowup of a nonzero finitely generated ideal of the base. -/
theorem dominate_by_normal_finite_over_blowup (k A : Type u) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.EssFiniteType k A] {M : Scheme.{u}} [IsIntegral M]
    (q : M ⟶ Spec (.of A)) [IsProper q] (bir : Scheme.BirationalOver q (𝟙 _)) :
    ∃ (J : Ideal A) (_ : J ≠ ⊥) (_ : J.FG) (Y : Scheme.{u}) (_ : IsIntegral Y)
      (ν : Y ⟶ affineBlowup J) (r : Y ⟶ M), IsFinite ν ∧ IsProper r ∧
      Scheme.BirationalOver ν (𝟙 _) ∧ Scheme.BirationalOver r (𝟙 _) ∧
      Scheme.BirationalOver (ν ≫ affineBlowupMap J) (𝟙 _) ∧
      (r ≫ q) = (ν ≫ affineBlowupMap J) ∧ ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y) := by
  let L := FractionRing A
  have : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing k A
  have : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
  obtain ⟨g,_,w⟩ := genericPoint_on_birationalModel q bir L
  obtain ⟨J,ne,fg,it,pt,bt,lift⟩ := exists_blowup_dominating_proper_model (IsFractionRing.injective A L) q g w
  let π := affineBlowupMap J
  obtain ⟨Y,_,iy,_,ν,_,_,_,fin,_,_,_,_,_,_,bν,_,norm,_⟩ := exists_normal_finite_diagram k A A L L π bt
  obtain ⟨v,compat⟩ := exists_fraction_generic_equiv (ν ≫ π) bν L
  obtain ⟨r,pr,_,eq⟩ := lift ν v (by simpa only [Category.assoc] using compat) norm
  have cr : Scheme.BirationalOver (r ≫ q) (𝟙 _) := eq ▸ bν
  exact ⟨J,ne,fg,Y,iy,ν,r,fin,pr,birational_over_of_composite ν π bt bν,
    birational_over_of_composite r q bir cr,bν,eq,norm⟩

end Resolution.Lipman
