import research.Resolution.ExceptionalLayerCohomology

/-! The canonical inclusion of the exceptional divisor into any positive
infinitesimal thickening is a homeomorphism of underlying spaces. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
universe u
variable {X : Scheme.{u}} {A : Type u} [CommRing A]

theorem inclusion_isHomeomorph_of_support_eq {I J : X.IdealSheafData}
    (h : I ≤ J) (hs : I.support = J.support) : IsHomeomorph (inclusion h) := by
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨(inclusion h).isClosedEmbedding.isEmbedding,?_⟩
  intro x
  have hx : I.subschemeι x ∈ Set.range J.subschemeι := by
    rw [J.range_subschemeι,← hs,← I.range_subschemeι]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hx
  refine ⟨y,I.subschemeι.isClosedEmbedding.injective ?_⟩
  exact (congrArg (fun (t : J.subscheme ⟶ X) => t y) (inclusion_subschemeι h)).trans hy

theorem extendedBaseIdeal_pow (p : X ⟶ Spec (.of A)) (I : Ideal A) (n : ℕ) :
    extendedBaseIdeal p (I^n) = extendedBaseIdeal p I ^ n := by
  ext1
  funext U
  change ((I^n).map (baseToGlobal p)).map (sectionRes le_top) = _
  rw [ideal_pow]
  change ((I^n).map (baseToGlobal p)).map (sectionRes le_top) =
    ((I.map (baseToGlobal p)).map (sectionRes le_top))^n
  rw [Ideal.map_pow,Ideal.map_pow]

theorem thickening_inclusion_isHomeomorph (p : X ⟶ Spec (.of A)) (I : Ideal A) {m n : ℕ}
    (h : n ≤ m) (hn : n ≠ 0) :
    IsHomeomorph (inclusion (extendedBaseIdeal_mono p (Ideal.pow_le_pow_right (I := I) h))) := by
  apply inclusion_isHomeomorph_of_support_eq
  have hm : m ≠ 0 := fun eq => hn (Nat.eq_zero_of_le_zero (eq ▸ h))
  rw [extendedBaseIdeal_pow,extendedBaseIdeal_pow,support_pow _ _ hm,support_pow _ _ hn]

end Resolution.Lipman
