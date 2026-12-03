import research.Resolution.RationalReductionNumber
import Mathlib.Algebra.Module.Submodule.Union

/-! Two ordinary blowup charts cover a surface blowup over an infinite
field. The denominators generate the exceptional ideal on the whole model. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Scheme.IdealSheafData
universe u

variable {A : Type u} [CommRing A]

/-- The degree-one standard open with denominator a on the blowup of I. -/
abbrev linearBlowupChartOpen (I : Ideal A) (a : I) : (affineBlowup I).Opens :=
  Proj.basicOpen (ReesAlgebra.homogeneousPart I) (ReesAlgebra.degreeOne I a)

/-- Over an infinite field, a finite set on a blowup is contained in the
chart of a single element of the center ideal. -/
theorem finite_points_in_linear_blowup_chart (k : Type u) [Field k] [Infinite k] [Algebra k A]
    (I : Ideal A) (S : Set (affineBlowup I)) (finite : S.Finite) :
    ∃ a : I, S ⊆ linearBlowupChartOpen I a := by
  classical
  have : Finite S := finite.to_subtype
  let L : I →ₗ[A] reesAlgebra I :=
    { toFun := ReesAlgebra.degreeOne I
      map_add' := fun a b => Subtype.ext ((Polynomial.monomial 1).map_add a.val b.val)
      map_smul' := fun t a => Subtype.ext ((Polynomial.monomial 1).map_smul t a.val) }
  let P (x : S) : Submodule k I := ((x.val.asHomogeneousIdeal.toIdeal.restrictScalars A).comap L).restrictScalars k
  obtain ⟨a,avoids⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P (by
    intro x h
    obtain ⟨b,hb⟩ := Opens.mem_iSup.mp ((affineBlowup_iSup_basicOpen I).ge (Set.mem_univ x.val))
    exact hb (show b ∈ P x from h ▸ Submodule.mem_top))
  exact ⟨a,fun x hx => avoids ⟨x,hx⟩⟩

/-- Two degree-one charts cover the blowup of a two-dimensional local
domain over an infinite field. -/
theorem two_linear_surface_blowup_charts (k : Type u) [Field k] [Infinite k] [Algebra k A]
    [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] (dim : ringKrullDim A = 2)
    (I : Ideal A) (ne : I ≠ ⊥) : ∃ a b : I, linearBlowupChartOpen I a ⊔ linearBlowupChartOpen I b = ⊤ := by
  obtain ⟨t,mt,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let π := affineBlowupMap I
  have := Resolution.affineBlowup_integral I ⟨t,mt⟩ nt
  have bir := Resolution.affineBlowup_birational I ⟨t,mt⟩ nt
  have : IsProper π := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : IsNoetherian (affineBlowup I) := {}
  obtain ⟨_,_,⟨a,rfl⟩,⟨b,rfl⟩,cover⟩ := two_opens_of_closed_fiber_curve π
    (fun U => ∃ a : I, linearBlowupChartOpen I a = U) (fun S fin => by
      obtain ⟨a,inside⟩ := finite_points_in_linear_blowup_chart k I S fin
      exact ⟨_,⟨a,rfl⟩,inside⟩) (surface_closed_fiber_dimension_le π bir dim)
  exact ⟨a,b,cover⟩

/-- On charts whose denominators belong to Q, the extensions of Q and
the blowup center agree. -/
private theorem equal_stalk_on_linear_chart (I Q : Ideal A) (inside : Q ≤ I) (a : I) (ha : a.val ∈ Q)
    (x : affineBlowup I) (hx : x ∈ linearBlowupChartOpen I a) :
    (extendedBaseIdeal (affineBlowupMap I) Q).stalkIdeal x =
      (extendedBaseIdeal (affineBlowupMap I) I).stalkIdeal x := by
  let j := affineBlowupChartι I a
  have inRange : x ∈ j.opensRange := by
    change x ∈ (Proj.awayι _ _ _ _).opensRange
    rwa [Proj.opensRange_awayι]
  obtain ⟨y,rfl⟩ := inRange
  let f := ReesAlgebra.coefficientToChart I a
  have eq : Q.map f = I.map f := by
    refine le_antisymm (Ideal.map_mono inside) ?_
    rw [ReesAlgebra.map_ideal_coefficientToChart]
    exact Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem f ha)
  have chart (J : Ideal A) :
      (extendedBaseIdeal (affineBlowupMap I) J).comap j = specIdealSheaf (J.map f) := by
    rw [extendedBaseIdeal_eq_comap,← comap_comp,affineBlowupChartι_map]
    exact comap_ofIdealTop_Spec_map _ _
  have pulled := congrArg (fun Z => Z.stalkIdeal y) ((chart Q).trans ((congrArg specIdealSheaf eq).trans (chart I).symm))
  simp only [stalkIdeal_comap] at pulled
  let e := (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
  have eq' := congrArg (Ideal.map e.symm.toRingHom) pulled
  simpa only [Ideal.map_map,show e.symm.toRingHom.comp (j.stalkMap y).hom = RingHom.id _ from e.symm_comp,
    Ideal.map_id] using eq'

/-- The maximal ideal of a rational algebraic surface singularity over an
infinite field has a two-generated reduction of reduction number at most one. -/
theorem exists_two_generator_rational_reduction (k : Type u) [Field k] [Infinite k] [Algebra k A]
    [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra.EssFiniteType k A]
    (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A) :
    ∃ a b : maximalIdeal A, ∀ n : ℕ, (maximalIdeal A)^(n+1) =
      (Ideal.span {a.val,b.val})^n * maximalIdeal A := by
  let m := maximalIdeal A
  let π := affineBlowupMap m
  have ne : m ≠ ⊥ := fun h => (by decide : (0 : WithBot ℕ∞) ≠ 2)
    ((ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr h)).symm.trans dim)
  obtain ⟨t,mt,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have := Resolution.affineBlowup_integral m ⟨t,mt⟩ nt
  have : IsProper π := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have bir := Resolution.affineBlowup_birational m ⟨t,mt⟩ nt
  have inv : (extendedBaseIdeal π m).IsInvertible := by
    rw [extendedBaseIdeal_eq_comap]
    exact (affineBlowupMap_isBlowUp _).admissible
  obtain ⟨a,b,cover⟩ := two_linear_surface_blowup_charts k dim m ne
  let Q : Ideal A := Ideal.span {a.val,b.val}
  have inside : Q ≤ m := Ideal.span_le.mpr (by simp [Set.insert_subset_iff])
  refine ⟨a,b,maximal_powers_of_equal_extension π bir inv
    (rat π bir (normal_rational_surface_blowup k dim rat))
    (two_affines_finite_over_surface_blowup dim m (𝟙 _) (by simpa using bir)) Q inside ?_⟩
  apply ext_stalkIdeal
  intro x
  rcases (show x ∈ linearBlowupChartOpen m a ⊔ linearBlowupChartOpen m b from cover ▸ Set.mem_univ x) with h | h
  · exact equal_stalk_on_linear_chart m Q inside a (Ideal.subset_span (by simp)) x h
  · exact equal_stalk_on_linear_chart m Q inside b (Ideal.subset_span (by simp)) x h

end Resolution.Lipman
