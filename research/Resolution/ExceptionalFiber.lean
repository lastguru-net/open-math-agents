import research.Resolution.ExceptionalThickeningTopology

/-! The closed subscheme of a model cut out by an extended ideal is its base
change to the quotient of the base. This gives the exceptional divisor its
proper structure morphism over the residue field and bounds its dimension. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
  Scheme.IdealSheafData
universe u

variable {X : Scheme.{u}} {A : Type u} [CommRing A] (p : X ⟶ Spec (.of A)) (I : Ideal A)

private theorem quotient_ker_comap :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker.comap p = extendedBaseIdeal p I := by
  exact (congrArg (fun Z : (Spec (.of A)).IdealSheafData => Z.comap p) (ker_Spec_map_mk (R := .of A) I)).trans
    (extendedBaseIdeal_eq_comap p I).symm

/-- The canonical morphism from the subscheme defined by I on a model to
Spec(A/I) exhibits it as a base change. -/
theorem extended_subscheme_isPullback :
    let J := extendedBaseIdeal p I
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    ∃ f : J.subscheme ⟶ Spec (.of (A ⧸ I)), IsPullback J.subschemeι f p i := by
  intro J i
  have hi : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have fac : i.ker ≤ (J.subschemeι ≫ p).ker :=
    le_map_iff_comap_le.mpr (quotient_ker_comap p I).le
  let f := IsClosedImmersion.lift i (J.subschemeι ≫ p) fac
  refine ⟨f,isPullback_of_isClosedImmersion _ _ _ _ (IsClosedImmersion.lift_fac _ _ _).symm ?_⟩
  rw [J.ker_subschemeι]
  exact quotient_ker_comap p I

/-- All the closed thickenings on a proper model are proper over the
corresponding quotients of the base. -/
theorem proper_extended_subscheme [IsProper p] :
    let J := extendedBaseIdeal p I
    ∃ f : J.subscheme ⟶ Spec (.of (A ⧸ I)), IsProper f ∧
      (f ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) = J.subschemeι ≫ p := by
  obtain ⟨f,h⟩ := extended_subscheme_isPullback p I
  exact ⟨f,MorphismProperty.IsStableUnderBaseChange.of_isPullback h (inferInstance : IsProper p),h.w.symm⟩

/-- Over a local ring the underlying space of the maximal-ideal subscheme is
the set-theoretic closed fiber. -/
theorem range_extended_maximal [IsLocalRing A] :
    Set.range (extendedBaseIdeal p (maximalIdeal A)).subschemeι = {x : X | p x = closedPoint A} := by
  rw [range_subschemeι,extendedBaseIdeal_eq_comap,support_comap,TopologicalSpace.Closeds.coe_preimage]
  ext x
  change p x ∈ (specIdealSheaf (maximalIdeal A)).support ↔ p x = closedPoint A
  rw [← SetLike.mem_coe,specIdealSheaf_support]
  change maximalIdeal A ≤ (p x).asIdeal ↔ p x = closedPoint A
  constructor
  · intro h
    exact PrimeSpectrum.ext ((maximalIdeal.isMaximal A).eq_of_le (p x).isPrime.ne_top h).symm
  · rintro e
    rw [e]
    exact le_rfl

/-- The maximal-ideal subscheme on a proper birational local surface model
has dimension at most one, including when its scheme structure is nonreduced. -/
theorem extended_maximal_dimension_le [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] [IsIntegral X]
    [IsProper p] (bir : Scheme.BirationalOver p (𝟙 _)) (dim : ringKrullDim A = 2) :
    topologicalKrullDim (extendedBaseIdeal p (maximalIdeal A)).subscheme ≤ 1 := by
  let j := (extendedBaseIdeal p (maximalIdeal A)).subschemeι
  let e := j.isClosedEmbedding.isEmbedding.toHomeomorph
  have h := IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph
  rw [h]
  change topologicalKrullDim (Set.range j) ≤ 1
  rw [show Set.range j = _ from range_extended_maximal p]
  exact surface_closed_fiber_dimension_le p bir dim

end Resolution.Lipman
