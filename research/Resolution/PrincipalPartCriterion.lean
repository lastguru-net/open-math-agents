import research.Resolution.RationalRegularity

/-! A finite family of rational functions represents any global principal part.
Solving such families annihilates first cohomology, with any coefficient ring. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u
attribute [local instance] nonemptyOpenInf
variable {X : Scheme.{u}} [IsIntegral X] [CompactSpace X] {A : Type u} [CommRing A] (a : A →+* Γ(X,⊤))

/-- Every global principal part can be represented on a finite affine cover by
rational functions. -/
theorem finite_principal_part_cover (b : (principalParts a).obj.obj (op ⊤)) :
    ∃ (ι : Type u) (_ : Finite ι) (_ : Nonempty ι) (V : ι → X.Opens) (_ : ∀ i, Nonempty (V i))
        (c : ι → X.functionField), (∀ x : X, ∃ i, x ∈ V i) ∧
      ∀ i, rationalClass a (V i) (c i) = moduleRes (principalParts a) le_top b := by
  classical
  have lift (x : X) : ∃ (U : X.Opens) (hx : x ∈ U) (c : X.functionField),
      @rationalClass A _ X _ a U ⟨⟨x,hx⟩⟩ c = moduleRes (principalParts a) le_top b := by
    obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have : Nonempty U := ⟨⟨x,hx⟩⟩
    obtain ⟨c,hc⟩ := rationalClass_surjective a hU (moduleRes (principalParts a) le_top b)
    exact ⟨U,hx,c,hc⟩
  choose U hx c hc using lift
  obtain ⟨F,cover⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  have covers (x : X) : ∃ i : F, x ∈ U i := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ x))
    obtain ⟨hF,hU⟩ := Set.mem_iUnion.mp hi
    exact ⟨⟨i,hF⟩,hU⟩
  have : Nonempty F := ⟨(covers (genericPoint X)).choose⟩
  exact ⟨F,inferInstance,this,fun i => U i,fun i => ⟨⟨i,hx i⟩⟩,fun i => c i,covers,fun i => hc i⟩

/-- A simultaneous rational representative for each compatible finite family implies
vanishing of the first cohomology of the structure sheaf. -/
theorem H1_zero_of_rational_families
    (lift : ∀ (ι : Type u) [Finite ι] [Nonempty ι] (V : ι → X.Opens) [∀ i, Nonempty (V i)]
      (c : ι → X.functionField), (∀ x : X, ∃ i, x ∈ V i) →
      (∀ i l, V i ⊓ V l ≤ rationalRegularLocus X (c i - c l)) →
      ∃ v, ∀ i, V i ≤ rationalRegularLocus X (v - c i)) :
    ∀ z : firstCohomology X A (structureModule X a), z = 0 := by
  classical
  let Q := principalParts a
  let e := flasque_cokernel_H1 (principalParts_exact a) (rationalFunctions_flasque a)
  intro z
  obtain ⟨q,rfl⟩ := e.surjective z
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  obtain ⟨ι,fi,ni,V,nV,c,cover,rep⟩ := finite_principal_part_cover a b
  have restricts (i : ι) {U : X.Opens} [Nonempty U] (le : U ≤ V i) :
      rationalClass a U (c i) = moduleRes Q le_top b := by
    rw [← rationalClass_res a le,rep,moduleRes_comp]
  have compat (i l : ι) : V i ⊓ V l ≤ rationalRegularLocus X (c i - c l) := by
    apply (rationalClass_zero_iff_le_regularLocus a _ _).mp
    rw [map_sub,restricts i inf_le_left,restricts l inf_le_right,sub_self]
  obtain ⟨v,hv⟩ := lift ι V c cover compat
  have unionV : iSup V = ⊤ := eq_top_iff.mpr (fun x _ => Opens.mem_iSup.mpr (cover x))
  have bv : rationalClass a ⊤ v = b := by
    apply TopCat.Sheaf.eq_of_locally_eq' (X := TopCat.of X) Q V ⊤ (fun i => homOfLE le_top) unionV.ge
    intro i
    change moduleRes Q le_top (rationalClass a ⊤ v) = _
    rw [rationalClass_res,← rep i,← sub_eq_zero,← map_sub]
    exact (rationalClass_zero_iff_le_regularLocus a _ _).mpr (hv i)
  have inRange : b ∈ LinearMap.range ((toPrincipalParts a).hom.app (op ⊤)).hom :=
    ⟨rationalSection a ⊤ v,bv⟩
  rw [(Submodule.Quotient.mk_eq_zero _).mpr inRange,map_zero]

end Resolution.Lipman
