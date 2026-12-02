import research.Resolution.RationalFunctionSheaf
import research.Resolution.AffineTwoCocycle

/-! Čech one-cocycles of rational functions modulo regular functions
on an integral affine scheme. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u
variable {A : Type u} [CommRing A] {X : Scheme.{u}} [IsIntegral X] (a : A →+* Γ(X,⊤))

abbrev principalParts := cokernel (toRationalFunctions a)
abbrev toPrincipalParts := cokernel.π (toRationalFunctions a)

theorem principalParts_exact :
    (ShortComplex.mk (toRationalFunctions a) (toPrincipalParts a) (cokernel.condition _)).ShortExact :=
  {exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _),mono_f := rationalFunctions_mono a}

def rationalClass (U : X.Opens) [Nonempty U] :
    X.functionField →+ (principalParts a).obj.obj (op U) :=
  ((toPrincipalParts a).hom.app (op U)).hom.toAddMonoidHom.comp (rationalSection a U).toAddMonoidHom

theorem rationalClass_res {U V : X.Opens} [Nonempty U] [Nonempty V] (inc : V ≤ U) (z : X.functionField) :
    moduleRes (principalParts a) inc (rationalClass a U z) = rationalClass a V z :=
  (moduleRes_map (toPrincipalParts a) inc (rationalSection a U z)).symm.trans
    (congrArg ((toPrincipalParts a).hom.app (op V)) (rationalSection_res a inc z))

theorem rationalClass_zero_iff (U : X.Opens) [Nonempty U] (z : X.functionField) :
    rationalClass a U z = 0 ↔ ∃ t : Γ(X,U), X.germToFunctionField U t = z := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (kernel_on_opens (principalParts_exact a) U).2 (rationalSection a U z) h
    exact ⟨t,(rationalSection a U).injective ((regular_to_rational a U t).symm.trans ht)⟩
  · rintro ⟨t,rfl⟩
    change (toPrincipalParts a).hom.app _ (rationalSection a U _) = 0
    rw [← regular_to_rational]
    exact congrArg (fun (f : structureModule X a ⟶ principalParts a) => f.hom.app (op U) t)
      (cokernel.condition (toRationalFunctions a))

theorem rationalClass_surjective {U : X.Opens} [Nonempty U] (aff : IsAffineOpen U) :
    Function.Surjective (rationalClass a U) :=
  (affine_sections_surjective a _ _ (principalParts_exact a) aff).comp (rationalSection a U).surjective

attribute [local instance] nonemptyOpenInf

/-- If the alternating sum of rational lifts vanishes modulo regular
functions on triple overlaps, they split modulo regular functions on pairs. -/
theorem split_principal_parts (U : X.Opens) [Nonempty U] (aff : IsAffineOpen U) {ι : Type*} [Fintype ι]
    (f : ι → Γ(X,U)) (cover : Ideal.span (Set.range f) = ⊤) [∀ i, Nonempty (X.basicOpen (f i))]
    (c : ι → ι → X.functionField)
    (cycle : ∀ i j k, rationalClass a ((X.basicOpen (f i) ⊓ X.basicOpen (f j)) ⊓ X.basicOpen (f k))
      (c j k - c i k + c i j) = 0) :
    ∃ v : ι → X.functionField, ∀ i j,
      rationalClass a (X.basicOpen (f i) ⊓ X.basicOpen (f j)) (v i - v j) =
      rationalClass a (X.basicOpen (f i) ⊓ X.basicOpen (f j)) (c i j) := by
  classical
  let d (i j k : ι) := c j k - c i k + c i j
  have closed (i j k l : ι) : d j k l - d i k l + d i j l = d i j k := by dsimp [d]; abel
  obtain ⟨b,hb⟩ := split_affine_two_cocycle X aff f cover d closed
    (fun i j k => (rationalClass_zero_iff a _ _).mp (cycle i j k))
  let t (i j : ι) := X.germToFunctionField _ (b i j)
  by_cases nonempty : Nonempty ι
  · let r := nonempty.some
    refine ⟨fun i => c i r - t i r,fun i j => ?_⟩
    have eq := hb i j r
    change t j r - t i r + t i j = c j r - c i r + c i j at eq
    have vals : c i r - t i r - (c j r - t j r) = c i j - t i j := by linear_combination eq
    rw [vals,map_sub,(rationalClass_zero_iff a _ _).mpr ⟨b i j,rfl⟩,sub_zero]
  · exact ⟨fun _ => 0,fun i => (nonempty ⟨i⟩).elim⟩

end Resolution.Lipman
