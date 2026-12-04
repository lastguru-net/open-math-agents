import research.Resolution.AffineSurfaceModifications
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Coprime.Lemmas

/-! Threefolds given by a rational graph over the plane with a free coordinate. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory Polynomial
universe u

/-- The coordinate ring of the graph aY=b embeds into the fraction field by
Y ↦ b/a whenever a and b have no common nonunit factor. -/
theorem primitive_graph_embedding {A : Type u} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] (a b : A) (an : a ≠ 0) (cop : IsRelPrime a b) :
    let F := C a * X - C b
    ∃ v : AdjoinRoot F →+* FractionRing A, Function.Injective v ∧
      v.comp (AdjoinRoot.of F) = algebraMap A (FractionRing A) := by
  intro F
  let K := FractionRing A
  let i := algebraMap A K
  let y := i b / i a
  have ia : i a ≠ 0 := by simpa [i] using (IsFractionRing.injective A K).ne an
  have rel : i a * y = i b := by rw [mul_comm]; exact div_mul_cancel₀ _ ia
  have root : F.eval₂ i y = 0 := by simp [F,rel]
  let v := AdjoinRoot.lift i y root
  have prim : F.IsPrimitive := by
    intro d hd
    have h := (C_dvd_iff_dvd_coeff d F).mp hd
    apply cop
    · simpa [F,coeff_sub] using h 1
    · simpa [F,coeff_sub] using h 0
  have mapF : F.map i = C (i a) * (X - C y) := by
    simp [F,mul_sub,← C_mul,rel]
  have unitC : IsUnit (C (i a)) := (isUnit_iff_ne_zero.mpr ia).map C
  refine ⟨v,(injective_iff_map_eq_zero v).mpr ?_,AdjoinRoot.lift_comp_of root⟩
  intro u hu
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective u
  change v (AdjoinRoot.mk F g) = 0 at hu
  rw [show v = _ from rfl,AdjoinRoot.lift_mk] at hu
  apply AdjoinRoot.mk_eq_zero.mpr
  let : NormalizedGCDMonoid A := Classical.arbitrary _
  apply (prim.dvd_iff_fraction_map_dvd_fraction_map K).mpr
  rw [mapF]
  apply (associated_unit_mul_left _ _ unitC).dvd.trans
  exact dvd_iff_isRoot.mpr (by rwa [IsRoot,Polynomial.eval_map])

/-- The cylinder on aY=b over a smooth factorial surface has a proper smooth
birational model. This includes singular rational graphs. -/
theorem hasResolution_rational_graph_cylinder {A k : Type u} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [IsNoetherianRing A] [Field k] [PerfectField k]
    (s : Spec (.of A) ⟶ Spec (.of k)) [Smooth s] (dim : ringKrullDim A ≤ 2)
    (a b : A) (an : a ≠ 0) (cop : IsRelPrime a b) :
    let F := C a * X - C b
    let S := Spec (.of (AdjoinRoot F))
    let t := Spec.map (CommRingCat.ofHom (AdjoinRoot.of F))
    Scheme.HasResolution ((𝔸(PUnit.{u+1}; S) ↘ S) ≫ t ≫ s) := by
  intro F S t
  obtain ⟨v,inj,base⟩ := primitive_graph_embedding a b an cop
  exact Resolution.hasResolution_affineSpace PUnit.{u+1} (t ≫ s)
    (hasResolution_affine_surface_modification s dim v inj base)

/-- Over every perfect field, the threefold Zⁿ = XʳY with a free fourth
coordinate has a resolution for all exponents, in arbitrary characteristic. -/
theorem hasResolution_monomial_crossing_threefold (k : Type u) [Field k] [PerfectField k]
    (r n : ℕ) :
    let A := Polynomial (Polynomial k)
    let x := C (X : Polynomial k)
    let z := (X : A)
    let F := C (x^r) * X - C (z^n)
    let S := Spec (.of (AdjoinRoot F))
    let t := Spec.map (CommRingCat.ofHom (AdjoinRoot.of F))
    let s := Spec.map (CommRingCat.ofHom (algebraMap k A))
    Scheme.HasResolution ((𝔸(PUnit.{u+1}; S) ↘ S) ≫ t ≫ s) := by
  intro A x z F S t s
  have red : IsRelPrime z x := Polynomial.irreducible_X.isRelPrime_iff_not_dvd.mpr (by
    rw [Polynomial.X_dvd_iff]
    simp [x])
  have cop : IsRelPrime (x^r) (z^n) := red.symm.pow_left.pow_right
  have an : x^r ≠ 0 := pow_ne_zero _ (by simp [x])
  have ft : LocallyOfFiniteType s := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have reg : IsRegular (Spec (.of A)) := ⟨fun z => IsRegularLocalRing.of_ringEquiv
    (Spec.stalkIso (.of A) z).commRingCatIsoToRingEquiv.symm⟩
  have sm := (Scheme.smooth_iff_isRegular s).mpr reg
  have dim : ringKrullDim A ≤ 2 := by
    change ringKrullDim (Polynomial (Polynomial k)) ≤ 2
    simp [Polynomial.ringKrullDim_of_isNoetherianRing]
    decide
  exact hasResolution_rational_graph_cylinder s dim (x^r) (z^n) an cop

end Resolution.Lipman
