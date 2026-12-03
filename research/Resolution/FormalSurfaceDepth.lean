import research.Resolution.AlgebraicPointFiber
import research.Resolution.FormalDoubleLineSurface
import research.Resolution.OrdinaryDoublePoint

/-! A surface hypersurface presentation with a finite formal blowup bound
descends to every singular child on the global point blowup. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry CategoryTheory IsLocalRing MvPowerSeries TopologicalSpace Scheme.IdealSheafData
universe u

/-- The completed surface local ring has a three-variable hypersurface
presentation whose exceptional fibers become regular within this depth. -/
def HasFormalSurfaceDepth (n : ℕ) (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∃ (k : Type u) (_ : Field k) (F : Series k),
    Nonempty (AdicCompletion (maximalIdeal A) A ≃+* Surface k F) ∧ RegularFormalFibers n k F

theorem HasFormalSurfaceDepth.of_equiv {n : ℕ} {A R : Type u} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R]
    (e : A ≃+* R) (h : HasFormalSurfaceDepth n R) : HasFormalSurfaceDepth n A := by
  obtain ⟨k,_,F,⟨E⟩,depth⟩ := h
  obtain ⟨C⟩ := completion_local_equiv e
  exact ⟨k,inferInstance,F,⟨C.trans E⟩,depth⟩

theorem HasFormalSurfaceDepth.mono {A : Type u} [CommRing A] [IsLocalRing A]
    {n N : ℕ} (h : HasFormalSurfaceDepth n A) (le : n ≤ N) : HasFormalSurfaceDepth N A := by
  induction le with
  | refl => exact h
  | step _ ih =>
    obtain ⟨k,_,F,⟨E⟩,depth⟩ := ih
    exact ⟨k,inferInstance,F,⟨E⟩,RegularFormalFibers.succ _ k F depth⟩

/-- A singular Noetherian local ring with a completed three-variable
hypersurface presentation has dimension two. -/
theorem dimension_two_of_singular_formal_surface {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (sing : ¬ IsRegularLocalRing A) {k : Type u} [Field k] (F : Series k)
    (e : AdicCompletion (maximalIdeal A) A ≃+* Surface k F) : ringKrullDim A = 2 := by
  let B := AdicCompletion (maximalIdeal A) A
  let : Nontrivial (Surface k F) := ⟨⟨e 0,e 1,fun h => zero_ne_one (e.injective h)⟩⟩
  let : IsLocalRing (Surface k F) := IsLocalRing.of_surjective' e.toRingHom e.surjective
  let := isNoetherianRing_adicCompletion (maximalIdeal A)
  let := isRegularLocalRing_mvPowerSeries k 3
  have singular : ¬ IsRegularLocalRing (Surface k F) := fun h =>
    sing ((regular_completion_iff A).mp (IsRegularLocalRing.of_ringEquiv e.symm))
  have fm : F ∈ maximalIdeal (Series k) := by
    change ¬ IsUnit F
    intro unit
    have zero : surfaceProjection k F F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have mapped := unit.map (surfaceProjection k F)
    rw [zero] at mapped
    exact not_isUnit_zero mapped
  have fn : F ≠ 0 := by
    rintro rfl
    apply singular
    have bot : Ideal.span ({0} : Set (Series k)) = ⊥ := by simp
    let E := (Ideal.quotEquivOfEq bot).trans (RingEquiv.quotientBot (Series k))
    exact IsRegularLocalRing.of_ringEquiv E.symm
  have f2 : F ∈ maximalIdeal (Series k)^2 := by
    by_contra outside
    exact singular ((Singularity.Algebra.isRegularLocalRing_quotient_iff (Series k) fm fn).2.mpr outside)
  rw [← ringKrullDim_adicCompletion A,ringKrullDim_eq_of_ringEquiv e]
  exact (singular_hypersurface k fn f2).1

/-- A singular point above a global closed center with positive formal
depth has a local equation of strictly smaller depth. -/
theorem child_formal_surface_depth {X : Scheme.{u}} [IsLocallyNoetherian X] (x : X) (closed : IsClosed {x})
    {n : ℕ} (root : HasFormalSurfaceDepth (n+1) (X.presheaf.stalk x)) :
    let I := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    ∀ z : blowUp I, blowUpπ I z = x → ¬ IsRegularLocalRing ((blowUp I).presheaf.stalk z) →
      HasFormalSurfaceDepth n ((blowUp I).presheaf.stalk z) := by
  intro I z above sing
  let A := X.presheaf.stalk x
  let m := maximalIdeal A
  have := flat_fromSpecStalk x
  have localModel : IsBlowUp (I.comap (X.fromSpecStalk x)) (affineBlowUp.π m) := by
    rw [comap_fromSpecStalk_eq_specIdealSheaf,point_ideal_stalk x closed]
    exact affineBlowUp.isBlowUp m
  obtain ⟨φ,H⟩ := (blowUp.isBlowUp I).exists_isPullback_of_flat (X.fromSpecStalk x) localModel
  obtain ⟨w,hw,hc⟩ := Scheme.exists_preimage_of_isPullback H z (closedPoint A)
    (above.trans Scheme.fromSpecStalk_closedPoint.symm)
  have aboveLocal : m ≤ (affineBlowUp.π m w).asIdeal := by rw [hc]; exact le_rfl
  have := isIso_stalkMap_of_isPullback_fromSpecStalk H w
  let E := (asIso (φ.stalkMap w)).commRingCatIsoToRingEquiv
  have singular : ¬ IsRegularLocalRing ((affineBlowUp m).presheaf.stalk w) := fun reg =>
    sing (hw ▸ (IsRegularLocalRing.of_ringEquiv E.symm))
  obtain ⟨k,_,F,⟨e⟩,depth⟩ := root
  obtain ⟨y,hy,⟨C⟩⟩ := singular_algebraic_point_on_formal_fiber A k F e w aboveLocal singular
  obtain ⟨K,_,G,⟨M⟩,child⟩ := depth y hy
  have next : HasFormalSurfaceDepth n ((affineBlowUp m).presheaf.stalk w) :=
    ⟨K,inferInstance,G,⟨C.trans M⟩,child⟩
  exact hw ▸ next.of_equiv E

end Resolution.Lipman.FormalPointChart
