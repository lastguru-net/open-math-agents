import research.Resolution.OrdinaryDoublePointResolution

/-! Finitely many isolated singular points that are individually resolved by
one point blowup can be resolved successively on the entire variety. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry IsLocalRing CategoryTheory TopologicalSpace Scheme.IdealSheafData
open Lipman Lipman.FormalPointChart
universe u

private theorem regular_point_fiber_of_equiv {A R : Type u} [CommRing A] [CommRing R] [IsLocalRing A] [IsLocalRing R]
    (e : A ≃+* R) (h : RegularPointBlowupFibers 0 R) : RegularPointBlowupFibers 0 A := by
  intro p hp
  obtain ⟨y,hy,⟨E⟩⟩ := exists_blowup_point_of_equiv e (map_maximalIdeal_of_surjective e.toRingHom e.surjective) p hp
  have := h y hy
  exact IsRegularLocalRing.of_ringEquiv E.symm

/-- Away from its center a blowup is injective on points. -/
theorem injective_off_blowup_center {X : Scheme.{u}} (I : X.IdealSheafData) :
    Set.InjOn (blowUpπ I) ((blowUpπ I) ⁻¹' (I.support.compl : Set X)) := by
  let p := blowUpπ I
  let O := I.support.compl
  have := blowUp.isIso_π_restrict_compl_support I
  let j := (p ⁻¹ᵁ O).ι
  have : IsOpenImmersion (j ≫ p) := by
    change IsOpenImmersion ((p ⁻¹ᵁ O).ι ≫ p)
    rw [← morphismRestrict_ι]
    infer_instance
  intro z hz w hw eq
  let z' : (p ⁻¹ᵁ O).toScheme := ⟨z,hz⟩
  let w' : (p ⁻¹ᵁ O).toScheme := ⟨w,hw⟩
  exact congrArg j ((j ≫ p).isEmbedding.injective (show (j ≫ p) z' = (j ≫ p) w' from eq))

/-- A resolution of a proper birational model resolves the base. -/
theorem hasResolution_after_proper_birational {X Y : Scheme.{u}} {k : Type u} [Field k]
    (s : X ⟶ Spec (.of k)) (p : Y ⟶ X) [IsProper p] (b : Scheme.BirationalOver p (𝟙 X))
    (h : Scheme.HasResolution (p ≫ s)) : Scheme.HasResolution s := by
  obtain ⟨Z,r,integ,proper,smooth,⟨e,he⟩⟩ := h
  refine ⟨Z,r ≫ p,integ,inferInstance,by rwa [Category.assoc],?_⟩
  apply Scheme.BirationalOver.trans (sY := p) _ b
  exact ⟨e,by simpa only [Scheme.PartialIso.IsOver,Category.comp_id,Category.assoc,Category.id_comp]
    using congrArg (fun f => f ≫ p) he⟩

/-- Finite isolated singularities admit a global resolution if the blowup of
each singular local ring is regular over its closed point. -/
theorem hasResolution_of_isolated_point_blowups (k : Type u) [Field k] [PerfectField k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s]
    (finite : {x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x)}.Finite)
    (localData : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) →
      IsClosed {x} ∧ RegularPointBlowupFibers 0 (X.presheaf.stalk x)) : Scheme.HasResolution s := by
  classical
  generalize count : {x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x)}.ncard = n
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    let bad : Set X := {x | ¬ IsRegularLocalRing (X.presheaf.stalk x)}
    by_cases empty : bad = ∅
    · have reg : IsRegular X := ⟨fun y => by
        by_contra sing
        have mem : y ∈ bad := sing
        rw [empty] at mem
        exact mem⟩
      let := (Scheme.smooth_iff_isRegular s).mpr reg
      exact Scheme.hasResolution_of_smooth s
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
    obtain ⟨closed,one⟩ := localData x hx
    let := LocallyOfFiniteType.isLocallyNoetherian s
    let I := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    let p := blowUpπ I
    have outside (z : blowUp I) : p z ≠ x ↔ p z ∈ (I.support.compl : Set X) := by
      rw [Closeds.coe_compl,coe_support_vanishingIdeal]
      rfl
    have dense : Dense (I.support.compl : Set X) := by
      apply IsOpen.dense I.support.compl.isOpen
      refine ⟨genericPoint X,?_⟩
      rw [Closeds.coe_compl,coe_support_vanishingIdeal]
      rintro (rfl : genericPoint X = x)
      apply hx
      change IsRegularLocalRing X.functionField
      infer_instance
    obtain ⟨integ,bir⟩ := integral_blowup_of_dense_complement I dense
    have prop := blowUp.isProper_π I
    let bad' : Set (blowUp I) := {z | ¬ IsRegularLocalRing ((blowUp I).presheaf.stalk z)}
    have avoids (z) (hz : z ∈ bad') : p z ≠ x :=
      fun center => hz (regular_over_global_point_of_local_blowup x closed one z center)
    have image (z) (hz : z ∈ bad') : p z ∈ bad := by
      have := stalkMap_isIso_off_blowup_center I z ((outside z).mp (avoids z hz))
      intro reg
      exact hz (IsRegularLocalRing.of_ringEquiv (asIso (p.stalkMap z)).commRingCatIsoToRingEquiv)
    have inj : Set.InjOn p bad' := (injective_off_blowup_center I).mono (fun z hz => (outside z).mp (avoids z hz))
    have sub : p '' bad' ⊆ bad \ {x} := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨image z hz,avoids z hz⟩
    have fin : bad'.Finite := Set.Finite.of_finite_image (finite.sdiff.subset sub) inj
    have lt : bad'.ncard < n := by
      rw [← count,← inj.ncard_image]
      exact (Set.ncard_le_ncard sub finite.sdiff).trans_lt (Set.ncard_sdiff_singleton_lt_of_mem hx finite)
    apply hasResolution_after_proper_birational s p bir
    apply ih bad'.ncard lt (p ≫ s) fin _ rfl
    intro z hz
    obtain ⟨cl,reg⟩ := localData _ (image z hz)
    have off := (outside z).mp (avoids z hz)
    have unique : p ⁻¹' ({p z} : Set X) = {z} := by
      ext w
      change p w = p z ↔ w = z
      exact ⟨fun eq => injective_off_blowup_center I (show p w ∈ (I.support.compl : Set X) by rw [eq]; exact off) off eq,fun eq => congrArg p eq⟩
    have := stalkMap_isIso_off_blowup_center I z off
    exact ⟨unique ▸ cl.preimage p.continuous,
      regular_point_fiber_of_equiv (asIso (p.stalkMap z)).commRingCatIsoToRingEquiv.symm reg⟩

/-- The exact resolution predicate for an integral variety whose singularities
are finitely many closed ordinary surface double points. -/
theorem hasResolution_of_finitely_many_ordinary_double_points (k : Type u) [Field k] [PerfectField k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s]
    (finite : {x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x)}.Finite)
    (ordinary : ∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) →
      IsClosed {x} ∧ ∃ (K : Type u) (_ : Field K) (_ : PerfectField K) (F : Series K) (q : TernaryConicCoefficients K),
        Nonempty (AdicCompletion (R := X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x) ≃+* Surface K F) ∧
        MvPowerSeries.truncTotal 3 F = q.equation ∧ q.form.radical = ⊥) : Scheme.HasResolution s := by
  let := LocallyOfFiniteType.isLocallyNoetherian s
  apply hasResolution_of_isolated_point_blowups k s finite
  intro x hx
  obtain ⟨closed,K,_,_,F,q,⟨e⟩,init,smooth⟩ := ordinary x hx
  exact ⟨closed,regular_point_blowup_of_ordinary_double_point _ K F q e init smooth⟩

end Resolution
