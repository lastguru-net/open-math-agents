import research.Resolution.NondoubleFiberTermination

/-! The depth bound for formal point blowups is invariant under an
isomorphism of the local hypersurface rings. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries CategoryTheory
universe u

private theorem inverse_ideal_map {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I : Ideal R} {J : Ideal S} (h : I.map e.toRingHom = J) : J.map e.symm.toRingHom = I := by
  rw [← h,Ideal.map_map,show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from RingHom.ext e.symm_apply_apply,
    Ideal.map_id]

private def blowupEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I : Ideal R} {J : Ideal S} (h : I.map e.toRingHom = J) : affineBlowUp I ≅ affineBlowUp J where
  hom := affineBlowUp.mapOfEq e.symm.toRingHom (inverse_ideal_map e h)
  inv := affineBlowUp.mapOfEq e.toRingHom h
  hom_inv_id := by
    rw [← affineBlowUp.mapOfEq_eq_comp (χ := RingHom.id _) (RingHom.ext fun a => (e.symm_apply_apply a).symm)
      h (inverse_ideal_map e h) (Ideal.map_id _),affineBlowUp.mapOfEq_id]
  inv_hom_id := by
    rw [← affineBlowUp.mapOfEq_eq_comp (χ := RingHom.id _) (RingHom.ext fun b => (e.apply_symm_apply b).symm)
      (inverse_ideal_map e h) h (Ideal.map_id _),affineBlowUp.mapOfEq_id]

private theorem equiv_above {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I : Ideal R} {J : Ideal S} (h : I.map e.toRingHom = J) (p : affineBlowUp I) :
    J ≤ (affineBlowUp.π J ((blowupEquiv e h).hom p)).asIdeal ↔ I ≤ (affineBlowUp.π I p).asIdeal := by
  have eq := congrArg (fun f : affineBlowUp I ⟶ Spec (.of S) => f p)
    (affineBlowUp.mapOfEq_π e.symm.toRingHom (inverse_ideal_map e h))
  rw [show affineBlowUp.π J ((blowupEquiv e h).hom p) = _ from eq]
  change J ≤ (affineBlowUp.π I p).asIdeal.comap e.symm.toRingHom ↔ _
  rw [← Ideal.map_le_iff_le_comap,inverse_ideal_map e h]

/-- Isomorphic centers have isomorphic exceptional fibers and local rings
at corresponding points. -/
theorem exists_blowup_point_of_equiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I : Ideal R} {J : Ideal S} (center : I.map e.toRingHom = J)
    (p : affineBlowUp I) (above : I ≤ (affineBlowUp.π I p).asIdeal) :
    ∃ y : affineBlowUp J, J ≤ (affineBlowUp.π J y).asIdeal ∧
      Nonempty ((affineBlowUp I).presheaf.stalk p ≃+* (affineBlowUp J).presheaf.stalk y) :=
  ⟨(blowupEquiv e center).hom p,(equiv_above e center p).mpr above,
    ⟨(asIso ((blowupEquiv e center).hom.stalkMap p)).commRingCatIsoToRingEquiv.symm⟩⟩

/-- A change of presentation taking one center to the other preserves each
finite bound, including over different coefficient fields. -/
theorem regular_formal_fibers_of_equiv {k K : Type u} [Field k] [Field K]
    (F : Series k) (G : Series K) (e : Surface k F ≃+* Surface K G)
    (center : (surfaceCenterIdeal k F).map e.toRingHom = surfaceCenterIdeal K G)
    (n : ℕ) (depth : RegularFormalFibers n K G) : RegularFormalFibers n k F := by
  let d := blowupEquiv e center
  have transfer (p : affineBlowUp (surfaceCenterIdeal k F)) (hp : SingularOnFiber k F p) :
      SingularOnFiber K G (d.hom p) := by
    have E := (asIso (d.hom.stalkMap p)).commRingCatIsoToRingEquiv
    exact ⟨(equiv_above e center p).mpr hp.1,fun reg => hp.2 (IsRegularLocalRing.of_ringEquiv E)⟩
  cases n with
  | zero => exact fun p hp => depth _ (transfer p hp)
  | succ n =>
    intro p hp
    obtain ⟨L,_,H,⟨E⟩,child⟩ := depth _ (transfer p hp)
    obtain ⟨C⟩ := completion_local_equiv (asIso (d.hom.stalkMap p)).commRingCatIsoToRingEquiv
    exact ⟨L,inferInstance,H,⟨C.symm.trans E⟩,child⟩

/-- Any isomorphism between nontrivial local hypersurface quotients
carries the center ideal to the center ideal. -/
theorem surface_center_of_equiv {k K : Type u} [Field k] [Field K]
    (F : Series k) (G : Series K) [IsLocalRing (Surface k F)] [IsLocalRing (Surface K G)]
    (e : Surface k F ≃+* Surface K G) :
    (surfaceCenterIdeal k F).map e.toRingHom = surfaceCenterIdeal K G := by
  rw [surfaceCenterIdeal,surfaceCenterIdeal,
    IsLocalRing.map_maximalIdeal_of_surjective (surfaceProjection k F) Ideal.Quotient.mk_surjective,
    IsLocalRing.map_maximalIdeal_of_surjective (surfaceProjection K G) Ideal.Quotient.mk_surjective]
  exact IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective

end Resolution.Lipman.FormalPointChart
