import research.Resolution.GlobalIdealBlowup
import Mathlib.RingTheory.FractionalIdeal.Operations

/-! Finite birational maps of affine schemes as blowups. A finite birational
model of an affine closed subscheme also embeds in a blowup of the ambient
scheme, using one denominator for its ring of functions. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory Polynomial
universe u

/-- If every degree-one generator has square divisible in the Rees algebra
by a fixed generator, its chart is the entire blowup. -/
theorem affineBlowUp_chart_isIso_of_square_relation {R : Type u} [CommRing R] (I : Ideal R) (c : I)
    (divides : ∀ a : I, ∃ t : I, (a : R)*(a : R) = (c : R)*(t : R)) :
    IsIso (affineBlowUp.chart I c) := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply eq_top_iff.mpr
  intro p _
  obtain ⟨a,ha⟩ := affineBlowUp.exists_mem_opensRange_chart I p
  rw [affineBlowUp.opensRange_chart,Proj.mem_basicOpen] at ha ⊢
  intro hc
  obtain ⟨t,rel⟩ := divides a
  let g := reesAlgebra.degreeOne I
  have eq : g a * g a = g c * g t := by
    apply Subtype.ext
    change monomial 1 (a : R) * monomial 1 (a : R) = monomial 1 (c : R) * monomial 1 (t : R)
    simp only [monomial_mul_monomial,rel]
  have mem : g a * g a ∈ p.asHomogeneousIdeal.toIdeal := by
    rw [eq]
    exact Ideal.mul_mem_right _ _ hc
  exact ha (p.isPrime.mem_or_mem mem |>.elim id id)

private theorem chart_surjection_of_common_denominator {R B : Type u} [CommRing R] [CommRing B] [IsDomain B]
    (ι : R →+* B) (c : R) (nonzero : ι c ≠ 0) (clears : ∀ b : B, ∃ a : R, ι a = ι c * b) :
    let I := (Ideal.span {ι c}).comap ι
    ∃ (_hc : c ∈ I) (δ : affineBlowUpAlgebra I c →+* B),
      Function.Surjective δ ∧ δ.comp (algebraMap R _) = ι := by
  intro I
  have hc : c ∈ I := Ideal.mem_span_singleton_self _
  have mapped : I.map ι = Ideal.span {ι c} := by
    apply le_antisymm (Ideal.map_comap_le)
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem ι hc)
  let δ := affineBlowUpAlgebra.lift ι hc (mem_nonZeroDivisors_of_ne_zero nonzero) mapped
  have base : δ.comp (algebraMap R _) = ι :=
    affineBlowUpAlgebra.lift_comp_algebraMap ι hc (mem_nonZeroDivisors_of_ne_zero nonzero) mapped
  have onto : Function.Surjective δ := by
    intro b
    obtain ⟨a,ha⟩ := clears b
    have mem : a ∈ I := Ideal.mem_span_singleton.mpr ⟨b,ha⟩
    let z := affineBlowUpAlgebra.frac (a := c) mem
    refine ⟨z,mul_right_cancel₀ nonzero ?_⟩
    have eq : z.val * algebraMap R (Localization.Away c) c ^ 1 = algebraMap R _ a := by
      simp [z,affineBlowUpAlgebra.coe_frac,mul_assoc,mul_comm (IsLocalization.Away.invSelf c),IsLocalization.Away.mul_invSelf]
    simpa [ha,mul_comm b] using affineBlowUpAlgebra.mul_pow_of_comp_eq ι δ base z a 1 eq
  exact ⟨hc,δ,onto,base⟩

/-- A finite birational extension can be recovered by blowing up a suitable
common denominator ideal. Here the denominator is provided explicitly. -/
theorem affine_chart_of_common_denominator {R B : Type u} [CommRing R] [CommRing B] [IsDomain B]
    (ι : R →+* B) (inj : Function.Injective ι) (c : R) (nonzero : ι c ≠ 0)
    (clears : ∀ b : B, ∃ a : R, ι a = ι c * b) :
    let I := (Ideal.span {ι c}).comap ι
    ∃ (hc : c ∈ I) (E : affineBlowUpAlgebra I c ≃+* B),
      IsIso (affineBlowUp.chart I ⟨c,hc⟩) ∧ E.toRingHom.comp (algebraMap R _) = ι := by
  intro I
  obtain ⟨hc,δ,onto,base⟩ := chart_surjection_of_common_denominator ι c nonzero clears
  have iso : IsIso (affineBlowUp.chart I ⟨c,hc⟩) := by
    apply affineBlowUp_chart_isIso_of_square_relation
    intro a
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (show ι (a : R) ∈ Ideal.span {ι c} from a.property)
    obtain ⟨t,ht⟩ := clears (b*b)
    refine ⟨⟨t,Ideal.mem_span_singleton.mpr ⟨_,ht⟩⟩,inj ?_⟩
    simp only [map_mul,hb,ht]
    ring
  have inject : Function.Injective δ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨n,x,_,eq⟩ := (affineBlowUpAlgebra.mem_iff hc z.val).mp z.property
    have comp := affineBlowUpAlgebra.mul_pow_of_comp_eq ι δ base z x n eq
    have zero : x = 0 := inj (by simpa [hz] using comp.symm)
    apply Subtype.ext
    rw [zero,map_zero] at eq
    exact (IsLocalization.map_units (Localization.Away c) (⟨c^n,⟨n,rfl⟩⟩ : Submonoid.powers c)).mul_left_eq_zero.mp
      (by simpa using eq)
  exact ⟨hc,RingEquiv.ofBijective δ ⟨inject,onto⟩,iso,base⟩

private theorem exists_common_denominator (R K : Type u) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (B : Subalgebra R K) [Module.Finite R B] :
    ∃ c : R, algebraMap R B c ≠ 0 ∧ ∀ b : B, ∃ a : R, algebraMap R B a = algebraMap R B c * b := by
  have fg : B.toSubmodule.FG := Module.Finite.iff_fg.mp (inferInstance : Module.Finite R B)
  obtain ⟨c,hc,clears⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors R) fg
  have inj : Function.Injective (algebraMap R B) := fun _ _ h =>
    IsFractionRing.injective R K (congrArg Subtype.val h)
  have nonzero : algebraMap R B c ≠ 0 :=
    (map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero hc)
  have clear (b : B) : ∃ a : R, algebraMap R B a = algebraMap R B c * b := by
    obtain ⟨a,ha⟩ := clears b.val b.property
    refine ⟨a,Subtype.ext ?_⟩
    change algebraMap R K a = algebraMap R K c * b.val
    simpa only [Algebra.smul_def] using ha
  exact ⟨c,nonzero,clear⟩

/-- A finite subalgebra of the fraction field is the blowup of an ideal in
the original affine scheme. The displayed isomorphism commutes with the maps
to the base. -/
theorem affineBlowUp_of_finite_birational_extension (R K : Type u) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (B : Subalgebra R K) [Module.Finite R B] :
    ∃ (I : Ideal R) (E : Spec (.of B) ≅ affineBlowUp I),
      E.hom ≫ affineBlowUp.π I = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  obtain ⟨c,nonzero,clear⟩ := exists_common_denominator R K B
  have inj : Function.Injective (algebraMap R B) := fun _ _ h =>
    IsFractionRing.injective R K (congrArg Subtype.val h)
  let I := (Ideal.span {algebraMap R B c}).comap (algebraMap R B)
  obtain ⟨mem,E,iso,base⟩ := affine_chart_of_common_denominator (algebraMap R B) inj c nonzero clear
  let a : I := ⟨c,mem⟩
  refine ⟨I,(Scheme.Spec.mapIso E.toCommRingCatIso.op) ≪≫ asIso (affineBlowUp.chart I a),?_⟩
  change (Spec.map (CommRingCat.ofHom E.toRingHom) ≫ affineBlowUp.chart I a) ≫ _ = _
  rw [Category.assoc,affineBlowUp.chart_π,← Spec.map_comp,← CommRingCat.ofHom_comp,base]

/-- A finite birational model of an affine closed integral subscheme embeds
as a closed subscheme in a blowup of its ambient Noetherian affine scheme.
The center is contained in the original subscheme and misses its generic point. -/
theorem exists_closedImmersion_into_ambient_blowup (R A K : Type u) [CommRing R] [IsNoetherianRing R]
    [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (q : R →+* A) (sur : Function.Surjective q) (B : Subalgebra A K) [Module.Finite A B] :
    ∃ (J : Ideal R) (j : Spec (.of B) ⟶ affineBlowUp J),
      RingHom.ker q ≤ J ∧ ¬ J ≤ RingHom.ker q ∧ IsClosedImmersion j ∧
        j ≫ affineBlowUp.π J = Spec.map (CommRingCat.ofHom ((algebraMap A B).comp q)) := by
  obtain ⟨c,nonzero,clear⟩ := exists_common_denominator A K B
  obtain ⟨d,hd⟩ := sur c
  let ι := (algebraMap A B).comp q
  have dn : ι d ≠ 0 := by simpa [ι,hd] using nonzero
  have clears (b : B) : ∃ a : R, ι a = ι d * b := by
    obtain ⟨a,ha⟩ := clear b
    obtain ⟨r,hr⟩ := sur a
    exact ⟨r,by simpa [ι,hd,hr] using ha⟩
  let J := (Ideal.span {ι d}).comap ι
  obtain ⟨mem,δ,onto,base⟩ := chart_surjection_of_common_denominator ι d dn clears
  let a : J := ⟨d,mem⟩
  let j := Spec.map (CommRingCat.ofHom δ) ≫ affineBlowUp.chart J a
  have comp : j ≫ affineBlowUp.π J = Spec.map (CommRingCat.ofHom ι) := by
    rw [show j = _ from rfl,Category.assoc,affineBlowUp.chart_π,
      ← Spec.map_comp,← CommRingCat.ofHom_comp,base]
  have finite : IsFinite (Spec.map (CommRingCat.ofHom ι)) := by
    apply (IsFinite.SpecMap_iff _).mpr
    exact (RingHom.finite_algebraMap.mpr inferInstance).comp (RingHom.Finite.of_surjective q sur)
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom δ) onto
  have : IsProper (j ≫ affineBlowUp.π J) := comp ▸ inferInstance
  have := IsProper.of_comp j (affineBlowUp.π J)
  refine ⟨J,j,?_,?_,IsClosedImmersion.of_isPreimmersion j j.isClosedMap.isClosed_range,comp⟩
  · intro r hr
    change ι r ∈ Ideal.span {ι d}
    have zero : q r = 0 := hr
    simp [ι,zero]
  · intro sub
    apply dn
    have zero : q d = 0 := sub mem
    simp [ι,zero]

end Resolution
