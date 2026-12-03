import research.Resolution.CompletedPointBlowup
import research.Resolution.FormalFiberEquiv

/-! Transfer of regularity under point blowups from completed equations
to local schemes. The comparison applies at every point of the exceptional
fiber, independent of its residue field. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing CategoryTheory
universe u

/-- Local rings of an ideal blowup over a Noetherian ring are Noetherian. -/
theorem blowup_stalk_noetherian {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (p : affineBlowUp I) : IsNoetherianRing ((affineBlowUp I).presheaf.stalk p) := by
  obtain ⟨a,h⟩ := affineBlowUp.exists_mem_opensRange_chart I p
  obtain ⟨z,rfl⟩ := Scheme.Hom.mem_opensRange.mp h
  let := isNoetherianRing_affineBlowUpAlgebra I a
  exact isNoetherianRing_of_ringEquiv _ (openChartStalk (affineBlowUp.chart I a) z).symm

/-- For every point on the exceptional fiber of the algebraic point blowup,
there is a point on the corresponding blowup of a completed presentation
with an isomorphic completed stalk. -/
theorem completed_stalk_on_model_blowup (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {R : Type u} [CommRing R] (e : AdicCompletion (maximalIdeal A) A ≃+* R) (I : Ideal R)
    (center : ((maximalIdeal A).map (algebraMap A _)).map e.toRingHom = I)
    (p : affineBlowUp (maximalIdeal A)) (above : maximalIdeal A ≤ (affineBlowUp.π _ p).asIdeal) :
    let L := (affineBlowUp (maximalIdeal A)).presheaf.stalk p
    ∃ y : affineBlowUp I, I ≤ (affineBlowUp.π I y).asIdeal ∧
      let M := (affineBlowUp I).presheaf.stalk y
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* AdicCompletion (R := M) (maximalIdeal M) M) := by
  let m := maximalIdeal A
  let B := AdicCompletion m A
  let ι := algebraMap A B
  let J := m.map ι
  obtain ⟨a,mem⟩ := affineBlowUp.exists_mem_opensRange_chart m p
  obtain ⟨z,rfl⟩ := Scheme.Hom.mem_opensRange.mp mem
  let D : Type u := affineBlowUpAlgebra m a
  change PrimeSpectrum D at z
  let : z.asIdeal.IsPrime := z.isPrime
  have through := (over_center_on_chart m a z).mp above
  have closedFiber : m.map (algebraMap A D) ≤ z.asIdeal := by
    rw [affineBlowUpAlgebra.map_algebraMap_eq_span_singleton a.property,Ideal.span_singleton_le_iff_mem]
    exact through
  obtain ⟨P,hP,contract,cmp,_⟩ := completed_point_blowup_chart_prime A a z.asIdeal closedFiber
  let b : J := ⟨ι a,Ideal.mem_map_of_mem ι a.property⟩
  let S : Type u := affineBlowUpAlgebra J b
  let d := affineBlowUpAlgebra.baseChangeHom B (a : A) m
  let z' : PrimeSpectrum S := ⟨P,hP⟩
  have above' : J ≤ (affineBlowUp.π J (affineBlowUp.chart J b z')).asIdeal := by
    apply (over_center_on_chart J b z').mpr
    have base : d (algebraMap A D a) = algebraMap B S (ι a) :=
      (d.commutes a).trans (IsScalarTower.algebraMap_apply A B S a)
    change algebraMap B S (ι a) ∈ P
    rw [← base]
    change algebraMap A D a ∈ P.comap d.toRingHom
    rwa [contract]
  obtain ⟨y,hy,⟨H⟩⟩ := exists_blowup_point_of_equiv e center _ above'
  obtain ⟨C⟩ := completion_local_equiv (openChartStalk (affineBlowUp.chart m a) z)
  obtain ⟨K⟩ := completion_local_equiv ((openChartStalk (affineBlowUp.chart J b) z').symm.trans H)
  exact ⟨y,hy,⟨C.trans (cmp.trans K)⟩⟩

/-- Each point on the exceptional fiber of a completed local model is realized
by an algebraic blowup point with the same completed local ring. -/
theorem algebraic_stalk_of_completed_model_point (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {R : Type u} [CommRing R] (e : AdicCompletion (maximalIdeal A) A ≃+* R) (I : Ideal R)
    (center : ((maximalIdeal A).map (algebraMap A _)).map e.toRingHom = I)
    (p : affineBlowUp I) (above : I ≤ (affineBlowUp.π I p).asIdeal) :
    let M := (affineBlowUp I).presheaf.stalk p
    ∃ y : affineBlowUp (maximalIdeal A), maximalIdeal A ≤ (affineBlowUp.π _ y).asIdeal ∧
      let L := (affineBlowUp (maximalIdeal A)).presheaf.stalk y
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* AdicCompletion (R := M) (maximalIdeal M) M) := by
  let m := maximalIdeal A
  let B := AdicCompletion m A
  let ι := algebraMap A B
  let J := m.map ι
  have inv : I.map e.symm.toRingHom = J := by
    rw [← center,Ideal.map_map,show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from RingHom.ext e.symm_apply_apply,Ideal.map_id]
  obtain ⟨z,hz,⟨E⟩⟩ := exists_blowup_point_of_equiv e.symm inv p above
  let s := ι '' (m : Set A)
  obtain ⟨⟨b,a,ha,hab⟩,mem⟩ := affineBlowUp.exists_mem_opensRange_chart_of_span_eq J s rfl z
  subst b
  obtain ⟨Z,rfl⟩ := Scheme.Hom.mem_opensRange.mp mem
  let a' : m := ⟨a,ha⟩
  let b' : J := ⟨ι a,Ideal.mem_map_of_mem ι ha⟩
  let D : Type u := affineBlowUpAlgebra m a
  let S : Type u := affineBlowUpAlgebra J (ι a)
  change PrimeSpectrum S at Z
  let d := affineBlowUpAlgebra.baseChangeHom B a m
  let q := Z.asIdeal.comap d.toRingHom
  let y : PrimeSpectrum D := ⟨q,Ideal.comap_isPrime _ _⟩
  have hZ := (over_center_on_chart J b' Z).mp hz
  have through : algebraMap A D a ∈ q := by
    change d (algebraMap A D a) ∈ Z.asIdeal
    rw [d.commutes,IsScalarTower.algebraMap_apply A B S]
    exact hZ
  have closedFiber : m.map (algebraMap A D) ≤ q := by
    rw [affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha,Ideal.span_singleton_le_iff_mem]
    exact through
  obtain ⟨H⟩ := descend_completed_point_blowup_chart A a Z.asIdeal closedFiber
  obtain ⟨C⟩ := completion_local_equiv (openChartStalk (affineBlowUp.chart m a') y)
  obtain ⟨K⟩ := completion_local_equiv (E.trans (openChartStalk (affineBlowUp.chart J b') Z))
  exact ⟨affineBlowUp.chart m a' y,(over_center_on_chart m a' y).mpr through,⟨C.trans (H.trans K.symm)⟩⟩

/-- A singular algebraic stalk over the center gives a singular stalk of the
formal blowup with the same completed local ring. -/
theorem singular_algebraic_point_on_formal_fiber (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (k : Type u) [Field k] (F : Series k) (e : AdicCompletion (maximalIdeal A) A ≃+* Surface k F)
    (p : affineBlowUp (maximalIdeal A)) (above : maximalIdeal A ≤ (affineBlowUp.π _ p).asIdeal)
    (singular : ¬ IsRegularLocalRing ((affineBlowUp (maximalIdeal A)).presheaf.stalk p)) :
    let L := (affineBlowUp (maximalIdeal A)).presheaf.stalk p
    ∃ y, SingularOnFiber k F y ∧
      let M := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk y
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* AdicCompletion (R := M) (maximalIdeal M) M) := by
  let B := AdicCompletion (maximalIdeal A) A
  let : Nontrivial (Surface k F) := ⟨⟨e 0,e 1,fun h => zero_ne_one (e.injective h)⟩⟩
  let : IsLocalRing (Surface k F) := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have center : ((maximalIdeal A).map (algebraMap A B)).map e.toRingHom = surfaceCenterIdeal k F := by
    rw [← AdicCompletion.maximalIdeal_eq_map,surfaceCenterIdeal,map_maximalIdeal_of_surjective e.toRingHom e.surjective,
      map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  obtain ⟨y,hy,⟨C⟩⟩ := completed_stalk_on_model_blowup A e _ center p above
  let L := (affineBlowUp (maximalIdeal A)).presheaf.stalk p
  let M := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk y
  let : IsNoetherianRing L := blowup_stalk_noetherian _ p
  let : IsNoetherianRing M := blowup_stalk_noetherian _ y
  let := isNoetherianRing_adicCompletion (maximalIdeal L)
  let := isNoetherianRing_adicCompletion (maximalIdeal M)
  refine ⟨y,⟨hy,fun reg => singular ((regular_completion_iff L).mp ?_)⟩,⟨C⟩⟩
  let := (regular_completion_iff M).mpr reg
  exact IsRegularLocalRing.of_ringEquiv C.symm

/-- A singular point on the formal blowup occurs over a singular point on the
algebraic blowup, with the same completed local ring. -/
theorem algebraic_point_of_singular_formal_fiber (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (k : Type u) [Field k] (F : Series k) (e : AdicCompletion (maximalIdeal A) A ≃+* Surface k F)
    (p : affineBlowUp (surfaceCenterIdeal k F)) (hp : SingularOnFiber k F p) :
    let M := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p
    ∃ y : affineBlowUp (maximalIdeal A), maximalIdeal A ≤ (affineBlowUp.π _ y).asIdeal ∧
      let L := (affineBlowUp (maximalIdeal A)).presheaf.stalk y
      ¬ IsRegularLocalRing L ∧
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* AdicCompletion (R := M) (maximalIdeal M) M) := by
  let B := AdicCompletion (maximalIdeal A) A
  let : Nontrivial (Surface k F) := ⟨⟨e 0,e 1,fun h => zero_ne_one (e.injective h)⟩⟩
  let : IsLocalRing (Surface k F) := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have center : ((maximalIdeal A).map (algebraMap A B)).map e.toRingHom = surfaceCenterIdeal k F := by
    rw [← AdicCompletion.maximalIdeal_eq_map,surfaceCenterIdeal,map_maximalIdeal_of_surjective e.toRingHom e.surjective,
      map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  obtain ⟨y,hy,⟨C⟩⟩ := algebraic_stalk_of_completed_model_point A e _ center p hp.1
  let L := (affineBlowUp (maximalIdeal A)).presheaf.stalk y
  let M := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p
  let : IsNoetherianRing L := blowup_stalk_noetherian _ y
  let : IsNoetherianRing M := blowup_stalk_noetherian _ p
  let := isNoetherianRing_adicCompletion (maximalIdeal L)
  let := isNoetherianRing_adicCompletion (maximalIdeal M)
  refine ⟨y,hy,fun reg => hp.2 ((regular_completion_iff M).mp ?_),⟨C⟩⟩
  let := (regular_completion_iff L).mpr reg
  exact IsRegularLocalRing.of_ringEquiv C

/-- Every path of successive blowups at singular local points over the center
reaches a regular exceptional fiber within the given bound plus one blowup. -/
def RegularPointBlowupFibers : ℕ → (A : Type u) → [CommRing A] → [IsLocalRing A] → Prop
  | 0, A, _, _ => ∀ p : affineBlowUp (maximalIdeal A), maximalIdeal A ≤ (affineBlowUp.π _ p).asIdeal →
      IsRegularLocalRing ((affineBlowUp (maximalIdeal A)).presheaf.stalk p)
  | n+1, A, _, _ => ∀ p : affineBlowUp (maximalIdeal A), maximalIdeal A ≤ (affineBlowUp.π _ p).asIdeal →
      let L := (affineBlowUp (maximalIdeal A)).presheaf.stalk p
      ¬ IsRegularLocalRing L → RegularPointBlowupFibers n L

/-- A bound on a tree of formal equations is also a bound on successive
blowups of actual algebraic local rings with that completion. -/
theorem regular_point_blowup_fibers_of_formal (n : ℕ) (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (k : Type u) [Field k] (F : Series k) (e : AdicCompletion (maximalIdeal A) A ≃+* Surface k F)
    (depth : RegularFormalFibers n k F) : RegularPointBlowupFibers n A := by
  induction n generalizing A k with
  | zero =>
    intro p hp
    by_contra sing
    obtain ⟨y,hy,_⟩ := singular_algebraic_point_on_formal_fiber A k F e p hp sing
    exact depth y hy
  | succ n ih =>
    intro p hp
    dsimp only
    intro sing
    obtain ⟨y,hy,⟨C⟩⟩ := singular_algebraic_point_on_formal_fiber A k F e p hp sing
    obtain ⟨K,_,G,⟨H⟩,child⟩ := depth y hy
    let := blowup_stalk_noetherian _ p
    exact ih _ K G (C.trans H) child

end Resolution.Lipman.FormalPointChart
