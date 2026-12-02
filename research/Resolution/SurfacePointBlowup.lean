import research.Resolution.TwoGeneratorBlowup
import research.Resolution.GlobalIdealBlowup

/-! Structure-sheaf cohomology under the global blowup of a closed regular
surface point. The global blowup is the construction of resolutionorg/hironaka. -/

noncomputable section Algebra


namespace Resolution.Lipman

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S]

/-- A common denominator makes the two numerator generators span an entire
finitely generated ideal. -/
theorem clear_two_ideal_generators (J : Ideal R) (fg : J.FG) (x y : S)
    (gen : J.map (algebraMap R S) = Ideal.span {x,y}) :
    ∃ (a b : J) (d : M), ∀ z ∈ J, d.val * z ∈ Ideal.span {a.val,b.val} := by
  classical
  have xm : x ∈ J.map (algebraMap R S) := gen ▸ Ideal.subset_span (by simp)
  have ym : y ∈ J.map (algebraMap R S) := gen ▸ Ideal.subset_span (by simp)
  obtain ⟨⟨a,s⟩,eqx⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp xm
  obtain ⟨⟨b,t⟩,eqy⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp ym
  let K := Ideal.span {a.val,b.val}
  have xm' : x ∈ K.map (algebraMap R S) :=
    ((K.map _).mul_unit_mem_iff_mem (IsLocalization.map_units S s)).mp
      (eqx ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp : a.val ∈ ({a.val,b.val} : Set R))))
  have ym' : y ∈ K.map (algebraMap R S) :=
    ((K.map _).mul_unit_mem_iff_mem (IsLocalization.map_units S t)).mp
      (eqy ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp : b.val ∈ ({a.val,b.val} : Set R))))
  have le : J.map (algebraMap R S) ≤ K.map (algebraMap R S) := by
    rw [gen]
    exact Ideal.span_le.mpr (Set.insert_subset xm' (Set.singleton_subset_iff.mpr ym'))
  obtain ⟨F,hF⟩ := fg
  have muls (z : F) : ∃ t : M, t.val * z.val ∈ K := by
    have mem : z.val ∈ J := hF ▸ Submodule.subset_span z.property
    obtain ⟨r,hr,hrz⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M S K z.val).mp
      (le (Ideal.mem_map_of_mem _ mem))
    exact ⟨⟨r,hr⟩,hrz⟩
  choose den hd using muls
  let d := ∏ z : F, den z
  refine ⟨a,b,d,?_⟩
  intro z hz
  rw [← hF] at hz
  induction hz using Submodule.span_induction with
  | mem v hv =>
    let j : F := ⟨v,hv⟩
    obtain ⟨w,hw⟩ := Finset.dvd_prod_of_mem den (Finset.mem_univ j)
    change (d : R) * v ∈ K
    have eq : d = den j * w := hw
    rw [eq,Submonoid.coe_mul,mul_right_comm, mul_comm _ (w : R)]
    exact K.mul_mem_left _ (hd j)
  | zero => simp
  | add v w _ _ hv hw => rw [mul_add]; exact K.add_mem hv hw
  | smul r v _ hv =>
    change d.val * (r * v) ∈ K
    rw [mul_left_comm]
    exact K.mul_mem_left r hv

theorem map_ideal_eq_pair_of_unit_denominator {T : Type u} [CommRing T] (f : R →+* T)
    (J : Ideal R) (a b : J) (d : R) (unit : IsUnit (f d))
    (clear : ∀ z ∈ J, d * z ∈ Ideal.span {a.val,b.val}) :
    J.map f = Ideal.span {f a.val,f b.val} := by
  have e : (Ideal.span {a.val,b.val}).map f = Ideal.span {f a.val,f b.val} := by
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change f z ∈ Ideal.span {f a.val,f b.val}
    apply (Ideal.unit_mul_mem_iff_mem _ unit).mp
    rw [← map_mul,← e]
    exact Ideal.mem_map_of_mem f (clear z hz)
  · apply Ideal.span_le.mpr
    exact Set.insert_subset (Ideal.mem_map_of_mem f a.property)
      (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem f b.property))

end Resolution.Lipman

end Algebra

noncomputable section Geometry

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
universe u

private theorem eq_proj_of_grading_eq {R : Type u} [CommRing R] {I : Ideal R}
    (G H : ℕ → Submodule R (reesAlgebra I)) [g : GradedRing G] [h : GradedRing H] (eq : G = H) :
    Proj G = Proj H := by
  subst H
  have same : g = h := by
    cases g
    cases h
    congr 1
    apply Subsingleton.elim
  cases same
  rfl

theorem affine_blowup_scheme_eq {R : Type u} [CommRing R] (I : Ideal R) :
    affineBlowup I = affineBlowUp I := by
  apply eq_proj_of_grading_eq
  funext n
  ext q
  rw [reesAlgebra.mem_grading_iff_exists]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c.val,c.property,rfl⟩
  · rintro ⟨c,hc,e⟩
    exact ⟨⟨c,hc⟩,Subtype.ext e.symm⟩

/-- The affine pieces of the global blowup have the split cover whenever the
center has two generators locally on the base. -/
theorem local_split_covers_of_two_generators {X : Scheme.{u}} (J : X.IdealSheafData)
    (gens : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ a b : J.ideal U,
      J.ideal U = Ideal.span {a.val,b.val}) : HasLocalSplitCovers (blowUpπ J) := by
  intro x
  obtain ⟨U,hx,a,b,h⟩ := gens x
  refine ⟨U.val,hx,U.property,?_⟩
  let j := blowUp.ι J U
  rw [← blowUp.opensRange_ι J U,← Scheme.Hom.image_top_eq_opensRange]
  apply HasSplitAffineCover.image j
  have H := two_generator_blowup_split_cover a b h
  rw [affine_blowup_scheme_eq] at H
  exact H

open IsLocalRing

/-- The affine ideal of a reduced closed point is the prime ideal
corresponding to that point in every affine neighborhood. -/
theorem point_ideal_on_affine {X : Scheme.{u}} (x : X) (closed : IsClosed {x}) (U : X.affineOpens)
    (hx : x ∈ U.val) :
    (vanishingIdeal (⟨{x},closed⟩ : Closeds X)).ideal U = (U.property.primeIdealOf ⟨x,hx⟩).asIdeal := by
  let p := U.property.primeIdealOf ⟨x,hx⟩
  change PrimeSpectrum.vanishingIdeal (U.property.fromSpec ⁻¹' ({x} : Set X)) = p.asIdeal
  have eq : U.property.fromSpec ⁻¹' ({x} : Set X) = {p} := by
    ext z
    change U.property.fromSpec z = x ↔ z = p
    have hp : U.property.fromSpec p = x := U.property.fromSpec_primeIdealOf ⟨x,hx⟩
    have : IsOpenImmersion U.property.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.property
    exact ⟨fun h => U.property.fromSpec.isOpenEmbedding.injective (h.trans hp.symm),fun h => h ▸ hp⟩
  exact (congrArg PrimeSpectrum.vanishingIdeal eq).trans (PrimeSpectrum.vanishingIdeal_singleton p)

theorem point_ideal_two_generators {X : Scheme.{u}} [IsLocallyNoetherian X] (x : X)
    (closed : IsClosed {x}) [IsRegularLocalRing (X.presheaf.stalk x)]
    (dim : ringKrullDim (X.presheaf.stalk x) = 2) :
    let J := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    ∀ y : X, ∃ U : X.affineOpens, y ∈ U.val ∧ ∃ a b : J.ideal U, J.ideal U = Ideal.span {a.val,b.val} := by
  classical
  let J := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
  change ∀ y : X, ∃ U : X.affineOpens, y ∈ U.val ∧ ∃ a b : J.ideal U, J.ideal U = Ideal.span {a.val,b.val}
  intro y
  by_cases same : y = x
  · subst y
    obtain ⟨U,au,hx,_⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ (⊤ : X.Opens) from trivial)
    let V : X.affineOpens := ⟨U,au⟩
    let P := V.property.primeIdealOf ⟨x,hx⟩
    let S := X.presheaf.stalk x
    let e := X.presheaf.germ U x hx
    let : Algebra Γ(X,U) S := e.hom.toAlgebra
    have loc : IsLocalization.AtPrime S P.asIdeal := V.property.isLocalization_stalk ⟨x,hx⟩
    have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian V
    have rank : (maximalIdeal S).spanFinrank = 2 := by
      exact_mod_cast (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).trans dim
    obtain ⟨F,card,span⟩ := (IsNoetherian.noetherian (maximalIdeal S)).exists_span_finset_card_eq_spanFinrank
    obtain ⟨s,t,_,rfl⟩ := Finset.card_eq_two.mp (card.trans rank)
    have gen : (J.ideal V).map (algebraMap Γ(X,U) S) = Ideal.span {s,t} := by
      rw [point_ideal_on_affine x closed V hx,IsLocalization.AtPrime.map_eq_maximalIdeal]
      simpa using span.symm
    obtain ⟨a,b,d,clear⟩ := clear_two_ideal_generators P.asIdeal.primeCompl (J.ideal V)
      (IsNoetherian.noetherian _) s t gen
    let W := X.affineBasicOpen (U := V) d.val
    have xW : x ∈ W.val := by
      have hp : P ∈ PrimeSpectrum.basicOpen d.val := d.property
      rw [← V.property.fromSpec_preimage_basicOpen d.val] at hp
      change V.property.fromSpec P ∈ W.val at hp
      simpa only [P,V.property.fromSpec_primeIdealOf] using hp
    let f := (X.presheaf.map (homOfLE (X.basicOpen_le d.val)).op).hom
    have hW : (J.ideal V).map f = J.ideal W := J.map_ideal_basicOpen V d.val
    have unit : IsUnit (f d.val) := X.toRingedSpace.isUnit_res_basicOpen d.val
    refine ⟨W,xW,⟨f a.val,hW ▸ Ideal.mem_map_of_mem f a.property⟩,
      ⟨f b.val,hW ▸ Ideal.mem_map_of_mem f b.property⟩,?_⟩
    exact hW.symm.trans (map_ideal_eq_pair_of_unit_denominator f _ a b d.val unit clear)
  · let O : X.Opens := ⟨({x} : Set X)ᶜ,closed.isOpen_compl⟩
    obtain ⟨U,au,hy,uO⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show y ∈ O from same)
    let V : X.affineOpens := ⟨U,au⟩
    have eq : au.fromSpec ⁻¹' ({x} : Set X) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have m : au.fromSpec z ∈ U := au.range_fromSpec.le ⟨z,rfl⟩
      exact uO m hz
    have top : J.ideal V = ⊤ := by
      change PrimeSpectrum.vanishingIdeal (au.fromSpec ⁻¹' ({x} : Set X)) = ⊤
      exact (congrArg PrimeSpectrum.vanishingIdeal eq).trans PrimeSpectrum.vanishingIdeal_empty
    refine ⟨V,hy,⟨1,top ▸ trivial⟩,⟨0,Ideal.zero_mem _⟩,?_⟩
    change J.ideal V = Ideal.span {1,0}
    rw [top]
    exact (Ideal.eq_top_iff_one _ |>.mpr (Ideal.subset_span (by simp))).symm

/-- Blowing up the reduced closed point of a locally Noetherian scheme at a
regular local stalk of dimension two gives split covers everywhere. -/
theorem regular_point_blowup_local_split {X : Scheme.{u}} [IsLocallyNoetherian X] (x : X)
    (closed : IsClosed {x}) [IsRegularLocalRing (X.presheaf.stalk x)]
    (dim : ringKrullDim (X.presheaf.stalk x) = 2) :
    HasLocalSplitCovers (blowUpπ (vanishingIdeal (⟨{x},closed⟩ : Closeds X))) :=
  local_split_covers_of_two_generators _ (point_ideal_two_generators x closed dim)

end Resolution.Lipman
end Geometry
