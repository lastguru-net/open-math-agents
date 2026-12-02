import research.Resolution.BlowupModelExtension
import research.Resolution.LocalizedAffinePairs
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! The two standard affine charts of the blowup of a two-generated ideal. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Resolution.Lipman

universe u

variable {R : Type u} [CommRing R] {I : Ideal R}

private lemma pair_power_le (J K : Ideal R) (n : ℕ) :
    (J ⊔ K) ^ (n + n) ≤ (J ^ n * (J ⊔ K) ^ n) ⊔ (K ^ n * (J ⊔ K) ^ n) := by
  let L := J ⊔ K
  have hj : J ≤ L := le_sup_left
  have hk : K ≤ L := le_sup_right
  have lower (i j : ℕ) : J ^ i * K ^ j ≤ L ^ (i + j) := by
    rw [pow_add]
    gcongr
  change (J ⊔ K) ^ (n + n) ≤ J ^ n * L ^ n ⊔ K ^ n * L ^ n
  rw [← (Ideal.add_eq_sup : J + K = J ⊔ K), add_pow, Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply Ideal.mul_le_left.trans
  by_cases hn : n ≤ i
  · have eq : J ^ i * K ^ (n + n - i) = J ^ n * (J ^ (i-n) * K ^ (n+n-i)) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hn]
    rw [eq]
    refine le_trans ?_ le_sup_left
    gcongr
    simpa only [show i - n + (n+n-i) = n by omega] using lower (i-n) (n+n-i)
  · have eq : J ^ i * K ^ (n+n-i) = K ^ n * (J ^ i * K ^ (n-i)) := by
      rw [mul_left_comm, ← pow_add, show n + (n-i) = n+n-i by omega]
    rw [eq]
    refine le_trans ?_ le_sup_right
    gcongr
    simpa only [show i + (n-i) = n by omega] using lower i (n-i)

/-- After division by the common chart denominator, the two summands
will have denominators involving only one of the two generators. -/
theorem split_pair_power (a b : I) (gen : I = Ideal.span {a.val,b.val}) (n : ℕ)
    (x : ↥(I ^ (n+n))) :
    ∃ c d : ↥(I ^ n), a.val ^ n * c.val + b.val ^ n * d.val = x.val := by
  let J := Ideal.span {a.val}
  let K := Ideal.span {b.val}
  have eq : J ⊔ K = I := by rw [gen]; exact (Ideal.span_insert _ _).symm
  have h := pair_power_le J K n
  rw [eq] at h
  obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp (h x.property)
  change y ∈ (Ideal.span {a.val}) ^ n * I ^ n at hy
  change z ∈ (Ideal.span {b.val}) ^ n * I ^ n at hz
  rw [Ideal.span_singleton_pow] at hy hz
  obtain ⟨c,hc,cy⟩ := Ideal.mem_span_singleton_mul.mp hy
  obtain ⟨d,hd,dz⟩ := Ideal.mem_span_singleton_mul.mp hz
  exact ⟨⟨c,hc⟩,⟨d,hd⟩,by simpa only [cy,dz] using e⟩

open ReesAlgebra

/-- The opens corresponding to two generators of the center cover the blowup. -/
theorem two_generator_blowup_cover (a b : I) (gen : I = Ideal.span {a.val,b.val}) :
    Proj.basicOpen (homogeneousPart I) (degreeOne I a) ⊔
      Proj.basicOpen (homogeneousPart I) (degreeOne I b) = ⊤ := by
  apply top_unique
  rw [← affineBlowup_iSup_basicOpen I]
  apply iSup_le
  intro c p hp
  change degreeOne I c ∉ p.asHomogeneousIdeal at hp
  by_contra outside
  change ¬ (degreeOne I a ∉ p.asHomogeneousIdeal ∨ degreeOne I b ∉ p.asHomogeneousIdeal) at outside
  push Not at outside
  have cm : c.val ∈ Ideal.span {a.val,b.val} := gen ▸ c.property
  obtain ⟨r,s,e⟩ := Ideal.mem_span_pair.mp cm
  have eq : degreeOne I c = algebraMap R _ r * degreeOne I a + algebraMap R _ s * degreeOne I b := by
    apply Subtype.ext
    change Polynomial.monomial 1 c.val = Polynomial.C r * Polynomial.monomial 1 a.val +
      Polynomial.C s * Polynomial.monomial 1 b.val
    rw [Polynomial.C_mul_monomial, Polynomial.C_mul_monomial, ← map_add]
    exact congrArg (Polynomial.monomial 1) e.symm
  exact hp (eq ▸ p.asHomogeneousIdeal.toIdeal.add_mem
    (p.asHomogeneousIdeal.toIdeal.mul_mem_left _ outside.1)
    (p.asHomogeneousIdeal.toIdeal.mul_mem_left _ outside.2))

open HomogeneousLocalization

/-- On the overlap, every degree-zero homogeneous fraction is a sum of
fractions from the two individual charts. -/
theorem split_blowup_chart_overlap (a b : I) (gen : I = Ideal.span {a.val,b.val})
    (w : Away (homogeneousPart I) (degreeOne I a * degreeOne I b)) :
    ∃ (s : Chart I a) (t : Chart I b),
      awayMap (homogeneousPart I) (degreeOne_mem I b) rfl s +
      awayMap (homogeneousPart I) (degreeOne_mem I a) (mul_comm (degreeOne I a) (degreeOne I b)) t = w := by
  have prod : degreeOne I a * degreeOne I b ∈ homogeneousPart I (1+1) :=
    SetLike.mul_mem_graded (degreeOne_mem I a) (degreeOne_mem I b)
  obtain ⟨n,q,hq,rfl⟩ := Away.mk_surjective (homogeneousPart I) prod w
  have hn : q ∈ homogeneousPart I (n+n) := by simpa [smul_eq_mul, Nat.mul_two] using hq
  obtain ⟨v,rfl⟩ := hn
  obtain ⟨c,d,e⟩ := split_pair_power a b gen n v
  refine ⟨chartFraction I a n d, chartFraction I b n c, ?_⟩
  apply HomogeneousLocalization.val_injective _
  rw [HomogeneousLocalization.val_add, chartFraction, chartFraction,
    HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk]
  change Localization.mk (monomial I n d * degreeOne I b ^ n) _ +
    Localization.mk (monomial I n c * degreeOne I a ^ n) _ =
      Localization.mk (monomial I (n+n) v) _
  rw [Localization.add_mk_self]
  apply congrArg₂ Localization.mk _ rfl
  apply Subtype.ext
  change Polynomial.monomial n d.val * Polynomial.monomial 1 b.val ^ n +
      Polynomial.monomial n c.val * Polynomial.monomial 1 a.val ^ n = Polynomial.monomial (n+n) v.val
  rw [Polynomial.monomial_pow, Polynomial.monomial_pow, one_mul, Polynomial.monomial_mul_monomial,
    Polynomial.monomial_mul_monomial, ← map_add]
  exact congrArg (Polynomial.monomial (n+n)) (by simpa only [mul_comm,add_comm] using e)

open TopologicalSpace Opposite

private theorem split_sections_product (a b : I) (gen : I = Ideal.span {a.val,b.val})
    (W : (affineBlowup I).Opens)
    (wW : W = Proj.basicOpen (homogeneousPart I) (degreeOne I a * degreeOne I b))
    (l : W ≤ Proj.basicOpen (homogeneousPart I) (degreeOne I a))
    (r : W ≤ Proj.basicOpen (homogeneousPart I) (degreeOne I b)) (c : Γ(affineBlowup I,W)) :
    ∃ (s : Γ(affineBlowup I,Proj.basicOpen (homogeneousPart I) (degreeOne I a)))
      (t : Γ(affineBlowup I,Proj.basicOpen (homogeneousPart I) (degreeOne I b))),
      (affineBlowup I).presheaf.map (homOfLE l).op s +
        (affineBlowup I).presheaf.map (homOfLE r).op t = c := by
  subst W
  let G := homogeneousPart I
  let f := degreeOne I a
  let g := degreeOne I b
  have prod : f * g ∈ G (1+1) := SetLike.mul_mem_graded (degreeOne_mem I a) (degreeOne_mem I b)
  let E := Proj.basicOpenIsoAway G (f*g) prod (by decide)
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso E.hom).2 c
  obtain ⟨s,t,st⟩ := split_blowup_chart_overlap a b gen w
  refine ⟨Proj.awayToSection G f s, Proj.awayToSection G g t, ?_⟩
  have left := ConcreteCategory.congr_hom (Proj.awayMap_awayToSection G (degreeOne_mem I b)
    (rfl : f*g = f*g)) s
  have right := ConcreteCategory.congr_hom (Proj.awayMap_awayToSection G (degreeOne_mem I a)
    (mul_comm f g)) t
  change (Proj.awayToSection G (f*g)) _ = (affineBlowup I).presheaf.map (homOfLE l).op _ at left
  change (Proj.awayToSection G (f*g)) _ = (affineBlowup I).presheaf.map (homOfLE r).op _ at right
  exact (congrArg₂ (· + ·) left.symm right.symm).trans
    (((Proj.awayToSection G (f*g)).hom.map_add _ _).symm.trans ((congrArg E.hom st).trans hw))

/-- The two generating charts and their overlap are affine, and every
function on the overlap splits as a sum. -/
theorem two_generator_blowup_split_cover (a b : I) (gen : I = Ideal.span {a.val,b.val}) :
    HasSplitAffineCover (⊤ : (affineBlowup I).Opens) := by
  let G := homogeneousPart I
  let f := degreeOne I a
  let g := degreeOne I b
  have prod : f*g ∈ G (1+1) := SetLike.mul_mem_graded (degreeOne_mem I a) (degreeOne_mem I b)
  refine ⟨_,_,two_generator_blowup_cover a b gen,
    Proj.isAffineOpen_basicOpen G f (degreeOne_mem I a) Nat.zero_lt_one,
    Proj.isAffineOpen_basicOpen G g (degreeOne_mem I b) Nat.zero_lt_one,?_,?_⟩
  · change IsAffineOpen (X := Proj G) (Proj.basicOpen G f ⊓ Proj.basicOpen G g)
    rw [← Proj.basicOpen_mul G f g]
    exact Proj.isAffineOpen_basicOpen G (f*g) prod (by decide)
  · exact split_sections_product a b gen _ (Proj.basicOpen_mul G f g).symm inf_le_left inf_le_right

/-- An affine blowup chart near the center, together with the locus where the
modification is an isomorphism, gives a local split cover for the whole map. -/
theorem local_split_covers_of_blowup_patch {X Y : Scheme.{u}} (p : Y ⟶ X)
    (U O : X.Opens) (hU : IsAffineOpen U) (covers : U ⊔ O = ⊤) [IsIso (p ∣_ O)]
    (a b : I) (gen : I = Ideal.span {a.val,b.val})
    (j : affineBlowup I ⟶ Y) [IsOpenImmersion j] (image : j.opensRange = p ⁻¹ᵁ U) :
    HasLocalSplitCovers p := by
  intro x
  have hx : x ∈ U ⊔ O := covers ▸ (Set.mem_univ x)
  obtain xU | xO := hx
  · refine ⟨U,xU,hU,?_⟩
    rw [← image,← j.image_top_eq_opensRange]
    exact (two_generator_blowup_split_cover a b gen).image j
  · obtain ⟨V,hV,xV,vO⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens xO
    have e : O.ι ''ᵁ (O.ι ⁻¹ᵁ V) = V := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι,inf_eq_right.mpr vO]
    have aff : IsAffineOpen (O.ι ⁻¹ᵁ V) := O.ι.isAffineOpen_iff_of_isOpenImmersion.mp (e.symm ▸ hV)
    have localAff := (aff.preimage_of_isIso (p ∣_ O)).image_of_isOpenImmersion (p ⁻¹ᵁ O).ι
    rw [image_morphismRestrict_preimage,e] at localAff
    exact ⟨V,xV,hV,HasSplitAffineCover.of_affine localAff⟩

/-- The blowup of a nonzero two-generated ideal in an affine domain has
vanishing first cohomology of its structure sheaf. -/
theorem two_generator_blowup_H1_zero [IsDomain R] (a b : I) (gen : I = Ideal.span {a.val,b.val})
    (ne : I ≠ ⊥) {A : Type u} [CommRing A] (α : A →+* Γ(affineBlowup I,⊤))
    (e : firstCohomology (affineBlowup I) A (structureModule (affineBlowup I) α)) : e = 0 := by
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have := Resolution.affineBlowup_integral I ⟨x,hx⟩ h0
  let G := homogeneousPart I
  let f := degreeOne I a
  let g := degreeOne I b
  apply two_affine_H1_zero α (Proj.isAffineOpen_basicOpen G f (degreeOne_mem I a) Nat.zero_lt_one)
    (Proj.isAffineOpen_basicOpen G g (degreeOne_mem I b) Nat.zero_lt_one)
    (two_generator_blowup_cover a b gen) _ e
  intro c
  obtain ⟨s,t,eq⟩ := split_sections_product a b gen _ (Proj.basicOpen_mul G f g).symm inf_le_left inf_le_right c
  refine ⟨s,-t,?_⟩
  change _ - ((affineBlowup I).presheaf.map _).hom (-t) = _
  rw [map_neg]
  exact (sub_neg_eq_add _ _).trans eq

open IsLocalRing

/-- A regular local ring of dimension two has a nonzero maximal ideal
generated by a pair of elements. -/
theorem regular_surface_maximalIdeal_generators [IsRegularLocalRing R]
    (dim : ringKrullDim R = 2) :
    ∃ a b : maximalIdeal R, maximalIdeal R = Ideal.span {a.val,b.val} ∧ maximalIdeal R ≠ ⊥ := by
  classical
  have rank : (maximalIdeal R).spanFinrank = 2 := by
    exact_mod_cast (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans dim
  obtain ⟨F,hcard,hF⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp (hcard.trans rank)
  have gen : maximalIdeal R = Ideal.span {x,y} := by simpa using hF.symm
  have hx : x ∈ maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
  have hy : y ∈ maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
  have ne : maximalIdeal R ≠ ⊥ := by
    intro h
    rw [h, Submodule.spanFinrank_bot] at rank
    contradiction
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,gen,ne⟩

/-- The structure-sheaf case of Stacks 0AGS for a regular local surface
domain, with arbitrary global coefficient ring. -/
theorem regular_surface_point_blowup_H1_zero [IsRegularLocalRing R] [IsDomain R]
    (dim : ringKrullDim R = 2) {A : Type u} [CommRing A]
    (α : A →+* Γ(affineBlowup (maximalIdeal R),⊤))
    (e : firstCohomology (affineBlowup (maximalIdeal R)) A
      (structureModule (affineBlowup (maximalIdeal R)) α)) : e = 0 := by
  obtain ⟨x,y,gen,ne⟩ := regular_surface_maximalIdeal_generators dim
  exact two_generator_blowup_H1_zero x y gen ne α e

end Resolution.Lipman
