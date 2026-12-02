import research.Resolution.ResidualChart
import research.Resolution.ExceptionalOrder
import research.Resolution.BlowupInvertibleIdeals

/-! The residual ideal sheaf after removal of the exceptional factor.
The localization and affine colon lemmas are from resolutionorg/hironaka at
29f3df958d023a944de44adcca91a18e5dabec88 (Apache-2.0). -/

/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/

section
universe u v w

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry

/-- `J ≤ (I : K)` iff `J K ≤ I`, for ideals. -/
theorem le_colon_iff_mul_le {R : Type u} [CommRing R] {I J K : Ideal R} :
    J ≤ I.colon (K : Set R) ↔ J * K ≤ I := by
  constructor
  · intro h
    rw [Ideal.mul_le]
    intro r hr s hs
    exact Submodule.mem_colon.mp (h hr) s hs
  · intro h r hr
    exact Submodule.mem_colon.mpr fun s hs => Ideal.mul_le.mp h r hr s hs

/-- The colon by a finitely generated ideal commutes with localization, `(I : J) S = (I S : J S)`
(the case of a principal divisor is [Hau14, Lemma 6.3]). -/
theorem map_colon_of_fg {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (I J : Ideal R) (hJ : J.FG) :
    (I.colon (J : Set R)).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon (J.map (algebraMap R S) : Set S) := by
  classical
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    have h1 : Ideal.span {x} * J ≤ I :=
      le_colon_iff_mul_le.mp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    have h2 : Ideal.span {algebraMap R S x} * J.map (algebraMap R S) ≤ I.map (algebraMap R S) := by
      rw [← Set.image_singleton, ← Ideal.map_span, ← Ideal.map_mul]
      exact Ideal.map_mono h1
    exact le_colon_iff_mul_le.mpr h2 (Ideal.mem_span_singleton_self _)
  · intro z hz
    obtain ⟨s, rfl⟩ := hJ
    obtain ⟨⟨x, m⟩, rfl⟩ := IsLocalization.mk'_surjective M z
    have key : ∀ j ∈ s, ∃ c ∈ M, c * (x * j) ∈ I := by
      intro j hj
      have hzj : IsLocalization.mk' S x m * algebraMap R S j ∈ I.map (algebraMap R S) :=
        Submodule.mem_colon.mp hz _ (Ideal.mem_map_of_mem _ (Ideal.subset_span hj))
      rw [← IsLocalization.mk'_one (M := M) S j, ← IsLocalization.mk'_mul, mul_one] at hzj
      exact (IsLocalization.mk'_mem_map_algebraMap_iff M S I (x * j) m).mp hzj
    choose! c hcM hcI using key
    refine (IsLocalization.mk'_mem_map_algebraMap_iff M S _ x m).mpr ⟨∏ j ∈ s, c j, ?_, ?_⟩
    · exact Submonoid.prod_mem _ fun j hj => hcM j hj
    · rw [Ideal.colon_span]
      refine Submodule.mem_colon.mpr fun j hj => ?_
      rw [smul_eq_mul, mul_assoc, ← Finset.prod_erase_mul _ _ hj, mul_assoc]
      exact Ideal.mul_mem_left _ _ (hcI j hj)

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I J K : X.IdealSheafData)

/- The colon of ideal sheaves. -/

theorem ideal_colon_le (U : X.affineOpens) :
    (I.colon K).ideal U ≤ (I.ideal U).colon (K.ideal U : Set Γ(X, U)) :=
  ideal_ofIdeals_le _ U

theorem le_colon_iff :
    J ≤ I.colon K ↔ ∀ U, J.ideal U ≤ (I.ideal U).colon (K.ideal U : Set Γ(X, U)) :=
  le_ofIdeals_iff

/-- On every affine open the sections of the colon sheaf are the colon ideal, provided the divisor
is finitely generated on every affine open: the family `U ↦ (I(U) : K(U))` is then itself an ideal
sheaf (`AlgebraicGeometry.map_colon_of_fg`), and `colon` recovers it. -/
theorem ideal_colon_of_fg (hK : ∀ U : X.affineOpens, (K.ideal U).FG) (U : X.affineOpens) :
    (I.colon K).ideal U = (I.ideal U).colon (K.ideal U : Set Γ(X, U)) := by
  refine le_antisymm (ideal_colon_le I K U) ?_
  let G : X.IdealSheafData :=
    { ideal := fun U => (I.ideal U).colon (K.ideal U : Set Γ(X, U))
      map_ideal_basicOpen := fun U f => by
        let _ : Algebra Γ(X, U) Γ(X, X.affineBasicOpen f) :=
          (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
        have : IsLocalization.Away f Γ(X, X.basicOpen f) :=
          U.2.isLocalization_of_eq_basicOpen _ _ rfl
        have h1 := I.map_ideal_basicOpen U f
        have h2 := K.map_ideal_basicOpen U f
        exact (map_colon_of_fg (Submonoid.powers f) (S := Γ(X, X.basicOpen f))
          (I.ideal U) (K.ideal U) (hK U)).trans (by rw [← h1, ← h2]; rfl) }
  have hG : G ≤ I.colon K := (le_colon_iff I G K).mpr fun _ => le_rfl
  exact hG U

end AlgebraicGeometry.Scheme.IdealSheafData
end

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory ReesAlgebra IsLocalRing Opposite TopologicalSpace

universe u

variable {A B : Type u} [CommRing A] [CommRing B] {X : Scheme.{u}}

private abbrev imageAffine (j : Spec (.of B) ⟶ X) [IsOpenImmersion j] : X.affineOpens :=
  ⟨j ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion j⟩

private def chartSections (j : Spec (.of B) ⟶ X) [IsOpenImmersion j] :
    Γ(X,(imageAffine j).1) ≃+* B :=
  ((j.appIso ⊤) ≪≫ Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv

private theorem chartSection_coeff (p : X ⟶ Spec (.of A)) (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
    (c : A →+* B) (comp : (j ≫ p) = Spec.map (CommRingCat.ofHom c)) :
    (chartSections j).toRingHom.comp ((sectionRes (le_top : (imageAffine j).1 ≤ ⊤)).comp (baseToGlobal p)) = c := by
  let V := (imageAffine j).1
  have res : (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ (j.appIso ⊤).hom) = j.appTop := by
    rw [j.appIso_hom',Scheme.Hom.map_appLE]
    exact (j.app_eq_appLE (U := ⊤)).symm
  have eq := congrArg Scheme.Hom.appTop comp
  rw [Scheme.Hom.comp_appTop] at eq
  apply RingHom.ext
  intro x
  change (((Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫
    (j.appIso ⊤).hom ≫ (Scheme.ΓSpecIso (.of B)).hom) x) = c x
  rw [← Category.assoc _ (j.appIso ⊤).hom,res,← Category.assoc p.appTop,eq,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

private theorem chartSections_extended (p : X ⟶ Spec (.of A)) (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
    (c : A →+* B) (comp : (j ≫ p) = Spec.map (CommRingCat.ofHom c)) (M : Ideal A) :
    ((extendedBaseIdeal p M).ideal (imageAffine j)).map (chartSections j).toRingHom = M.map c := by
  change (((M.map (baseToGlobal p)).map (sectionRes le_top)).map (chartSections j).toRingHom) = _
  rw [Ideal.map_map,Ideal.map_map]
  exact congrArg (fun h => M.map h) (chartSection_coeff p j c comp)

/-- A ring isomorphism carries ideal quotients to ideal quotients. -/
theorem colon_map_equiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) (D K : Ideal R) :
    (D.colon (K : Set R)).map e = (D.map e).colon (K.map e : Set S) := by
  ext s
  obtain ⟨r,rfl⟩ := e.surjective s
  rw [Ideal.mem_map_iff_of_surjective _ e.surjective]
  constructor
  · rintro ⟨v,hv,eq⟩
    obtain rfl := e.injective eq
    apply Submodule.mem_colon.mpr
    intro w hw
    obtain ⟨z,hz,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hw
    change e v * e z ∈ D.map e
    rw [← map_mul]
    exact Ideal.mem_map_of_mem e (Submodule.mem_colon.mp hv z hz)
  · intro h
    refine ⟨r,Submodule.mem_colon.mpr (fun z hz => ?_),rfl⟩
    have H := Submodule.mem_colon.mp h (e z) (Ideal.mem_map_of_mem e hz)
    change e r * e z ∈ D.map e at H
    rw [← map_mul] at H
    obtain ⟨v,hv,eq⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp H
    change r*z ∈ D
    rw [← e.injective eq]
    exact hv

/-- The weak transform, using the colon by the exceptional power. -/
abbrev residualIdealSheaf (p : X ⟶ Spec (.of A)) (M N : Ideal A) : X.IdealSheafData :=
  (extendedBaseIdeal p M).colon (extendedBaseIdeal p N)

private theorem chartSections_residual (p : X ⟶ Spec (.of A)) (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
    (c : A →+* B) (comp : (j ≫ p) = Spec.map (CommRingCat.ofHom c)) (M N : Ideal A) (fg : N.FG) :
    ((residualIdealSheaf p M N).ideal (imageAffine j)).map (chartSections j).toRingHom =
      (M.map c).colon (N.map c : Set B) := by
  change (((extendedBaseIdeal p M).colon (extendedBaseIdeal p N)).ideal _).map _ = _
  rw [Scheme.IdealSheafData.ideal_colon_of_fg _ _ (fun U => Ideal.FG.map (Ideal.FG.map fg _) _)]
  refine (colon_map_equiv (chartSections j) _ _).trans ?_
  exact congrArg₂ (fun D K : Ideal B => D.colon (K : Set B)) (chartSections_extended p j c comp M)
    (chartSections_extended p j c comp N)

private theorem idealSheaf_le_of_two_affines (U V : X.affineOpens) (covers : U.val ⊔ V.val = ⊤)
    {K L : X.IdealSheafData} (hu : K.ideal U ≤ L.ideal U) (hv : K.ideal V ≤ L.ideal V) : K ≤ L := by
  let W : Bool → X.affineOpens := fun i => if i then V else U
  apply Scheme.IdealSheafData.le_of_iSup_eq_top W
  · exact top_unique (covers.ge.trans (sup_le (le_iSup (fun i => (W i).val) false)
      (le_iSup (fun i => (W i).val) true)))
  · intro i
    cases i
    · exact hu
    · exact hv

/-- Factoring out an ideal that is principal on each member of a
two-affine cover recovers the original ideal after multiplication. -/
theorem colon_mul_eq_of_principal_cover (D E : X.IdealSheafData) (order : D ≤ E)
    (fg : ∀ W : X.affineOpens, (E.ideal W).FG) (U V : X.affineOpens)
    (cover : U.val ⊔ V.val = ⊤) (c : Γ(X,U.val)) (d : Γ(X,V.val))
    (genU : E.ideal U = Ideal.span {c}) (genV : E.ideal V = Ideal.span {d}) :
    (D.colon E) * E = D := by
  refine le_antisymm (fun W => le_colon_iff_mul_le.mp (D.ideal_colon_le E W)) ?_
  have step (W : X.affineOpens) (v : Γ(X,W.val)) (gen : E.ideal W = Ideal.span {v}) :
      D.ideal W ≤ ((D.colon E)*E).ideal W := by
    intro r hr
    obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp (gen ▸ order W hr)
    have mem : x ∈ (D.colon E).ideal W := by
      rw [D.ideal_colon_of_fg E fg W,gen,Ideal.colon_span]
      apply Submodule.mem_colon.mpr
      intro t ht
      obtain ht : t = v := ht
      subst t
      change x*v ∈ D.ideal W
      rw [mul_comm,← hx]
      exact hr
    rw [show r = x*v from hx.trans (mul_comm _ _)]
    exact Ideal.mul_mem_mul mem (gen ▸ Ideal.mem_span_singleton_self v)
  exact idealSheaf_le_of_two_affines U V cover (step U c genU) (step V d genV)

private theorem imageAffine_chart_cover {I : Ideal A} (a b : I) (gen : I = Ideal.span {a.val,b.val}) :
    (imageAffine (affineBlowupChartι I a)).val ⊔ (imageAffine (affineBlowupChartι I b)).val = ⊤ := by
  change _ ''ᵁ ⊤ ⊔ _ ''ᵁ ⊤ = ⊤
  rw [Scheme.Hom.image_top_eq_opensRange,Scheme.Hom.image_top_eq_opensRange]
  have h (c : I) : (affineBlowupChartι I c).opensRange = Proj.basicOpen (homogeneousPart I) (degreeOne I c) :=
    Proj.opensRange_awayι _ _ (degreeOne_mem I c) Nat.zero_lt_one
  exact (congrArg₂ (· ⊔ ·) (h a) (h b)).trans (two_generator_blowup_cover a b gen)

/-- The two generating chart parameters, raised to the given power,
generate the corresponding extended exceptional ideal on their own opens. -/
theorem point_blowup_exceptional_generating_cover {I : Ideal A} (a b : I)
    (gen : I = Ideal.span {a.val,b.val}) (d : ℕ) :
    let p := affineBlowupMap I
    let E := extendedBaseIdeal p (I^d)
    ∃ U V : (affineBlowup I).affineOpens, U.val ⊔ V.val = ⊤ ∧ IsAffineOpen (U.val ⊓ V.val) ∧
      E.ideal U = Ideal.span {sectionRes le_top (baseToGlobal p (a.val^d))} ∧
      E.ideal V = Ideal.span {sectionRes le_top (baseToGlobal p (b.val^d))} := by
  let p := affineBlowupMap I
  let O (v : I) := imageAffine (affineBlowupChartι I v)
  have opens (v : I) : (O v).val = Proj.basicOpen (homogeneousPart I) (degreeOne I v) := by
    change _ ''ᵁ ⊤ = _
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact Proj.opensRange_awayι _ _ (degreeOne_mem I v) Nat.zero_lt_one
  have affine : IsAffineOpen ((O a).val ⊓ (O b).val) := by
    rw [opens,opens]
    change IsAffineOpen (X := Proj (homogeneousPart I))
      (Proj.basicOpen (homogeneousPart I) (degreeOne I a) ⊓ Proj.basicOpen (homogeneousPart I) (degreeOne I b))
    rw [← Proj.basicOpen_mul (homogeneousPart I) (degreeOne I a) (degreeOne I b)]
    exact Proj.isAffineOpen_basicOpen _ _ (SetLike.mul_mem_graded (degreeOne_mem I a) (degreeOne_mem I b))
      (show 0 < 1+1 by decide)
  have principal (v : I) : (extendedBaseIdeal p (I^d)).ideal (O v) =
      Ideal.span {sectionRes le_top (baseToGlobal p (v.val^d))} := by
    let j := affineBlowupChartι I v
    let e := (chartSections j).toRingHom
    let k := coefficientToChart I v
    have comp := affineBlowupChartι_map I v
    have h := chartSections_extended p j k comp (I^d)
    have val := DFunLike.congr_fun (chartSection_coeff p j k comp) (v.val^d)
    change e (sectionRes (le_top : (O v).val ≤ ⊤) (baseToGlobal p (v.val^d))) = k (v.val^d) at val
    have h' : ((extendedBaseIdeal p (I^d)).ideal (O v)).map e =
        (Ideal.span {sectionRes le_top (baseToGlobal p (v.val^d))}).map e := by
      rw [h,Ideal.map_pow,map_ideal_coefficientToChart,Ideal.span_singleton_pow,
        Ideal.map_span,Set.image_singleton,val,map_pow]
    have heq (K : Ideal Γ(affineBlowup I,(O v).val)) : (K.map e).comap e = K :=
      Ideal.comap_map_of_bijective e (chartSections j).bijective
    exact (heq _).symm.trans ((congrArg (Ideal.comap e) h').trans (heq _))
  exact ⟨O a,O b,imageAffine_chart_cover a b gen,affine,principal a,principal b⟩

private theorem extended_le_on_chart_iff {I : Ideal A} (a : I) (M N : Ideal A) :
    let j := affineBlowupChartι I a
    let p := affineBlowupMap I
    (extendedBaseIdeal p M).ideal (imageAffine j) ≤ (extendedBaseIdeal p N).ideal (imageAffine j) ↔
      M.map (coefficientToChart I a) ≤ N.map (coefficientToChart I a) := by
  let j := affineBlowupChartι I a
  let p := affineBlowupMap I
  let e := (chartSections j).toRingHom
  have cmp (K : Ideal A) := chartSections_extended p j _ (affineBlowupChartι_map I a) K
  constructor
  · intro h
    exact (cmp M) ▸ (cmp N) ▸ (Ideal.map_mono (f := e) h)
  · intro h
    have H := Ideal.comap_mono (f := e) h
    rw [← cmp M,← cmp N] at H
    have eq (K : Ideal Γ(affineBlowup I,(imageAffine j).val)) : (K.map e).comap e = K :=
      Ideal.comap_map_of_bijective e (chartSections j).bijective
    exact (eq _).ge.trans (H.trans (eq _).le)

variable [IsRegularLocalRing A]

/-- Divisibility on one parameter chart determines divisibility on the
entire point blowup, including the other chart. -/
theorem exceptional_power_le_iff_chart (dim : ringKrullDim A = 2) (a b : maximalIdeal A)
    (gen : maximalIdeal A = Ideal.span {a.val,b.val}) (M : Ideal A) (d : ℕ) :
    let m := maximalIdeal A
    let p := affineBlowupMap m
    extendedBaseIdeal p M ≤ extendedBaseIdeal p (m^d) ↔
      M.map (coefficientToChart m a) ≤ Ideal.span {coefficientToChart m a a.val ^ d} := by
  let m := maximalIdeal A
  have cmp (c : m) : (m^d).map (coefficientToChart m c) = Ideal.span {coefficientToChart m c c.val ^ d} := by
    rw [Ideal.map_pow,map_ideal_coefficientToChart,Ideal.span_singleton_pow]
  constructor
  · intro h
    exact ((extended_le_on_chart_iff a M (m^d)).mp (h _)).trans_eq (cmp a)
  · intro h
    apply idealSheaf_le_of_two_affines _ _ (imageAffine_chart_cover a b gen)
    · exact (extended_le_on_chart_iff a M (m^d)).mpr (h.trans_eq (cmp a).symm)
    · apply (extended_le_on_chart_iff b M (m^d)).mpr
      rw [cmp,Ideal.map_le_iff_le_comap]
      intro x hx
      exact Ideal.mem_span_singleton.mpr (parameter_chart_order_transfer dim a b gen x d
        (Ideal.mem_span_singleton.mp (h (Ideal.mem_map_of_mem _ hx))))

private theorem artinian_residual_affine (dim : ringKrullDim A = 2) (a b : maximalIdeal A)
    (gen : maximalIdeal A = Ideal.span {a.val,b.val}) (M : Ideal A) {n d : ℕ}
    (contains : maximalIdeal A ^ n ≤ M)
    (order : extendedBaseIdeal (affineBlowupMap (maximalIdeal A)) M ≤
      extendedBaseIdeal (affineBlowupMap (maximalIdeal A)) (maximalIdeal A ^ d))
    (maximal : ¬ extendedBaseIdeal (affineBlowupMap (maximalIdeal A)) M ≤
      extendedBaseIdeal (affineBlowupMap (maximalIdeal A)) (maximalIdeal A ^ (d+1))) :
    let p := affineBlowupMap (maximalIdeal A)
    let L := residualIdealSheaf p M (maximalIdeal A ^ d)
    let U := imageAffine (affineBlowupChartι (maximalIdeal A) a)
    IsArtinianRing (Γ(affineBlowup (maximalIdeal A), U.val) ⧸ L.ideal U) := by
  let m := maximalIdeal A
  let j := affineBlowupChartι m a
  let p := affineBlowupMap m
  let L := residualIdealSheaf p M (m^d)
  let U := imageAffine j
  have comparison := chartSections_residual p j (coefficientToChart m a) (affineBlowupChartι_map m a)
    M (m^d) (IsNoetherian.noetherian _)
  rw [Ideal.map_pow,map_ideal_coefficientToChart,Ideal.span_singleton_pow,Ideal.colon_span] at comparison
  have := residual_parameter_chart_artinian dim a b gen M contains
    ((exceptional_power_le_iff_chart dim a b gen M d).mp order)
    (fun h => maximal ((exceptional_power_le_iff_chart dim a b gen M (d+1)).mpr h))
  exact (Ideal.quotientEquiv (L.ideal U) (residualChartIdeal a M d) (chartSections j) comparison.symm).symm.isArtinianRing

private theorem finite_discrete_subscheme_of_two_affines (U V : X.affineOpens) (covers : U.val ⊔ V.val = ⊤)
    (L : X.IdealSheafData) [IsArtinianRing (Γ(X,U.val) ⧸ L.ideal U)] [IsArtinianRing (Γ(X,V.val) ⧸ L.ideal V)] :
    Finite L.subscheme ∧ DiscreteTopology L.subscheme := by
  let f := L.subschemeCover.f U
  let g := L.subschemeCover.f V
  have of' : IsOpenImmersion f := L.subschemeCover.map_prop U
  have og : IsOpenImmersion g := L.subschemeCover.map_prop V
  have fu : Finite (Spec (L.subschemeCover.X U)) := inferInstanceAs (Finite (PrimeSpectrum (Γ(X,U.val) ⧸ L.ideal U)))
  have fv : Finite (Spec (L.subschemeCover.X V)) := inferInstanceAs (Finite (PrimeSpectrum (Γ(X,V.val) ⧸ L.ideal V)))
  have du : DiscreteTopology (Spec (L.subschemeCover.X U)) :=
    inferInstanceAs (DiscreteTopology (PrimeSpectrum (Γ(X,U.val) ⧸ L.ideal U)))
  have dv : DiscreteTopology (Spec (L.subschemeCover.X V)) :=
    inferInstanceAs (DiscreteTopology (PrimeSpectrum (Γ(X,V.val) ⧸ L.ideal V)))
  have onChart (z : L.subscheme) : z ∈ Set.range f ∨ z ∈ Set.range g := by
    have mem : L.subschemeι z ∈ U.val ⊔ V.val := covers ▸ (Set.mem_univ _)
    change z ∈ f.opensRange ∨ z ∈ g.opensRange
    rw [show f.opensRange = _ from L.opensRange_subschemeCover_map U,
      show g.opensRange = _ from L.opensRange_subschemeCover_map V]
    exact mem
  have all : Set.range f ∪ Set.range g = Set.univ := Set.eq_univ_of_forall onChart
  have fin : Finite L.subscheme := Set.finite_univ_iff.mp
    (all ▸ ((Set.finite_range f).union (Set.finite_range g)))
  refine ⟨fin,discreteTopology_iff_isOpen_singleton.mpr (fun z => ?_)⟩
  obtain ⟨t,rfl⟩ | ⟨t,rfl⟩ := onChart z
  · simpa only [Set.image_singleton] using f.isOpenMap {t} (isOpen_discrete _)
  · simpa only [Set.image_singleton] using g.isOpenMap {t} (isOpen_discrete _)

/-- At the largest exceptional order the residual scheme is finite as a set
of points and is discrete. All of these points are closed in the blowup. -/
theorem regular_point_residual_finite (dim : ringKrullDim A = 2) (M : Ideal A) {n d : ℕ}
    (contains : maximalIdeal A ^ n ≤ M)
    (order : extendedBaseIdeal (affineBlowupMap (maximalIdeal A)) M ≤
      extendedBaseIdeal (affineBlowupMap (maximalIdeal A)) (maximalIdeal A ^ d))
    (maximal : ¬ extendedBaseIdeal (affineBlowupMap (maximalIdeal A)) M ≤
      extendedBaseIdeal (affineBlowupMap (maximalIdeal A)) (maximalIdeal A ^ (d+1))) :
    let m := maximalIdeal A
    let L := residualIdealSheaf (affineBlowupMap m) M (m^d)
    Finite L.subscheme ∧ DiscreteTopology L.subscheme ∧ (L.support : Set (affineBlowup m)).Finite ∧
      ∀ z ∈ L.support, IsClosed ({z} : Set (affineBlowup m)) := by
  let m := maximalIdeal A
  let L := residualIdealSheaf (affineBlowupMap m) M (m^d)
  obtain ⟨a,b,gen,-⟩ := regular_surface_maximalIdeal_generators dim
  have rev : m = Ideal.span {b.val,a.val} := by rw [Set.pair_comm]; exact gen
  have := artinian_residual_affine dim a b gen M contains order maximal
  have := artinian_residual_affine dim b a rev M contains order maximal
  obtain ⟨fin,disc⟩ := finite_discrete_subscheme_of_two_affines _ _ (imageAffine_chart_cover a b gen) L
  have hRange := L.range_subschemeι
  refine ⟨fin,disc,hRange ▸ Set.finite_range L.subschemeι,?_⟩
  intro z hz
  obtain ⟨y,rfl⟩ := hRange.ge hz
  simpa only [Set.image_singleton] using (Scheme.Hom.isClosedEmbedding L.subschemeι).isClosedMap
    {y} (isClosed_discrete _)

end Resolution.Lipman
