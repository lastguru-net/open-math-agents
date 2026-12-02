import research.Resolution.ResidualFactorization

/-! The residual colength decrease on the exceptional fiber of a global
surface point blowup. -/
noncomputable section

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Scheme.IdealSheafData
universe u

variable {X Y : Scheme.{u}}

/-- The length of the quotient by an ideal is preserved by an isomorphism
of coefficient rings. -/
theorem quotient_length_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R) :
    Module.length R (R ⧸ I) = Module.length S (S ⧸ I.map e) := by
  let q := Ideal.quotientEquiv I (I.map e) e rfl
  have equ : Module.length (R ⧸ I) (R ⧸ I) = Module.length (S ⧸ I.map e) (S ⧸ I.map e) := by
    apply WithBot.coe_injective
    rw [Module.coe_length,Module.coe_length]
    exact Order.krullDim_eq_of_orderIso q.idealComapOrderIso.symm
  exact (Module.length_eq_of_surjective (S := R) (R := R ⧸ I) (M := R ⧸ I) Ideal.Quotient.mk_surjective).trans
    (equ.trans (Module.length_eq_of_surjective (S := S) (R := S ⧸ I.map e) (M := S ⧸ I.map e)
      Ideal.Quotient.mk_surjective).symm)

/-- Local colength at an ambient scheme point. -/
abbrev stalkColength (I : X.IdealSheafData) (x : X) :=
  Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ I.stalkIdeal x)

/-- A morphism inducing an isomorphism at a stalk preserves its local
colength for every pulled-back ideal. -/
theorem stalkColength_comap (f : Y ⟶ X) (I : X.IdealSheafData) (y : Y) [IsIso (f.stalkMap y)] :
    stalkColength (I.comap f) y = stalkColength I (f y) := by
  unfold stalkColength
  rw [stalkIdeal_comap]
  exact (quotient_length_ringEquiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv _).symm

/-- An embedded point that is closed in its domain is closed in the ambient
space when it belongs to a closed subset contained in the image. -/
private theorem closed_image_point_of_fiber {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
    {φ : P → B} (emb : Topology.IsEmbedding φ) {F : Set B} (hF : IsClosed F) (inside : F ⊆ Set.range φ)
    {w : P} (cw : IsClosed {w}) (hw : φ w ∈ F) : IsClosed ({φ w} : Set B) := by
  obtain ⟨C,hC,eq⟩ := emb.isInducing.image_eq_isClosed_inter_range cw
  rw [Set.image_singleton] at eq
  have e : ({φ w} : Set B) = C ∩ F := by
    apply Set.Subset.antisymm
    · exact Set.singleton_subset_iff.mpr ⟨(eq.le (Set.mem_singleton _)).1,hw⟩
    · intro z hz
      exact eq.ge ⟨hz.1,inside hz.2⟩
  exact e ▸ hC.inter hF

/-- The points of the residual local scheme correspond exactly to the
global residual points above the chosen center. The correspondence
preserves the local quotient lengths and closedness. -/
theorem residual_fiber_equiv [IsLocallyNoetherian X] (x : X) (closed : IsClosed {x})
    (I : X.IdealSheafData) (d : ℕ) :
    let A := X.presheaf.stalk x
    let m := maximalIdeal A
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    let p := affineBlowupMap m
    let L := residualIdealSheaf p (I.stalkIdeal x) (m^d)
    let G := pointResidualIdeal x closed I d
    let F := {z : blowUp C | z ∈ G.support ∧ blowUpπ C z = x}
    (∀ w ∈ L.support, IsClosed ({w} : Set (affineBlowup m))) →
      ∃ e : L.subscheme ≃ F, ∀ w, IsClosed ({(e w).val} : Set (blowUp C)) ∧
        stalkColength G (e w).val = stalkColength L (L.subschemeι w) := by
  intro A m C p L G F localClosed
  obtain ⟨φ,H,pre,iso⟩ := point_blowup_stalk_square x closed
  have comap : G.comap φ = L := point_residual_comap_square x closed I d φ H
  have support (w : affineBlowup m) : w ∈ L.support ↔ φ w ∈ G.support := by
    rw [← comap,support_comap]; rfl
  have : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))
  have : IsProper p := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have above (w : affineBlowup m) (hw : w ∈ L.support) : blowUpπ C (φ w) = x := by
    have cp : IsClosed ({p w} : Set (Spec A)) := by simpa using p.isClosedMap {w} (localClosed w hw)
    have eqp : p w = closedPoint A := PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal ((p w).isClosed_singleton_iff_isMaximal.mp cp))
    exact (congrArg (fun (j : affineBlowup m ⟶ X) => j w) H.w).trans
      ((congrArg (X.fromSpecStalk x) eqp).trans Scheme.fromSpecStalk_closedPoint)
  have inside : (blowUpπ C ⁻¹' ({x} : Set X)) ⊆ Set.range φ := by
    intro z hz
    obtain ⟨w,hw,-⟩ := Scheme.exists_preimage_of_isPullback H z (closedPoint A)
      ((show blowUpπ C z = x from hz).trans Scheme.fromSpecStalk_closedPoint.symm)
    exact ⟨w,hw⟩
  have hm (w : L.subscheme) : L.subschemeι w ∈ L.support := L.range_subschemeι.le (Set.mem_range_self w)
  let g (w : L.subscheme) : F := ⟨φ (L.subschemeι w),(support _).mp (hm w),above _ (hm w)⟩
  have sur : Function.Surjective g := by
    intro z
    obtain ⟨w,hw⟩ := inside z.property.2
    have mL := (support w).mpr (hw ▸ z.property.1)
    obtain ⟨t,ht⟩ := L.range_subschemeι.ge mL
    exact ⟨t,Subtype.ext ((congrArg φ ht).trans hw)⟩
  let e := Equiv.ofBijective g ⟨fun _ _ h => L.subschemeι.isClosedEmbedding.injective
    (φ.isEmbedding.injective (congrArg Subtype.val h)),sur⟩
  refine ⟨e,fun w => ⟨closed_image_point_of_fiber φ.isEmbedding (closed.preimage (blowUpπ C).continuous)
    inside (localClosed _ (hm w)) (above _ (hm w)),?_⟩⟩
  exact (stalkColength_comap φ G (L.subschemeι w)).symm.trans
    (congrArg (fun J => stalkColength J (L.subschemeι w)) comap)

/-- For a closed regular surface point of any locally Noetherian scheme,
one blowup replaces its contribution to the colength by a strictly smaller
sum over the global exceptional fiber. -/
theorem global_point_residual_fiber_decreases [IsLocallyNoetherian X] (x : X) (closed : IsClosed {x})
    [IsRegularLocalRing (X.presheaf.stalk x)] (dim : ringKrullDim (X.presheaf.stalk x) = 2)
    (I : X.IdealSheafData) {n : ℕ} (contains : maximalIdeal (X.presheaf.stalk x)^n ≤ I.stalkIdeal x)
    (small : I.stalkIdeal x ≤ maximalIdeal (X.presheaf.stalk x)) :
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧
      let G := pointResidualIdeal x closed I d
      let F := {z : blowUp C | z ∈ G.support ∧ blowUpπ C z = x}
      G * (C^d).comap (blowUpπ C) = I.comap (blowUpπ C) ∧
      (∀ z : F, IsClosed ({z.val} : Set (blowUp C)) ∧ IsRegularLocalRing ((blowUp C).presheaf.stalk z.val) ∧
        ringKrullDim ((blowUp C).presheaf.stalk z.val) = 2) ∧
      ∃ _ : Fintype F, (∑ z : F, stalkColength G z.val) < stalkColength I x := by
  let A := X.presheaf.stalk x
  let m := maximalIdeal A
  let p := affineBlowupMap m
  let C := vanishingIdeal (⟨{x},closed⟩ : Closeds X)
  let M := I.stalkIdeal x
  obtain ⟨d,pos,bound,_,factor,_,cl,localFin,sum,strict⟩ := regular_point_weak_transform dim M contains small
  let L := residualIdealSheaf p M (m^d)
  let G := pointResidualIdeal x closed I d
  let F := {z : blowUp C | z ∈ G.support ∧ blowUpπ C z = x}
  obtain ⟨e,he⟩ := residual_fiber_equiv x closed I d cl
  let ff : Fintype F := Fintype.ofEquiv _ e
  refine ⟨d,pos,bound,global_weak_transform_factorization x closed I d factor,?_,ff,?_⟩
  · intro z
    obtain ⟨w,rfl⟩ := e.surjective z
    exact ⟨(he w).1,global_point_blowup_regular_over_center x closed dim _ (he w).1 (e w).property.2⟩
  · calc
      (∑ z : F, stalkColength G z.val) = ∑ w : L.subscheme, stalkColength G (e w).val :=
        (e.sum_comp (fun z : F => stalkColength G z.val)).symm
      _ = ∑ w : L.subscheme, stalkColength L (L.subschemeι w) := Finset.sum_congr rfl fun w _ => (he w).2
      _ < stalkColength I x := sum.trans_lt strict

end Resolution.Lipman
