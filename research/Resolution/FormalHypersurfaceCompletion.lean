import research.Resolution.FormalHypersurfaceChart
import research.Resolution.BlowupChartEquiv
import research.Resolution.AffineConicSingularCenter
import research.Resolution.CompletionOfQuotient
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! The completed local ring on the blowup of a formal surface double point
is the formal hypersurface given by its divided equation. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
set_option maxHeartbeats 450000
variable (k : Type u) [Field k]

theorem chart_noetherian : IsNoetherianRing (Ring k) := by
  let f := affineBlowUpAlgebra.presentationHom (X 0) X (variable_mem k)
  apply isNoetherianRing_of_surjective _ _ f.toRingHom
  apply affineBlowUpAlgebra.presentationHom_surjective
  rw [Set.insert_eq_of_mem (Set.mem_range_self (0 : Fin 3))]
  exact maximalIdeal_eq_span_range_X _ _

private theorem completion_under_equiv {A D : Type*} [CommRing A] [CommRing D]
    (m : Ideal A) (d : A ≃+* D) :
    ∃ e : AdicCompletion m A ≃+* AdicCompletion (m.map d.toRingHom) D,
      ∀ a, e (AdicCompletion.of _ A a) = AdicCompletion.of _ D (d a) :=
  completion_equiv_of_quotients m _ d.toRingHom
    (fun _ => Ideal.quotientEquiv _ _ d (Ideal.map_pow _ _ _).symm)
    (fun _ _ => rfl)

/-- Completion at the point lying over the chart origin commutes with imposing
a centered equation, including the images of all elements of the ambient chart. -/
private theorem complete_quotient_chart {C S D : Type*} [CommRing C] [CommRing S] [CommRing D]
    [IsNoetherianRing C] (M : Ideal C) [M.IsMaximal] (f : C →+* S)
    (E : AdicCompletion M C ≃+* S) (hE : ∀ x, E (AdicCompletion.of M C x) = f x)
    (G : C) (centered : G ∈ M) (d : (C ⧸ Ideal.span {G}) ≃+* D) :
    ∃ (p : Ideal D) (hp : p.IsMaximal), letI := hp.isPrime
      let L := Localization.AtPrime p
      p.comap (d.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {G}))) = M ∧
      ∃ e : AdicCompletion (R := L) (maximalIdeal L) L ≃+*
          (S ⧸ Ideal.span {f G}), ∀ x : C,
        e (AdicCompletion.of _ L (algebraMap D L (d (Ideal.Quotient.mk _ x)))) =
          Ideal.Quotient.mk _ (f x) := by
  let J := Ideal.span {G}
  let π := Ideal.Quotient.mk J
  let m := M.map π
  have hm : m.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact (Ideal.span_singleton_le_iff_mem _).mpr centered)
  let p := m.map d.toRingHom
  have hp : p.IsMaximal := (Ideal.isMaximal_map_iff_of_bijective _ d.bijective).mpr hm
  refine ⟨p,hp,?_,?_⟩
  · change ((M.map π).map d.toRingHom).comap (d.toRingHom.comp π) = M
    rw [← Ideal.comap_comap,Ideal.comap_map_of_bijective d.toRingHom (show Function.Bijective d.toRingHom from d.bijective),
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,← RingHom.ker_eq_comap_bot,Ideal.mk_ker,
      sup_of_le_left ((Ideal.span_singleton_le_iff_mem _).mpr centered)]
  let L := Localization.AtPrime p
  let A := AdicCompletion M C
  have mapJ : Ideal.span {f G} = (J.map (algebraMap C A)).map E.toRingHom := by
    rw [Ideal.map_map,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun x => Ideal.span {x}) (hE G).symm
  let Q := Ideal.quotientEquiv _ _ E mapJ
  let T := adicCompletionQuotientRingEquiv M J
  obtain ⟨H,hH⟩ := completion_under_equiv (A := C ⧸ J) (D := D) m d
  obtain ⟨l,hl⟩ := completion_equiv_at_maximal p
  refine ⟨l.symm.trans (H.symm.trans (T.symm.trans Q)),fun x => ?_⟩
  change Q (T.symm (H.symm (l.symm (AdicCompletion.of _ L
    (algebraMap D L (d (π x))))))) = _
  rw [← hl, RingEquiv.symm_apply_apply, ← hH, RingEquiv.symm_apply_apply]
  have base := adicCompletionQuotientRingEquiv_algebraMap M J x
  change T (Ideal.Quotient.mk _ (AdicCompletion.of _ C x)) = AdicCompletion.of m _ (π x) at base
  rw [← base,RingEquiv.symm_apply_apply]
  change Ideal.Quotient.mk _ (E (AdicCompletion.of _ C x)) = _
  rw [hE]

/-- Projection onto the formal hypersurface. -/
abbrev surfaceProjection (F : Series k) := Ideal.Quotient.mk (Ideal.span {F})
/-- The first affine chart of the blowup of the formal hypersurface at its closed point. -/
abbrev surfaceChart (F : Series k) : Type u :=
  affineBlowUpAlgebra ((maximalIdeal (Series k)).map (surfaceProjection k F))
    (surfaceProjection k F (X 0))

private def surfaceChartMapData (F : Series k) :
    {f : Ring k →+* surfaceChart k F // f.comp (coeffMap k) =
      (algebraMap (Series k ⧸ Ideal.span {F}) (surfaceChart k F)).comp (surfaceProjection k F)} := by
  let π := surfaceProjection k F
  let j := algebraMap (Series k ⧸ Ideal.span {F}) (surfaceChart k F)
  let β := j.comp π
  have reg : β (X 0) ∈ nonZeroDivisors _ := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  have gen : (maximalIdeal (Series k)).map β = Ideal.span {β (X 0)} := by
    rw [show β = j.comp π from rfl,← Ideal.map_map]
    exact affineBlowUpAlgebra.map_algebraMap_eq_span_singleton
      (Ideal.mem_map_of_mem π (variable_mem k 0))
  exact ⟨affineBlowUpAlgebra.lift β (variable_mem k 0) reg gen,
    affineBlowUpAlgebra.lift_comp_algebraMap β (variable_mem k 0) reg gen⟩

/-- The pullback from the ambient blowup chart to the chart of the surface.
It is determined by the map on the original coefficients. -/
def surfaceChartMap (F : Series k) : Ring k →+* surfaceChart k F := (surfaceChartMapData k F).1

theorem surfaceChartMap_coeff (F s : Series k) :
    surfaceChartMap k F (coeffMap k s) = algebraMap _ _ (surfaceProjection k F s) :=
  RingHom.congr_fun (surfaceChartMapData k F).2 s

theorem surfaceChartMap_unique (F : Series k) (f : Ring k →+* surfaceChart k F)
    (h : ∀ s, f (coeffMap k s) = algebraMap _ _ (surfaceProjection k F s)) : f = surfaceChartMap k F := by
  let π := surfaceProjection k F
  let β := (algebraMap (Series k ⧸ Ideal.span {F}) (surfaceChart k F)).comp π
  have reg : β (X 0) ∈ nonZeroDivisors _ := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  exact affineBlowUpAlgebra.chart_map_ext (variable_mem k 0) β reg (RingHom.ext h) (surfaceChartMapData k F).2

theorem surfaceChartMap_surjective_of_double_point (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) :
    Function.Surjective (surfaceChartMap k F) := by
  obtain ⟨G,_,_,_,d,hd⟩ := double_point_chart k F q initial nonzero
  rw [← surfaceChartMap_unique k F (d.toRingHom.comp (Ideal.Quotient.mk _)) hd]
  exact d.surjective.comp Ideal.Quotient.mk_surjective

/-- At the direction [1:0:0] on a nonzero quadratic tangent cone, the completed
local ring of the actual first blowup chart is k[[x,u,v]]/(H), where
F(x,xu,xv) = x² H. The isomorphism respects the pullback of every formal series. -/
theorem completed_double_point_chart_at_center (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation)
    (nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) (onConic : q.xx = 0) :
    let π := surfaceProjection k F
    let D := surfaceChart k F
    ∃ (H : Series k) (p : Ideal D) (hp : p.IsMaximal), letI := hp.isPrime
      let L := Localization.AtPrime p
      p.comap (surfaceChartMap k F) = center k ∧
      formalBlowupSubstitution k F = X 0 ^ 2 * H ∧ constantCoeff H = 0 ∧
        ∃ e : AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series k ⧸ Ideal.span {H}),
          ∀ f : Series k, e (AdicCompletion.of _ L (algebraMap D L (algebraMap _ D (π f)))) =
            Ideal.Quotient.mk _ (formalBlowupSubstitution k f) := by
  obtain ⟨G,_,transform,h0,d,hd⟩ := double_point_chart k F q initial nonzero
  have centered : G ∈ center k := h0.trans onConic
  let := chart_noetherian k
  obtain ⟨E,hE⟩ := completion_toSeries k
  obtain ⟨p,hp,hcenter,e,he⟩ := complete_quotient_chart (C := Ring k) (S := Series k) (D := surfaceChart k F) (center k) (toSeries k) E hE G centered d
  have map_eq := surfaceChartMap_unique k F (d.toRingHom.comp (Ideal.Quotient.mk _)) hd
  rw [map_eq] at hcenter
  refine ⟨toSeries k G,p,hp,hcenter,transform,h0.trans onConic,e,fun f => ?_⟩
  have h := he (coeffMap k f)
  rw [toSeries_coeff,hd f] at h
  exact h

/-- The completed chart equation with its map on original coefficients. -/
theorem completed_double_point_chart (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation)
    (nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) (onConic : q.xx = 0) :
    let π := surfaceProjection k F
    let D := surfaceChart k F
    ∃ (H : Series k) (p : Ideal D) (hp : p.IsMaximal), letI := hp.isPrime
      let L := Localization.AtPrime p
      formalBlowupSubstitution k F = X 0 ^ 2 * H ∧
        ∃ e : AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series k ⧸ Ideal.span {H}),
          ∀ f : Series k, e (AdicCompletion.of _ L (algebraMap D L (algebraMap _ D (π f)))) =
            Ideal.Quotient.mk _ (formalBlowupSubstitution k f) := by
  obtain ⟨H,p,hp,_,hF,_,E,hE⟩ := completed_double_point_chart_at_center k F q initial nonzero onConic
  exact ⟨H,p,hp,hF,E,hE⟩

/-- Isomorphic local rings have isomorphic completions at their maximal ideals. -/
theorem completion_local_equiv {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (d : A ≃+* B) :
    Nonempty (AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B) := by
  obtain ⟨E,_⟩ := completion_under_equiv (maximalIdeal A) d
  rw [map_maximalIdeal_of_surjective d.toRingHom d.surjective] at E
  exact ⟨E⟩

/-- At the centered direction of a formal double point, the scheme stalk on the
blowup has the divided formal equation. At a singular direction a good coordinate
for the original conic remains good whenever the new equation has quadratic part r. -/
theorem completed_double_point_stalk_at_center (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation)
    (nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0)
    (direction : ![1, 0, 0] ∈ q.form.radical) (good : GoodConicCoordinate q.form (LinearMap.proj 0)) :
    let π := surfaceProjection k F
    let J := (maximalIdeal (Series k)).map π
    let x : J := ⟨π (X 0), Ideal.mem_map_of_mem π (variable_mem k 0)⟩
    ∃ (z : PrimeSpectrum (surfaceChart k F)) (H : Series k),
      z.asIdeal.IsMaximal ∧ z.asIdeal.comap (surfaceChartMap k F) = center k ∧
      formalBlowupSubstitution k F = X 0 ^ 2 * H ∧
      (let L := (affineBlowUp J).presheaf.stalk (affineBlowUp.chart J x z)
       Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series k ⧸ Ideal.span {H}))) ∧
      ∀ r : TernaryConicCoefficients k, truncTotal 3 H = r.equation →
        GoodConicCoordinate r.form (LinearMap.proj 0) := by
  let π := surfaceProjection k F
  let J := (maximalIdeal (Series k)).map π
  let x : J := ⟨π (X 0), Ideal.mem_map_of_mem π (variable_mem k 0)⟩
  have onConic := (QuadraticMap.mem_radical_iff'.mp direction).1
  have xx : q.xx = 0 := by
    simpa [TernaryConicCoefficients.form, ternaryConic_apply] using onConic
  obtain ⟨H,p,hp,hcenter,hF,_,E,_⟩ := completed_double_point_chart_at_center k F q initial nonzero xx
  let z : PrimeSpectrum (surfaceChart k F) := ⟨p,hp.isPrime⟩
  refine ⟨z,H,hp,hcenter,hF,?_,fun r hr => q.good_coordinate_on_formal_chart_transform r initial direction hF hr good⟩
  let d := openChartStalk (B := surfaceChart k F) (affineBlowUp.chart J x) z
  obtain ⟨l⟩ := completion_local_equiv d
  exact ⟨l.trans E⟩

/-- The completed stalk and the persistent conic coordinate. -/
theorem completed_double_point_stalk (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation)
    (nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0)
    (direction : ![1, 0, 0] ∈ q.form.radical) (good : GoodConicCoordinate q.form (LinearMap.proj 0)) :
    let π := surfaceProjection k F
    let J := (maximalIdeal (Series k)).map π
    let x : J := ⟨π (X 0), Ideal.mem_map_of_mem π (variable_mem k 0)⟩
    ∃ (z : PrimeSpectrum (surfaceChart k F)) (H : Series k),
      z.asIdeal.IsMaximal ∧ formalBlowupSubstitution k F = X 0 ^ 2 * H ∧
      (let L := (affineBlowUp J).presheaf.stalk (affineBlowUp.chart J x z)
       Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series k ⧸ Ideal.span {H}))) ∧
      ∀ r : TernaryConicCoefficients k, truncTotal 3 H = r.equation →
        GoodConicCoordinate r.form (LinearMap.proj 0) := by
  obtain ⟨z,H,hz,_,hF,E,hgood⟩ := completed_double_point_stalk_at_center k F q initial nonzero direction good
  exact ⟨z,H,hz,hF,E,hgood⟩

end Resolution.Lipman.FormalPointChart
