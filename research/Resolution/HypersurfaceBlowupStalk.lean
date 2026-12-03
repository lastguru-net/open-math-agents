import research.Resolution.PointHypersurfaceChart
import research.Resolution.AffineConicSingularCenter

/-! Local rings of the point blowup of an affine hypersurface double point. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry MvPolynomial CategoryTheory
universe u
variable {k : Type u} [Field k]
private abbrev P (k : Type u) [Field k] := MvPolynomial (Fin 3) k

/-- For an affine hypersurface with a nonzero quadratic tangent cone, the first
point-blowup chart has a divided equation G, and all its actual scheme stalks
are the hypersurface quotients of the corresponding ambient local rings. -/
theorem point_blowup_double_point_local_equations (F : P k) (t : TernaryConicCoefficients k)
    (initial : F - t.equation ∈ (idealOfVars (Fin 3) k)^3)
    (nonzero : planeConic t.xx t.xy t.xz t.yy t.yz t.zz ≠ 0) :
    let q := Ideal.Quotient.mk (Ideal.span {F})
    let J := (idealOfVars (Fin 3) k).map q
    ∃ (G : P k) (j : Spec (.of (P k ⧸ Ideal.span {G})) ⟶ affineBlowUp J),
      IsOpenImmersion j ∧ firstBlowupSubstitution k F = (X 0)^2*G ∧
      exceptionalPlaneRestriction k G = planeConic t.xx t.xy t.xz t.yy t.yz t.zz ∧
      Set.range j = Set.range (affineBlowUp.chart J ⟨q (X 0), Ideal.mem_map_of_mem q
        (Ideal.subset_span (Set.mem_range_self (0 : Fin 3)))⟩) ∧
      ∀ z : PrimeSpectrum (P k ⧸ Ideal.span {G}),
        let m := z.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {G}))
        Nonempty (((affineBlowUp J).presheaf.stalk (j z)) ≃+*
          (Localization.AtPrime m ⧸ Ideal.span {algebraMap (P k) (Localization.AtPrime m) G})) := by
  let q := Ideal.Quotient.mk (Ideal.span {F})
  let J := (idealOfVars (Fin 3) k).map q
  let x : J := ⟨q (X 0), Ideal.mem_map_of_mem q (Ideal.subset_span (Set.mem_range_self (0 : Fin 3)))⟩
  obtain ⟨G,div,exc⟩ := t.exists_chart_transform initial
  obtain ⟨e,_⟩ := point_hypersurface_chart F G 2 div (exc ▸ nonzero)
  let α := Spec.map e.toCommRingCatIso.hom
  let j := α ≫ affineBlowUp.chart J x
  have : IsIso α := inferInstanceAs (IsIso (Spec.map e.toCommRingCatIso.hom))
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (α ≫ affineBlowUp.chart J x))
  refine ⟨G,j,inferInstance,div,exc, ?_, fun z ↦ ?_⟩
  · change Set.range (affineBlowUp.chart J x ∘ α) = _
    rw [Set.range_comp, (TopCat.epi_iff_surjective _).mp (inferInstance : Epi α.base) |>.range_eq,
      Set.image_univ]
  · exact ⟨(openChartStalk j z).trans (hypersurfaceLocalEquiv G z.asIdeal).symm⟩

end Resolution.Lipman
