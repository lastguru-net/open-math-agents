import research.Resolution.DoubleLineChartPresentation

/-! Regularity on the exceptional line in the actual point blowup of a hypersurface
with double tangent plane, over a field of arbitrary characteristic. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory
universe u
variable {k : Type u} [Field k]
private abbrev P (k : Type u) [Field k] := MvPolynomial (Fin 3) k

/-- The center ideal of the origin on a hypersurface in affine three-space. -/
abbrev hypersurfaceOriginIdeal (F : MvPolynomial (Fin 3) k) :=
  (MvPolynomial.idealOfVars (Fin 3) k).map (Ideal.Quotient.mk (Ideal.span {F}))

/-- The first affine chart of the point blowup of a hypersurface through the origin. -/
abbrev firstHypersurfaceBlowupChart (F : MvPolynomial (Fin 3) k) :=
  affineBlowUpAlgebra (hypersurfaceOriginIdeal F) (Ideal.Quotient.mk (Ideal.span {F}) (MvPolynomial.X 0))

/-- The point with coordinates (0,r,0) on the doubled exceptional line. -/
def doubleLineExceptionalPoint (h : Polynomial k) (b c : P k) (r : k) :
    PrimeSpectrum (P k ⧸ Ideal.span {doubleLineChart h b c}) := by
  let ev := (MvPolynomial.aeval ![0,r,0] : P k →ₐ[k] k).toRingHom
  have zero : ev (doubleLineChart h b c) = 0 := by simp [ev,doubleLineChart]
  let g := Ideal.Quotient.lift (Ideal.span {doubleLineChart h b c}) ev
    (fun _ hz => ((Ideal.span_singleton_le_iff_mem (RingHom.ker ev)).mpr zero) hz)
  exact ⟨RingHom.ker g, RingHom.ker_isPrime g⟩

private theorem point_comap (h : Polynomial k) (b c : P k) (r : k) :
    (doubleLineExceptionalPoint h b c r).asIdeal.comap (Ideal.Quotient.mk _) = doubleLinePointIdeal r := by
  ext f
  rfl

/-- If the first affine blowup chart is a normal domain, every rational exceptional
coordinate outside the zero set of a nonzero polynomial of degree at most three
has a regular scheme stalk. The chart and polynomial are constructed from F. -/
theorem point_blowup_double_line_regular_away (F : P k)
    (initial : F - (MvPolynomial.X 2)^2 ∈ (MvPolynomial.idealOfVars (Fin 3) k)^3)
    [IsDomain (firstHypersurfaceBlowupChart F)] [IsIntegrallyClosed (firstHypersurfaceBlowupChart F)] :
    ∃ (h : Polynomial k) (b c : P k)
      (j : Spec (.of (P k ⧸ Ideal.span {doubleLineChart h b c})) ⟶ affineBlowUp (hypersurfaceOriginIdeal F)),
      IsOpenImmersion j ∧ h ≠ 0 ∧ h.natDegree ≤ 3 ∧
      firstBlowupSubstitution k F = (MvPolynomial.X 0)^2 * doubleLineChart h b c ∧
      Set.range j = Set.range (affineBlowUp.chart (hypersurfaceOriginIdeal F)
        ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), Ideal.mem_map_of_mem _ (Ideal.subset_span
          (Set.mem_range_self (0 : Fin 3)))⟩) ∧
      ∀ r : k, h.eval r ≠ 0 → IsRegularLocalRing
        ((affineBlowUp (hypersurfaceOriginIdeal F)).presheaf.stalk (j (doubleLineExceptionalPoint h b c r))) := by
  let q := Ideal.Quotient.mk (Ideal.span {F})
  let J := hypersurfaceOriginIdeal F
  let x : J := ⟨q (MvPolynomial.X 0), Ideal.mem_map_of_mem q (Ideal.subset_span (Set.mem_range_self (0 : Fin 3)))⟩
  obtain ⟨h,b,c,deg,eq⟩ := exists_doubleLineChart F initial
  let G := doubleLineChart h b c
  have nonzero : exceptionalPlaneRestriction k G ≠ 0 := by
    simp [G,exceptionalPlaneRestriction,doubleLineChart]
  obtain ⟨e,_⟩ := point_hypersurface_chart F G 2 eq nonzero
  have : IsDomain (P k ⧸ Ideal.span {G}) := e.symm.injective.isDomain e.symm.toRingHom
  have : IsIntegrallyClosed (P k ⧸ Ideal.span {G}) := IsIntegrallyClosed.of_equiv e
  have nh := normal_doubleLineChart_nonzero h b c
  let α := Spec.map e.toCommRingCatIso.hom
  let j := α ≫ affineBlowUp.chart J x
  have : IsIso α := inferInstanceAs (IsIso (Spec.map e.toCommRingCatIso.hom))
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (α ≫ affineBlowUp.chart J x))
  refine ⟨h,b,c,j,inferInstance,nh,deg,eq,?_,?_⟩
  · change Set.range (affineBlowUp.chart J x ∘ α) = _
    rw [Set.range_comp, (TopCat.epi_iff_surjective _).mp (inferInstance : Epi α.base) |>.range_eq,
      Set.image_univ]
  · intro r hr
    let z := doubleLineExceptionalPoint h b c r
    let m := z.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {G}))
    let stalk := (openChartStalk j z).trans (hypersurfaceLocalEquiv G z.asIdeal).symm
    have regular_at (p : Ideal (P k)) [p.IsPrime] (hp : p = doubleLinePointIdeal r) :
        IsRegularLocalRing (Localization.AtPrime p ⧸ Ideal.span {algebraMap (P k) (Localization.AtPrime p) G}) := by
      subst p
      exact doubleLineChart_regular_of_nonroot h b c r hr
    have := regular_at m (point_comap h b c r)
    exact IsRegularLocalRing.of_ringEquiv stalk.symm

end Resolution.Lipman
