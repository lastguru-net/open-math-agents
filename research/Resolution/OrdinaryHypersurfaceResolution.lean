import research.Resolution.TangentConeChart
import research.Resolution.RegularAffineBlowupCharts
import research.Resolution.ProductHypersurfaceRegularity
import research.Resolution.AffineBlowupFlatBaseChange

/-! One point blowup resolves an integral affine hypersurface with an
isolated ordinary multiple point of arbitrary degree. In the homogeneous
case it resolves the vertex of a cone over a regular projective
hypersurface. Both results use the upstream resolution predicate. -/

noncomputable section
namespace Resolution.Cone
open AlgebraicGeometry MvPolynomial affineBlowUpAlgebra
universe u
variable {k : Type u} [Field k] {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]

omit [Fintype σ] [DecidableEq σ] [Nonempty σ] in
private theorem center_eq : coordinateIdeal k (Set.univ : Set σ) = idealOfVars σ k := by
  simp [coordinateIdeal,idealOfVars]

omit [Fintype σ] [DecidableEq σ] [Nonempty σ] in
private theorem equation_mem_sq {m : ℕ} (hm : 2 ≤ m) (F H : MvPolynomial σ k) (hom : H.IsHomogeneous m)
    (tail : F-H ∈ coordinateIdeal k Set.univ ^ (m+1)) : F ∈ idealOfVars σ k ^ 2 := by
  have hH : H ∈ idealOfVars σ k ^ 2 :=
    (mem_pow_idealOfVars_iff 2 H).mpr fun d hd => by
      rw [Finsupp.degree_apply,← hom.degree_eq_sum_deg_support hd]
      exact hm
  have ht := Ideal.pow_le_pow_right (I := idealOfVars σ k) (show 2 ≤ m+1 by omega)
  rw [center_eq] at tail
  exact sub_add_cancel F H ▸ (idealOfVars σ k ^ 2).add_mem (ht tail) hH

omit [Fintype σ] [Nonempty σ] in
private theorem axis_ne_zero (F : MvPolynomial σ k) (sq : F ∈ idealOfVars σ k ^ 2) (j : σ) :
    projection F (X j) ≠ 0 := by
  intro zero
  have mem := (Ideal.span_singleton_le_iff_mem (idealOfVars σ k ^ 2)).mpr sq (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  have lt : (Finsupp.single j 1 : σ →₀ ℕ).degree < 2 := by simp
  have bad := (mem_pow_idealOfVars_iff' 2 (X (R := k) j)).mp mem _ lt
  simp at bad

private theorem hasResolution_of_charts [PerfectField k] (F : MvPolynomial σ k) [IsDomain (Hypersurface F)]
    (sq : F ∈ idealOfVars σ k ^ 2) (regular : ∀ j, IsRegularRing (pointChart F j)) :
    Scheme.HasResolution (Spec.map (CommRingCat.ofHom (algebraMap k (Hypersurface F)))) := by
  let q := projection F
  let A := Hypersurface F
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have gen : Ideal.span (Set.range fun j : σ => q (X j)) = vertexIdeal F := by
    simp [vertexIdeal,coordinateIdeal,Ideal.map_span,← Set.range_comp,q,Function.comp_def]
  let j := Classical.arbitrary σ
  have mem : q (X j) ∈ vertexIdeal F := gen ▸ Ideal.subset_span (Set.mem_range_self j)
  have ne : vertexIdeal F ≠ ⊥ := fun h => axis_ne_zero F sq j (by simpa [h] using mem)
  apply Resolution.hasResolution_of_regular_affine_blowup_charts k _ (vertexIdeal F) ne _ gen
  rintro _ ⟨i,rfl⟩
  exact regular i

/-- The vertex blowup resolves the affine cone over any regular
projective hypersurface. Regularity of the projective hypersurface is
expressed on its standard affine coordinate charts. -/
theorem hasResolution_of_regular_projective_hypersurface [PerfectField k]
    (H : MvPolynomial σ k) [IsDomain (Hypersurface H)] {m : ℕ} (hm : 2 ≤ m) (hom : H.IsHomogeneous m)
    (nz : H ≠ 0) (regular : ∀ j, IsRegularRing (Hypersurface (sectionAt j 1 H))) :
    Scheme.HasResolution (Spec.map (CommRingCat.ofHom (algebraMap k (Hypersurface H)))) := by
  apply hasResolution_of_charts H (equation_mem_sq hm H H hom (by simp))
  intro j
  have := regular j
  obtain ⟨e⟩ := chart_equiv j H hom nz
  exact IsRegularRing.of_ringEquiv (R := Polynomial (Hypersurface (sectionAt j 1 H))) e.symm

omit [DecidableEq σ] [Nonempty σ] in
private theorem chart_regular (F : MvPolynomial σ k) [IsDomain (Hypersurface F)] (j : σ)
    (nz : projection F (X j) ≠ 0) (away : IsRegularRing (Localization.Away (projection F (X j))))
    (divisor : IsRegularRing (pointChart F j ⧸ Ideal.span {algebraMap (Hypersurface F) (pointChart F j)
      (projection F (X j))})) : IsRegularRing (pointChart F j) := by
  let A := Hypersurface F
  let D := pointChart F j
  let a := projection F (X j)
  let S := Localization.Away a
  let t := algebraMap A D a
  have reg := Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero nz)
  let : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors _ reg
  let : IsDomain D := Subtype.val_injective.isDomain (algebraMap D S)
  let : IsNoetherianRing D := isNoetherianRing_affineBlowUpAlgebra _ _
  let : IsLocalization.Away t S := affineBlowUpAlgebra.isLocalization_away
  have : IsRegularRing (Localization.Away t) := IsRegularRing.of_ringEquiv
    (IsLocalization.algEquiv (Submonoid.powers t) S (Localization.Away t)).toRingEquiv
  exact ProductHypersurface.regular_of_divisor_and_complement t
    (nonZeroDivisors.ne_zero affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors)

/-- If the origin is the only possible singularity and the projective
tangent cone is regular, one point blowup resolves the hypersurface.
This works in arbitrary characteristic, with arbitrary higher-order
terms and without a bound on the degree of the initial form. -/
theorem hasResolution_of_ordinary_multiple_point [PerfectField k]
    (F H : MvPolynomial σ k) [IsDomain (Hypersurface F)] {m : ℕ} (hm : 2 ≤ m)
    (hom : H.IsHomogeneous m) (nz : H ≠ 0) (tail : F-H ∈ coordinateIdeal k Set.univ ^ (m+1))
    (away : ∀ j : σ, IsRegularRing (Localization.Away (projection F (X j))))
    (tangent : ∀ j, IsRegularRing (Hypersurface (sectionAt j 1 H))) :
    Scheme.HasResolution (Spec.map (CommRingCat.ofHom (algebraMap k (Hypersurface F)))) := by
  have sq := equation_mem_sq hm F H hom tail
  apply hasResolution_of_charts F sq
  intro j
  have := tangent j
  obtain ⟨e⟩ := exceptional_chart j F H m hom nz tail
  exact chart_regular F j (axis_ne_zero F sq j) (away j) (IsRegularRing.of_ringEquiv e.symm)

end Resolution.Cone
