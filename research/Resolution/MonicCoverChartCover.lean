import research.Resolution.MonicCoverBlowup

/-! The base-direction charts cover the entire blowup of a monic cover.
The homogeneous integral equation forces the omitted Z-direction to
lie in the radical of the ideal of the base directions in the Rees algebra. -/

noncomputable section
namespace Resolution.MonicCover
open AlgebraicGeometry
universe u

/-- Adding an element integral over the ideal of the center requires no
extra chart: the blowup of the larger ideal is covered by charts of the
generators of the smaller ideal. -/
theorem integral_chart_cover {R : Type u} [CommRing R] (s : Set R) (z : R)
    (m : ℕ) (f : Fin m → R) (order : ∀ i : Fin m, f i ∈ Ideal.span s ^ (m-(i : ℕ)))
    (eq : z^m + ∑ i : Fin m, f i*z^(i : ℕ) = 0)
    (x : affineBlowUp (Ideal.span (insert z s))) :
    ∃ r : s, x ∈ (affineBlowUp.chart (Ideal.span (insert z s))
      ⟨r,Ideal.subset_span (Set.mem_insert_of_mem _ r.2)⟩).opensRange := by
  classical
  let I := Ideal.span s
  let J := Ideal.span (insert z s)
  let P := x.asHomogeneousIdeal.toIdeal
  let t := reesAlgebra.degreeOne J ⟨z,Ideal.subset_span (Set.mem_insert _ _)⟩
  have inc : I.map (RingHom.id R) ≤ J := by
    rw [Ideal.map_id]
    exact Ideal.span_mono (Set.subset_insert _ _)
  let φ := reesAlgebra.mapOfLe (RingHom.id R) inc
  by_contra! h
  have bad (r : s) : reesAlgebra.degreeOne J ⟨r,Ideal.subset_span (Set.mem_insert_of_mem _ r.2)⟩ ∈ P := by
    by_contra no
    apply h r
    rw [affineBlowUp.opensRange_chart,Proj.mem_basicOpen]
    exact no
  have le : (HomogeneousIdeal.irrelevant (reesAlgebra.grading I)).toIdeal ≤ P.comap φ := by
    apply (reesAlgebra.irrelevant_le_span_degreeOne_of_span_eq I s rfl).trans
    apply Ideal.span_le.mpr
    rintro _ ⟨r,rfl⟩
    change φ (reesAlgebra.degreeOne I _) ∈ P
    rw [show φ = reesAlgebra.mapOfLe (RingHom.id R) inc from rfl,reesAlgebra.mapOfLe_degreeOne]
    exact bad r
  let c (i : Fin m) : reesAlgebra I :=
    ⟨Polynomial.monomial (m-(i : ℕ)) (f i),reesAlgebra.monomial_mem.mpr (order i)⟩
  have ci (i : Fin m) : φ (c i) ∈ P := le (HomogeneousIdeal.mem_irrelevant_of_mem _
    (show 0 < m-(i : ℕ) by omega) (reesAlgebra.mem_grading_of_coe_eq_monomial (c := f i) rfl))
  have relation : t^m + ∑ i : Fin m, φ (c i)*t^(i : ℕ) = 0 := by
    apply Subtype.ext
    have ct : (t : Polynomial R) = Polynomial.monomial 1 z := rfl
    have cc (i : Fin m) : (φ (c i) : Polynomial R) = Polynomial.monomial (m-(i : ℕ)) (f i) := by
      change Polynomial.map (RingHom.id R) _ = _
      rw [Polynomial.map_id]
      rfl
    change (reesAlgebra J).val (t^m + ∑ i : Fin m, φ (c i)*t^(i : ℕ)) = _
    simp only [map_add,map_pow,map_sum,map_mul,Subalgebra.val_apply,cc,ct,Polynomial.monomial_pow,
      one_mul,Polynomial.monomial_mul_monomial,Nat.sub_add_cancel (Fin.isLt _).le]
    rw [← map_sum,← map_add,eq,map_zero]
    rfl
  have tz : t ∈ P := by
    apply x.isPrime.mem_of_pow_mem m
    rw [eq_neg_of_add_eq_zero_left relation]
    exact P.neg_mem (P.sum_mem fun i _ => P.mul_mem_right _ (ci i))
  obtain ⟨⟨r,hr⟩,hx⟩ := affineBlowUp.exists_mem_opensRange_chart_of_span_eq J (insert z s) rfl x
  rw [affineBlowUp.opensRange_chart,Proj.mem_basicOpen] at hx
  rcases hr with rfl | hr
  · exact hx tz
  · exact hx (bad ⟨r,hr⟩)

open MvPolynomial affineBlowUpAlgebra
variable {k σ : Type*} [Field k]

set_option backward.isDefEq.respectTransparency false in
/-- Every point of the blown-up hypersurface belongs to one of the
monic charts in coordinate_blowup, including in positive characteristic. -/
theorem coordinate_charts_cover (S : Set σ) (m : ℕ) (f : Fin m → MvPolynomial σ k)
    (order : ∀ i : Fin m, f i ∈ coordinateIdeal k S ^ (m-(i : ℕ))) :
    let q := Ideal.Quotient.mk (Ideal.span {equation m f})
    let J := (coordinateIdeal k (coverCenter S)).map q
    ∀ x : affineBlowUp J, ∃ j : S, x ∈ (affineBlowUp.chart J
      ⟨q (X (some j.1)),Ideal.mem_map_of_mem q (X_mem_coordinateIdeal k _ (by simp [coverCenter]))⟩).opensRange := by
  let q := Ideal.Quotient.mk (Ideal.span {equation m f})
  let β := q.comp (rename (R := k) some).toRingHom
  let s := (fun j : σ => q (X (some j))) '' S
  let z := q (X none)
  have gen : (coordinateIdeal k (coverCenter S)).map q = Ideal.span (insert z s) := by
    simp [coordinateIdeal,coverCenter,Ideal.map_span,Set.image_insert_eq,Set.image_image,z,s]
  have base : (coordinateIdeal k S).map β = Ideal.span s := by
    simp [coordinateIdeal,Ideal.map_span,Set.image_image,β,s]
  have cf (i : Fin m) : β (f i) ∈ Ideal.span s ^ (m-(i : ℕ)) := by
    rw [← base,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem β (order i)
  have eq : z^m + ∑ i : Fin m, β (f i)*z^(i : ℕ) = 0 := by
    have h : q (equation m f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    change q (X none ^ m + ∑ i : Fin m, rename some (f i) * X none ^ (i : ℕ)) = 0 at h
    rw [map_add,map_pow,map_sum] at h
    change q (X none)^m + ∑ i : Fin m, q (rename some (f i)) * q (X none)^(i : ℕ) = 0
    simpa only [map_mul,map_pow] using h
  have cover (J : Ideal _) (hJ : J = Ideal.span (insert z s))
      (mem : ∀ j : S, q (X (some j.1)) ∈ J) (x : affineBlowUp J) :
      ∃ j : S, x ∈ (affineBlowUp.chart J ⟨_,mem j⟩).opensRange := by
    subst J
    obtain ⟨⟨_,j,hj,rfl⟩,hx⟩ := integral_chart_cover s z m (fun i => β (f i)) cf eq x
    exact ⟨⟨j,hj⟩,hx⟩
  exact cover _ gen _

end Resolution.MonicCover
