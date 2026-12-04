import research.Resolution.AlgebraicCoverCenter
import research.Resolution.MonicCoverChartCover

/-! The actual blowup of the algebraic hypersurface in its equimultiple
curve is covered by the two base-direction charts. -/

noncomputable section
namespace Resolution.Inseparable
open AlgebraicGeometry
universe u v

/-- If the p-th power of an additional generator belongs to the p-th
power of the original ideal, its blowup needs no additional chart. -/
theorem power_chart_cover {A : Type u} [CommRing A] (s : Set A) (z : A) (p : ℕ)
    (pos : 0 < p) (high : z^p ∈ Ideal.span s^p)
    (x : affineBlowUp (Ideal.span (insert z s))) :
    ∃ r : s, x ∈ (affineBlowUp.chart (Ideal.span (insert z s))
      ⟨r,Ideal.subset_span (Set.mem_insert_of_mem _ r.2)⟩).opensRange := by
  classical
  let o : Fin p := ⟨0,pos⟩
  let f (i : Fin p) : A := if i = o then -z^p else 0
  apply MonicCover.integral_chart_cover s z p f _ _ x
  · intro i
    by_cases eq : i = o
    · subst i
      simpa [o,f] using (Ideal.span s^p).neg_mem high
    · simp [f,eq]
  · simp [f,Finset.sum_ite_eq',o]

/-- The algebraic curve center on the hypersurface has two charts
everywhere, even at points on the complement of the distinguished open. -/
theorem ordinate_curve_blowup_charts {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (P Q d b F : R) (high : d^p*F-b^p ∈ Ideal.span {P,Q}^p) :
    let f := ArtinSchreier.coverPolynomial p 0 F
    let q := Ideal.Quotient.mk (Ideal.span {f})
    let h := q.comp Polynomial.C
    let s : Set (Polynomial R ⧸ Ideal.span {f}) := {h P,h Q}
    let z := q (Polynomial.C d*Polynomial.X+Polynomial.C b)
    let I := Ideal.span (insert z s)
    (ordinateCurveIdeal (Ideal.span {P,Q}) d b).map q = I ∧
      ∀ x : affineBlowUp I, ∃ r : s, x ∈ (affineBlowUp.chart I
        ⟨r,Ideal.subset_span (Set.mem_insert_of_mem _ r.2)⟩).opensRange := by
  let f := ArtinSchreier.coverPolynomial p 0 F
  let q := Ideal.Quotient.mk (Ideal.span {f})
  let h := q.comp Polynomial.C
  let s : Set (Polynomial R ⧸ Ideal.span {f}) := {h P,h Q}
  let g := Polynomial.C d*Polynomial.X+Polynomial.C b
  let z := q g
  have base : (Ideal.span {P,Q}).map h = Ideal.span s := by
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  have center : (ordinateCurveIdeal (Ideal.span {P,Q}) d b).map q = Ideal.span (insert z s) := by
    rw [ordinateCurveIdeal,Ideal.map_sup,Ideal.map_map,base,Ideal.map_span q,Set.image_singleton,Ideal.span_insert z s]
    exact sup_comm (Ideal.span s) (Ideal.span {z})
  refine ⟨center,?_⟩
  have zero : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
  have ident : g^p = Polynomial.C d^p*f - Polynomial.C (d^p*F-b^p) := by
    simp only [g,f,ArtinSchreier.coverPolynomial,map_zero,zero_mul,sub_zero,add_pow_char,mul_pow,map_sub,map_mul,map_pow]
    ring
  have hz : z^p = -h (d^p*F-b^p) := by
    change (q g)^p = _
    rw [← map_pow,ident,map_sub,map_mul,zero,mul_zero,zero_sub]
    rfl
  have mh := Ideal.mem_map_of_mem h high
  rw [Ideal.map_pow,base] at mh
  exact power_chart_cover s z p (Fact.out : p.Prime).pos (hz ▸ (Ideal.span s^p).neg_mem mh)

end Resolution.Inseparable
